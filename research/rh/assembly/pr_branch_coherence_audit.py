#!/usr/bin/env python3
"""PR/branch inventory with scoped research/rh Lean blob comparisons.

PR metadata and live branches are read in full. Lean source-graft comparisons
cover ONLY research/rh/*.lean, not AEGISOverlay, AegisRH, FormalConjectures,
or other repositories. A GREEN source graph is not a full Lean source census,
kernel proof, or universal RH closure.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request


class GitHub:
    def __init__(self, repo, token, api="https://api.github.com"):
        if len(repo.split("/")) != 2:
            raise ValueError("Expected owner/repository")
        self.prefix = api.rstrip("/") + "/repos/" + repo
        self.token = token
        self._cache = {}

    def get(self, suffix):
        if suffix in self._cache:
            return self._cache[suffix]
        headers = {"Accept": "application/vnd.github+json",
                   "User-Agent": "AEGIS-RH-source-coherence-auditor",
                   "X-GitHub-Api-Version": "2022-11-28"}
        if self.token:
            headers["Authorization"] = "Bearer " + self.token
        for attempt in range(3):
            req = urllib.request.Request(self.prefix + suffix, headers=headers)
            try:
                with urllib.request.urlopen(req, timeout=45) as response:
                    result = json.load(response)
                self._cache[suffix] = result
                return result
            except urllib.error.HTTPError as err:
                if err.code not in (429, 500, 502, 503, 504) or attempt == 2:
                    raise
                time.sleep(2 ** attempt)
        raise RuntimeError("Unreachable HTTP retry state")

    def pages(self, path, *, fresh=False):
        rows = []
        for page in range(1, 101):
            separator = "&" if "?" in path else "?"
            suffix = path + separator + "per_page=100&page=" + str(page)
            if fresh:
                self._cache.pop(suffix, None)
            part = self.get(suffix)
            if not isinstance(part, list):
                raise ValueError("Pagination returned non-list for " + path)
            rows.extend(part)
            if len(part) < 100:
                return rows
        raise RuntimeError("PAGINATION_BOUND_REACHED:" + path)


def rh_tree(client, sha):
    """Read only research/rh from immutable Git trees, not every Lean root."""
    root = client.get("/git/trees/" + sha)
    if root.get("truncated"):
        raise RuntimeError("TRUNCATED_ROOT_TREE:" + sha)
    entries = root.get("tree", [])
    for segment in ("research", "rh"):
        node = next((t for t in entries if t["path"] == segment and
                     t["type"] == "tree"), None)
        if node is None:
            return {"tree_sha": None, "sources": {}}
        parent = client.get("/git/trees/" + node["sha"])
        if parent.get("truncated"):
            raise RuntimeError("TRUNCATED_PARENT_TREE:" + node["sha"])
        entries = parent.get("tree", [])
    tree = client.get("/git/trees/" + node["sha"] + "?recursive=1")
    if tree.get("truncated"):
        raise RuntimeError("TRUNCATED_RH_TREE:" + node["sha"])
    source = {"research/rh/" + n["path"]: n["sha"] for n in tree.get("tree", [])
              if n["type"] == "blob" and n["path"].endswith(".lean")}
    return {"tree_sha": node["sha"], "sources": source}


def check_head(client, sha):
    payload = client.get("/commits/" + sha + "/check-runs?per_page=100")
    checks = payload.get("check_runs", [])
    result = [{"name": r["name"], "status": r["status"],
               "conclusion": r.get("conclusion"), "id": r["id"]}
              for r in checks]
    return {"observed": result,
            "total_count": payload.get("total_count"),
            "complete": len(result) == payload.get("total_count")}


def successors(edges, node):
    graph = {}
    for edge in edges:
        graph.setdefault(edge["from_pr"], []).append(edge["to_pr"])
    seen = set()
    todo = list(graph.get(node, []))
    while todo:
        candidate = todo.pop()
        if candidate in seen:
            continue
        seen.add(candidate)
        todo.extend(graph.get(candidate, []))
    return sorted(seen)


def snapshot_mismatches(prs, branches):
    live = {b["name"]: b["commit"]["sha"] for b in branches}
    return [{"pr": p["number"], "expected": p["head"]["sha"],
             "observed": live.get(p["head"]["ref"])}
            for p in prs if p["state"] == "open" and
            live.get(p["head"]["ref"]) != p["head"]["sha"]]


def event_pr(repo, target_pr, expected, event, actual):
    """A pull request run audits the event's Git object, never the synthetic merge."""
    pr = event["pull_request"]
    if (not re.fullmatch("[0-9a-f]{40}", expected) or actual != expected or
            event["repository"]["full_name"] != repo or
            event["number"] != target_pr or pr["number"] != target_pr or
            pr["head"]["sha"] != expected):
        raise RuntimeError("TARGET_CHECKOUT_HEAD_MISMATCH")
    return pr


def handoff_only(client, before, after):
    """Permit a later documentation note only. Fail closed on any other diff."""
    if not all(re.fullmatch("[0-9a-f]{40}", s) for s in (before, after)):
        return False
    delta = client.get("/compare/" + before + "..." + after)
    files = delta.get("files", [])
    return (delta.get("status") == "ahead" and not delta.get("too_large") and
            not delta.get("truncated") and
            delta.get("base_commit", {}).get("sha") == before and
            delta.get("merge_base_commit", {}).get("sha") == before and
            len(files) == 1 and files[0]["status"] == "modified" and
            files[0]["filename"] == "research/rh/aegis_math/HANDOFF.md")


def build_report(client, repo, target_pr, workers=5, expected_target_sha=None,
                 event_target=None):
    all_prs = client.pages("/pulls?state=all")
    branches = client.pages("/branches")
    initial_mismatches = snapshot_mismatches(all_prs, branches)
    if initial_mismatches:
        # Both lists describe mutable state. Refresh both once, before any
        # immutable tree reads, without treating a persistent mismatch as OK.
        all_prs = client.pages("/pulls?state=all", fresh=True)
        branches = client.pages("/branches", fresh=True)
    live_mismatches = snapshot_mismatches(all_prs, branches)
    live = [p for p in all_prs if p["number"] == target_pr]
    if len(live) != 1:
        raise ValueError("TARGET_PR_NOT_FOUND_OR_AMBIGUOUS:" + str(target_pr))
    observed = live[0]["head"]["sha"]
    # The target in an event graph is the PR object delivered by GitHub.
    # Retain the separate live branch inventory, checks and trees at both SHAs.
    if event_target is not None and observed != expected_target_sha:
        if (event_target["number"] != target_pr or
                event_target["head"]["sha"] != expected_target_sha or
                event_target["head"]["ref"] != live[0]["head"]["ref"] or
                event_target["base"]["ref"] != live[0]["base"]["ref"] or
                live[0]["state"] != "open" or
                not handoff_only(client, expected_target_sha, observed)):
            raise RuntimeError("TARGET_CHANGED_OUTSIDE_HANDOFF")
        all_prs = [event_target if p["number"] == target_pr else p for p in all_prs]
    by_ref = {p["head"]["ref"]: p for p in all_prs}
    by_number = {p["number"]: p for p in all_prs}
    nodes = [{
        "number": p["number"], "state": p["state"], "draft": p["draft"],
        "merged": p.get("merged_at") is not None, "head_ref": p["head"]["ref"],
        "head_sha": p["head"]["sha"], "base_ref": p["base"]["ref"],
        "base_sha": p["base"]["sha"], "title": p["title"]
    } for p in all_prs]
    edges = [{
        "from_pr": by_ref[p["base"]["ref"]]["number"],
        "to_pr": p["number"], "kind": "github_base_ref"
    } for p in all_prs if p["base"]["ref"] in by_ref]
    target_sha = by_number[target_pr]["head"]["sha"]
    if expected_target_sha and target_sha != expected_target_sha:
        return {
            "repository": repo, "target_pr": target_pr,
            "target_exact_sha": target_sha, "counts": {},
            "initial_open_head_mismatches": initial_mismatches,
            "open_head_mismatches": live_mismatches,
            "errors": [{"stage": "target_head", "expected": expected_target_sha,
                        "observed": target_sha}],
            "inventory_complete": False, "formal_kernel_coherence_verified": None,
        }

    sha_set = sorted({n["head_sha"] for n in nodes} |
                     {b["commit"]["sha"] for b in branches})
    tree_by_sha = {}
    errors = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(rh_tree, client, sha): sha for sha in sha_set}
        for future in concurrent.futures.as_completed(futures):
            sha = futures[future]
            try:
                tree_by_sha[sha] = future.result()
            except Exception as exc:
                errors.append({"stage": "rh_tree", "sha": sha, "error": str(exc)})

    base_sources = tree_by_sha.get(target_sha, {}).get("sources", {})
    if (target_sha != observed and
            tree_by_sha.get(observed, {}).get("sources") != base_sources):
        errors.append({"stage": "handoff_source_drift", "sha": observed})
    grafts = []
    for n in sorted(nodes, key=lambda x: x["number"]):
        src = tree_by_sha.get(n["head_sha"], {}).get("sources")
        if src is None:
            grafts.append({"pr": n["number"], "status": "SOURCE_UNAVAILABLE"})
            continue
        reused = [p for p, sha in src.items() if base_sources.get(p) == sha]
        missing = [p for p in src if p not in base_sources]
        divergent = [p for p, sha in src.items()
                     if p in base_sources and base_sources[p] != sha]
        grafts.append({
            "pr": n["number"], "source_count": len(src),
            "reused_exact_count": len(reused), "absent_on_target_count": len(missing),
            "divergent_same_path_count": len(divergent),
            "absent_on_target_paths": sorted(missing),
            "divergent_same_path": [{
                "path": path, "source_blob": src[path],
                "target_blob": base_sources[path]
            } for path in sorted(divergent)]
        })
    # A unique source SHA is necessary, but not sufficient, for proof reuse.
    sources = {}
    for n in nodes:
        for path, sha in tree_by_sha.get(n["head_sha"], {}).get("sources", {}).items():
            sources.setdefault(path, {}).setdefault(sha, []).append(n["number"])
    divergent_paths = [{
        "path": path,
        "variants": [{"sha": sha, "prs": sorted(ids)}
                     for sha, ids in sorted(variants.items())]
    } for path, variants in sorted(sources.items()) if len(variants) > 1]
    checks_by_sha = {}
    open_sha = sorted({n["head_sha"] for n in nodes if n["state"] == "open"})
    if target_sha != observed:
        open_sha = sorted(set(open_sha) | {observed})
    # Serial historical check-run reads avoid GitHub's intermittent concurrent
    # HTTP 500 errors. Missing or incomplete data still fails closed.
    for sha in open_sha:
        try:
            checks_by_sha[sha] = check_head(client, sha)
            if not checks_by_sha[sha]["complete"]:
                errors.append({"stage": "checks_pagination", "sha": sha})
        except Exception as exc:
            errors.append({"stage": "check_runs", "sha": sha, "error": str(exc)})
    no_pr_head = sorted(b["name"] for b in branches
                        if b["name"] not in by_ref)
    unused_branches = sorted(b for b in no_pr_head
                             if not any(n["base_ref"] == b for n in nodes))
    report = {
        "schema": "aegis.rh.all-pr-source-paths.v1",
        "generated_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "repository": repo, "target_pr": target_pr,
        "target_exact_sha": target_sha,
        "live_target_head_sha": observed,
        "target_snapshot": "pull_request_event_before_handoff" if target_sha != observed else "current",
        "scope": {"all_prs": True, "all_live_branches": True,
                  "all_pr_head_sha_including_deleted_branches": True,
                  "compared_source_prefix": "research/rh/",
                  "compared_source_suffix": ".lean",
                  "other_lean_roots_in_scope": False,
                  "cross_repository_sources_in_scope": False},
        "counts": {
            "prs": len(nodes), "live_branches": len(branches),
            "open_prs": sum(n["state"] == "open" for n in nodes),
            "merged_prs": sum(n["merged"] for n in nodes),
            "github_base_edges": len(edges),
            "unique_commit_trees_requested": len(sha_set),
            "rh_trees_fetched": len(tree_by_sha),
            "open_heads_with_check_results": len(checks_by_sha),
            "source_paths_with_divergent_blobs": len(divergent_paths),
            "unreferenced_branches": len(unused_branches)
        },
        "github_pr_base_graph": {"nodes": nodes, "edges": edges,
                                  "target_descendants": successors(edges, target_pr)},
        "branch_inventory": [{
            "name": b["name"], "sha": b["commit"]["sha"]
        } for b in branches],
        "branches_without_pr_head": no_pr_head,
        "branches_not_head_or_base": unused_branches,
        "initial_open_head_mismatches": initial_mismatches,
        "open_head_mismatches": live_mismatches,
        "tree_by_sha": tree_by_sha,
        "source_graft_candidates_by_pr": grafts,
        "source_divergences": divergent_paths,
        "checks_by_exact_sha": checks_by_sha,
        "errors": sorted(errors, key=lambda x: (x["stage"], x.get("sha", ""))),
        "inventory_complete": not errors and not live_mismatches,
        "formal_kernel_coherence_verified": None
    }
    return report


def fake_test():
    """Synthetic two-PR replay, exercises page counting, divergence and ancestry."""
    a = {"number": 1, "head": {"ref": "alpha", "sha": "shaA"},
         "base": {"ref": "main", "sha": "shaM"}, "state": "open",
         "draft": False, "merged_at": None, "title": "first"}
    b = {"number": 2, "head": {"ref": "beta", "sha": "shaB"},
         "base": {"ref": "alpha", "sha": "shaA"}, "state": "open",
         "draft": True, "merged_at": None, "title": "second"}
    class Fake:
        def pages(self, url, *, fresh=False):
            return [a, b] if url.startswith("/pulls") else [
                {"name": n, "commit": {"sha": s}} for n, s in
                [("main", "shaM"), ("alpha", "shaA"), ("beta", "shaB")]]
        def get(self, url):
            if url.startswith("/commits/"):
                return {"check_runs": [], "total_count": 0}
            name = url.split("/git/trees/")[1].split("?")[0]
            if name in ("shaA", "shaB", "shaM"):
                return {"tree": [{"path": "research", "type": "tree",
                                  "sha": "research" + name}]}
            if name.startswith("research"):
                return {"tree": [{"path": "rh", "type": "tree",
                                  "sha": "rh" + name[8:]}]}
            if name.startswith("rh"):
                version = name[2:]
                items = [{"path": "A.lean", "type": "blob", "sha": "blobA"}]
                if version == "shaB":
                    items.append({"path": "B.lean", "type": "blob", "sha": "blobB"})
                if version == "shaM":
                    items[0]["sha"] = "older"
                return {"tree": items, "truncated": False}
            raise AssertionError(url)
    result = build_report(Fake(), "example/repo", 1, workers=2)
    assert result["counts"]["prs"] == 2
    assert result["counts"]["live_branches"] == 3
    assert result["counts"]["github_base_edges"] == 1
    assert result["github_pr_base_graph"]["target_descendants"] == [2]
    assert result["inventory_complete"]
    assert result["formal_kernel_coherence_verified"] is None
    assert result["scope"]["compared_source_prefix"] == "research/rh/"
    assert result["scope"]["other_lean_roots_in_scope"] is False
    assert result["scope"]["cross_repository_sources_in_scope"] is False
    candidate = next(x for x in result["source_graft_candidates_by_pr"] if x["pr"] == 2)
    assert candidate["reused_exact_count"] == 1
    assert candidate["absent_on_target_count"] == 1
    assert candidate["divergent_same_path_count"] == 0
    class Moving(Fake):
        def __init__(self, persistent=False):
            self.persistent = persistent
            self.refreshes = []
        def pages(self, url, *, fresh=False):
            rows = super().pages(url, fresh=fresh)
            if fresh:
                self.refreshes.append(url)
            if url.startswith("/pulls") and (not fresh or self.persistent):
                return [rows[0], {**rows[1], "head": {**rows[1]["head"], "sha": "shaM"}}]
            return rows

    moving = Moving()
    recovered = build_report(moving, "example/repo", 1, expected_target_sha="shaA")
    assert recovered["initial_open_head_mismatches"] == [
        {"pr": 2, "expected": "shaM", "observed": "shaB"}]
    assert moving.refreshes == ["/pulls?state=all", "/branches"]
    assert recovered["inventory_complete"] and not recovered["open_head_mismatches"]
    persistent = build_report(Moving(persistent=True), "example/repo", 1)
    assert not persistent["inventory_complete"] and persistent["open_head_mismatches"]
    wrong_target = build_report(Moving(), "example/repo", 2, expected_target_sha="shaM")
    assert not wrong_target["inventory_complete"]
    assert wrong_target["errors"] == [
        {"stage": "target_head", "expected": "shaM", "observed": "shaB"}]
    old, new = "1" * 40, "2" * 40
    path = "research/rh/aegis_math/HANDOFF.md"
    class Notes(Fake):
        def __init__(self, changed):
            self.changed = changed

        def pages(self, url, **kwargs):
            items = [dict(p) for p in super().pages(url)]
            for p in items:
                if p.get("number") == 1:
                    p["head"] = {**p["head"], "sha": new}
                if p.get("name") == "alpha":
                    p["commit"]["sha"] = new
            return items

        def get(self, url):
            if url == "/compare/" + old + "..." + new:
                return {"status": "ahead", "base_commit": {"sha": old},
                        "merge_base_commit": {"sha": old},
                        "files": [{"status": "modified", "filename": p} for p in self.changed]}
            return super().get(url.replace(old, "shaA").replace(new, "shaA"))

    ev = {"repository": {"full_name": "example/repo"}, "number": 1,
          "pull_request": {**a, "head": {"ref": "alpha", "sha": old}}}
    pr = event_pr("example/repo", 1, old, ev, old)
    pinned = build_report(Notes([path]), "example/repo", 1,
                          expected_target_sha=old, event_target=pr)
    assert pinned["inventory_complete"] and pinned["target_exact_sha"] == old
    assert pinned["live_target_head_sha"] == new
    assert {old, new} <= set(pinned["tree_by_sha"]) & set(pinned["checks_by_exact_sha"])
    assert not handoff_only(Notes([path, "Proof.lean"]), old, new)
    try:
        build_report(Notes(["Proof.lean"]), "example/repo", 1,
                     expected_target_sha=old, event_target=pr)
    except RuntimeError as exc:
        assert str(exc) == "TARGET_CHANGED_OUTSIDE_HANDOFF"
    else:
        raise AssertionError("source change accepted as a handoff")
    try:
        event_pr("example/repo", 1, old, ev, new)
    except RuntimeError as exc:
        assert str(exc) == "TARGET_CHECKOUT_HEAD_MISMATCH"
    else:
        raise AssertionError("wrong checkout accepted")
    print("SELF_TEST_PASS (baseline, moved branch, persistent mismatch, stale target, event binding)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=os.getenv("GITHUB_REPOSITORY", ""))
    ap.add_argument("--target-pr", type=int)
    ap.add_argument("--expected-target-sha", default=os.getenv("EXPECTED_TARGET_SHA"))
    ap.add_argument("--output")
    ap.add_argument("--workers", type=int, default=5)
    ap.add_argument("--self-test", action="store_true")
    args = ap.parse_args()
    if args.self_test:
        fake_test()
        return
    if not args.repo or not args.target_pr or not args.output:
        ap.error("--repo, --target-pr and --output required")
    token = os.getenv("GITHUB_TOKEN")
    if not token:
        ap.error("GITHUB_TOKEN missing; refusing unauthenticated partial inventory")
    candidate = None
    if os.getenv("GITHUB_EVENT_NAME") == "pull_request" and args.expected_target_sha:
        with open(os.environ["GITHUB_EVENT_PATH"], encoding="utf-8") as f:
            event = json.load(f)
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
        candidate = event_pr(args.repo, args.target_pr, args.expected_target_sha, event, actual)
    report = build_report(GitHub(args.repo, token), args.repo,
                          args.target_pr, workers=args.workers,
                          expected_target_sha=args.expected_target_sha, event_target=candidate)
    with open(args.output, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False, sort_keys=True)
        f.write("\n")
    print(json.dumps({"counts": report["counts"], "inventory_complete":
                      report["inventory_complete"],
                      "candidate": report.get("target_exact_sha"),
                      "observed": report.get("live_target_head_sha"),
                      "target_snapshot": report.get("target_snapshot"),
                      "open_head_mismatches": report["open_head_mismatches"][:10],
                      "errors": report["errors"][:10]}, indent=2))
    if not report["inventory_complete"]:
        raise SystemExit("INCOMPLETE_SOURCE_GRAPH_FAIL_CLOSED")


if __name__ == "__main__":
    main()
