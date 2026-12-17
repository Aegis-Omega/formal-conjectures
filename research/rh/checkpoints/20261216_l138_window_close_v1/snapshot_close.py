#!/usr/bin/env python3
"""Copy the finished part of a running close/ build into a snapshot directory.

Usage: snapshot_close.py CLOSE_DIR SNAP_DIR

A module is copied only once its leanchecker log ends in `leanchecker exit=0`.
ci_build.py writes that line after lean has written the .olean and exited 0,
so a copied .olean is never one that is still being written. The resume step
of the workflow re-checks both exit lines and the source bytes before reuse.
"""
import shutil, sys
from pathlib import Path

close, snap = Path(sys.argv[1]), Path(sys.argv[2])
if snap.exists():
    shutil.rmtree(snap)
(snap / 'out/olean').mkdir(parents=True)
(snap / 'out/logs').mkdir(parents=True)
shutil.copytree(close / 'src', snap / 'src')
for f in ('order.txt', 'order.rest.txt', 'resumed.txt', 'resolve.log', 'heartbeat.log'):
    if (close / f).exists():
        shutil.copy2(close / f, snap / f)
n = 0
for cl in sorted((close / 'out/logs').glob('*.leanchecker.log')):
    if not cl.read_text().endswith('leanchecker exit=0\n'):
        continue
    m = cl.name[:-len('.leanchecker.log')]
    ll, o = close / 'out/logs' / f'{m}.lean.log', close / 'out/olean' / f'{m}.olean'
    if not (ll.exists() and o.exists()):
        continue
    shutil.copy2(o, snap / 'out/olean' / o.name)
    shutil.copy2(ll, snap / 'out/logs' / ll.name)
    shutil.copy2(cl, snap / 'out/logs' / cl.name)
    n += 1
print(f'snapshot: {n} checked modules', flush=True)
