# Q20 port follow-up on Lean 4.33.1

The original [build record](q20_port/README.md) is a checkpoint for the earlier tree.
Use the two Git tree IDs below to identify the scope-only revision. The source directory
is `FormalConjecturesUtil/AegisQ20` in both cases.

| Scope | Git object |
| --- | --- |
| Parent commit | `f497b4ccb5f7506435d805d4a15f57f014f5777f` |
| Source directory before | `5b29f31f4612344b698a1ae900c5fdce2f40ca62` |
| Source directory after | `87264f4fd68bdd72f6a02ce835650621096ad6fd` |
| Unchanged problem file | `b276e96f7a532565ba4bf6dff73f10538766f132` |
| Unchanged official gate | `841fc8321222190b1b377965da713c61e9caa01d` |

Ten modules were recompiled with `lean --trust=0`, `-Dlinter.style.openClassical=true`
and `-DwarningAsError=true`. Classical instances are limited to the commands that need
them. Removing the scopes indiscriminately can change elaboration in `regularL`.

All ten passed `leanchecker -v`. Their public `.olean` bytes match the earlier build.
The [comparison](q20_scope/CheckAll.lean.in) checked 3615 constant entries across
the public, server and private parts, with zero differences in types and proof terms.
Offsets and source positions in side files can differ. The other 844 port modules
were reused after checking the original source and object hashes.

The official problem file was recompiled with the ten replacements. Its 20 constant entries
matched the previous build. The exact type and owner, axiom audit, kernel replay and
unchanged official gate passed locally. This check covers the classical theorem only.
It relies on the Alpöge method and the external sources credited in the original record.

| Module below `FormalConjecturesUtil.AegisQ20` | Updated source SHA-256 |
| --- | --- |
| `AegisFixedRegionV1` | `bb7fc3175659a2df596cb1097d2ac4d2017491f678eadcf9bd4fda075f636c27` |
| `Lib.Adelic.Adeles.Basic` | `b9b05b8e7f5fc23c19a15e4f7feaa80d057bb9fcebf54b497806007fc954d0b3` |
| `Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth` | `84955e104bb7c842d3dc097c2a83bf8f2a876929e7e000a69c639d8bfcf9be75` |
| `Lib.ClassField.GaloisCohomology.ContinuousCocycles` | `59aed2847680d7ee6f33df4d89462b58c40d3e528bbfc9c0af9cf0c95d1bd946` |
| `Lib.ClassField.Local.ArtinMap` | `5d78d5dad9a4e32859a0bbb8bc12131e1dfdd27b8c4c0be4d098889a797555f6` |
| `Lib.GaloisRep.Main.AllRanks` | `d508f19f0b20cb41ee1f202384628297f250f8a314ceb8214f06327c79f383f6` |
| `Lib.Weil.Construction.AdelicRepresentation` | `5310d6b212159b6c06ba786d045d15b9add674dc40558838b37b7fd34c82298a` |
| `New.Spanning.Unfolding.Climbing` | `15af8c2fc62d6c6bddb2023ee7190749e43eac0ff96ad347d7a20180bf8cf3d6` |
| `New.Spanning.Unfolding.CutoffIntegral` | `ebae15bc491465666e4f3d238ac1835f4736f9db866936d890902a66bb492a15` |
| `New.Spanning.Unfolding.Moments` | `f01e4b15806c9fc24dec4185b9d4839c047a235181adb68ea7b280693491b38e` |
