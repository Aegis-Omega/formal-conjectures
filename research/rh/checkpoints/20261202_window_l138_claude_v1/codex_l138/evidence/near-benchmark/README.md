# Near-row reflection benchmark

Both kernels check the same 16 rows of the odd family. The reflected
version computes rows 0 to 7 and obtains rows 713 to 720 using
`fastCheck_rev`. The direct version computes both groups.

| Method | Wall time | Peak RSS (KiB) | `lean --trust=0` |
| --- | ---: | ---: | ---: |
| Direct | 53.67 s | 5424180 | 0 |
| Reflected | 32.59 s | 5424180 | 0 |

Both samples used the already checked reflection table. Its one-time
kernel check took 15.67 s. These times describe this sample.

With the allowance replay oleans on `LEAN_PATH`, copy each
`*.lean.src` to `*.lean` in a temporary directory and run
`lean --threads=1 --tstack=65536 --trust=0 FILE.lean`.
