# Certificate storage

The 72 files under `data/` listed in `SHA256SUMS` total 201,624,723 bytes.
The replay reads all proof inputs locally. It needs no download, solver
output directory or saved executable. Keep `data/` and `verify/` unchanged.
After installing the [dependencies](README.md#requirements), run from the outer
`data/` directory with a fresh output directory.

```sh
python -B verify/check.py --mode data --out runs/data
```

The driver checks the complete file list and SHA-256 digests before and
after the run. It restores the angular archives under `runs/data/tmp/`,
checks the four-site index and trace length, and decompresses and checks
every five-site record frame. It releases temporary files automatically.
`PASS_D4_DATA groups=0` reports input integrity. The full replay also
recalculates the mathematical tests.

## Angular tables

Each `.tar.zst` is a Zstandard-compressed tar archive. The last column
counts member contents, excluding tar headers and padding.

| File in `data/` | Contents | Members | Stored bytes | Member bytes |
| --- | --- | ---: | ---: | ---: |
| `kissing-0.tar.zst` | Kissing certificate, first part | 89 | 30,616,959 | 120,167,340 |
| `kissing-1.tar.zst` | Kissing certificate, second part | 242 | 28,299,112 | 123,620,320 |
| `frames.tar.zst` | Zonal polynomial tables and manifest | 491 | 112,825 | 495,158 |
| `lower-orders.tar.zst` | Pair and triple polynomials | 2 | 5,611,597 | 30,756,564 |
| **Total** | | **824** | **64,640,493** | **275,039,382** |

`data/archive.json` maps each relative path to its archive stem, byte
count and SHA-256 digest. The reader requires exactly these regular files,
each once. The star replay combines them with `verify/star/` and
`data/star/` in a temporary directory. Under `data/star/sharp-count/jobs/`
the checkers read the large `low.json`, `direct.json` and `quartet1/a*.txt`
tables directly. The four `S4-*.json.zst` files there total 33,953,055
bytes. Each holds a single JSON document, decoded in memory.

## Cell trees

Both `data/four/m1_l4_grid.npy` and `data/five/roots.npy` store lower
and upper squared edge lengths as little-endian binary64 arrays. Their
shapes are `(4096, 2, 6)` and `(41959, 2, 10)`. The readers use these
files directly. At four sites `index.txt` gives the decision count for
each root in its second column. The counts partition `trace.bin` into
consecutive blocks, one byte per decision, 12,242,616 bytes in total.
Column four records an underflow flag for the root. It is a separate
diagnostic. The reference comparison requires both the decision bytes
and the entire index to match.

At five sites the edge order is `01 02 03 04 12 13 14 23 24 34`.
The [root census](verify/five/mass.cpp) compares 23 with 24 and 24
with 34 separately, using closed intervals. Of the 41,959 retained
roots, 1,806 have $H_{23}<L_{34}$. This stronger exclusion is available
later in the traversal.

Each five-site forest file concatenates independent Zstandard frames.
One frame holds one unit of newline-delimited text. A record starts with
the local task number, a binary path (`-` at the root) and a test code.
In each determinant call the mask indexes the one to four intervals
in **file order**, starting with bit zero. Each pair of endpoints must
satisfy $2^{-100} \le a_i < b_i \le 2^{20}$. Select before sorting
or merging. Only a selected interval with a successful sign check can
remove its closed range. A type `P` record can make zero new calls
and use inherited exclusions. See §§11.2 to 11.5 of the preprint.

| File in `data/five/` | Units | Stored bytes | Record bytes |
| --- | ---: | ---: | ---: |
| `forest-00.zst` | 308 | 25,130,406 | 285,971,234 |
| `forest-01.zst` | 448 | 24,929,104 | 282,840,893 |
| `forest-02.zst` | 328 | 11,544,556 | 126,440,675 |
| **Total** | **1,084** | **61,604,066** | **695,252,802** |

In `data/five/index.json`, `part`, `offset` and `length` select the
compressed frame. `nbytes` is its decoded length. `task_start` and
`task_bytes` select the matching block in `tasks.txt`. All offsets count
bytes from zero. The 42,952 tasks account for 16,888,790 records.
`tasks`, `records` and `walk` are SHA-256 digests of the task block,
decoded records and reconstructed traversal. During cell replay the
readers regenerate and compare traversals one unit at a time. Their
3,155,341,352 bytes are a cumulative total across units.

## Optional inspection

After the data check, use `zstd` and `tar` to restore the angular files
and inspect the first unit (`b00000`) in a new folder. The replay does
all decompression itself and ignores these copies.

```sh
(
set -e
mkdir -p runs
inspect=$(mktemp -d runs/inspect.XXXXXX)
for archive in data/*.tar.zst; do
    zstd -dc "$archive" | tar -xf - -C "$inspect"
done
head -c 44000 data/five/tasks.txt > "$inspect/tasks.txt"
head -c 7204 data/five/forest-00.zst | zstd -dc > "$inspect/records.txt"
wc -lc "$inspect/tasks.txt" "$inspect/records.txt"
shasum -a 256 "$inspect/tasks.txt" "$inspect/records.txt"
)
```

Expect 2,000 task lines and 4,234 record lines (57,502 record bytes).
Use the first index entry to check the two digests.
