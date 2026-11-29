# D4 graph SAT repair replay, November 29, 2026

Scope: the graph binary and library, the four satisfiable seed controls, one seed exclusion, W287, and the two step 25 rules that use the nine SAT formulas. This is not a full driver run or a new density certification. The compiler was Apple clang 21.0.0 and the solver was CaDiCaL 3.0.1.

From the graph folder, with `cadical` on `PATH` and `DRAT_TRIM` pointing at the checker:

```sh
sh build.sh
sh tests/run_sat_controls.sh
sh tests/run_rules.sh
sh tests/run_api_test.sh
bin/d4graph step21 9,2,14,sat 10,3,5,sat 11,3,8,sat 14,4,5,sat 9,2,13
bin/d4graph step22
bin/d4graph step25 T12_next_frontier T13_W288_typed
```

Each positive control returned `s SATISFIABLE`, exit 10. The assignments passed the C++ clause check. A separate set-membership check of the recorded assignments against `d4graph seed_cnf` found:

| Seed | Assigned variables | Satisfied clauses |
|---|---:|---:|
| 9,2,14 | 1,099 | 2,400 |
| 10,3,5 | 701 | 1,793 |
| 11,3,8 | 1,416 | 3,388 |
| 14,4,5 | 2,051 | 6,525 |

The seed `9,2,13` and each of the following step 25 formulas returned `s UNSATISFIABLE`, exit 20, followed by `s VERIFIED`, exit 0. No input-empty-clause proof was used for these rows. Step 25 reported `PARTIAL_RUN_ONLY` for the two selected rules.

- `t12_C5_case_search`, `W284_one_anchor_C5_search`, `W284_two_anchor_C5_search`
- `t13_W288_typed_v2_case0_search`, `t13_W288_typed_v2_case1_search`, `t13_W288_typed_v2_case5_search`
- `t13_W288_typed_v2_case9_search`, `t13_W288_typed_v2_case32_search`, `t13_W288_typed_v2_case33_search`

Step 22 reported `D4_W287_REPLAY_PASS`. All six generated CNFs matched the expected digests. Every row had solver exit 20 with `s UNSATISFIABLE` and DRAT exit 0 with `s VERIFIED`:

| W287 profile | Case | Fresh proof bytes |
|---:|---:|---:|
| 0 | 1 | 12,607,065 |
| 1 | 1 | 16,481,476 |
| 1 | 6 | 37,550,156 |
| 1 | 10 | 63,149,684 |
| 1 | 39 | 54,268,732 |
| 1 | 8 | 177,658,624 |

The SAT/process regression suite reported `GRAPH_SAT_CONTROLS_PASS`. In particular, the fixture `p cnf 2 3` with clauses `1 0`, `0`, `-2 0` reproduced the real drat-trim diagnostic `c trivial UNSAT` and `s VERIFIED` with exit **1** when run directly. The repaired verifier instead identified input clause **2** without invoking drat-trim. The same code rejected an incomplete formula even when it contained an empty clause. On a nonempty-clause formula a fake checker printing the same messages and exiting 1 was rejected.

The 5,403 rule queries matched their golden output. The frontier API output matched the shipped receipt. The other ten UNSAT seeds and the other fifteen step 25 rules were not rerun here.

## Binary seed stream

A follow-up replaced **only step 21 UNSAT** text-proof storage. After `sh build.sh`, `sh tests/run_seed_stream.sh` returned `GRAPH_SEED_STREAM_CONTROLS_PASS`. The real `9,2,13` seed returned solver 20 / `s UNSATISFIABLE`, then checker 0 / `s VERIFIED`, with `proof_transport` equal to `validated binary DRAT stream`. All eleven failure controls rejected. These included a valid seed proof followed by an unterminated deletion, a syntactically valid false proof against real drat-trim, solver failure before FIFO open, and a checker exiting or dying while the producer slept. No full driver or largest-seed replay was run for this change.

The earlier interrupted release run left **453,910,749 bytes** of ASCII trace for `17,4,11` alone. This is a prefix, not a final size. A read-only `/usr/bin/time -l drat-trim FORMULA PARTIAL_PROOF -t 2` probe of that prefix reported **336,232,448 bytes maximum RSS** (321 MiB) and `s NOT VERIFIED`. This is a resource measurement, not evidence for UNSAT. It does not measure the completed proof or bound peak memory. Allow for GiB-scale checker memory on longer traces and for multiple solver/checker pairs when scheduling parallel groups. The step 21 UNSAT proof now uses zero disk bytes, irrespective of its final length; logs and CNFs are separate. Steps 22 and 25 still need their original disk allowance.
