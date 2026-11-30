# Review of the full-cell endpoint

**Scope:** all four-dimensional packings of unit balls. The cropped quotient is below `0.628071145232134`. The new strict ceiling for full cells is `0.627861660809877`. This is a computer-assisted proof. It is not a Lean proof and has not undergone independent human review.

## Mathematics and release inputs

On November 30, 2026, a separate GPT-6.2 Astra reviewer (medium reasoning) audited the preprint and the release file set. The reviewer built the driver and exterior checker in an isolated copy without any ignored TeX, existing binaries or private research inputs. The exterior output matched `data/flag-endpoint.json` byte for byte. The written proof is in `paper.pdf`.

The reviewer checked saturation and boundary counting, the direction of nearest-point projection, the flag Gram comparison, the Jacobian, the moment recurrence and positivity of the discarded series tail. Independent integration of uniform-simplex monomials checked the first five nonconstant moments. A separate downward-rounded calculation through degree 65,536 gave an exterior fraction above `0.0003335361349548564107178033152674369`. The exact gap between the printed ceiling and `b(1-p0)` is `3.962596101886355576e-16` using the conservative rational inputs in the endpoint file.

The reviewer traced the inherited 17 cases, key slack and graph payments and the crop link. In particular the base link proves a bound for each cropped cell, not just a global density estimate. The reviewer did not independently regenerate every Bernstein cover or rerun every SAT proof.

## Corrections made

- The manuscript now states explicitly that both old cropped quotients exceed the new theorem's ceiling. The November 29 replay checked the cropped package, not the new exterior step.
- The five tied graph profiles limit the retained abstract census, not the stronger inequality on packing-realizable graphs. The endpoint keeps the old payment and does not spend the additional slack.
- The paper identifies the reversed inequality printed in the cited flag lemma and proves the direction used. The quick driver's warning now explicitly lists the skipped exterior endpoint.

## Negative controls

In disposable builds, truncating the series after degree eight, demanding an exterior fraction of `0.000333536134954857`, or demanding a final ceiling of `0.627861660809876` each made the exterior checker exit one. The unmodified checker exited zero and reproduced the shipped endpoint. A successful standalone exterior check assumes the crop bound: only the full driver verifies the combined package.

## Full replay, November 30

The coordinator built from the release file list in a new external directory and ran the full driver with five jobs and two base workers. All **30 of 30 rows passed** in 1,661 seconds; the driver printed `D4_PACKAGE_CHECK_PASS` and exited zero. See the [actual per-row summary](data/flag-full-replay.json). No saved solver result replaced a row. The only subsequent driver changes were to quick-mode wording and a comment; no mathematical input or full-check logic changed. The rebuilt final quick driver returned `D4_PACKAGE_QUICK_CHECK_PASS` with 13 skipped rows, explicitly including step 27. Neither the archived full receipt nor a quick pass substitutes for running a full check.
