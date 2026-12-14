# Auditing the cubic count

The local claim is $B \le 24$ at each centre, with equality precisely when the positive support is a regular 24-cell of radius two. Read **Certificates for the cubic count** and **Pairing and rigidity near the regular 24-cell** in the paper alongside the checks below.

From the outer `data/` directory, use the environment in the [README](README.md#requirements) and choose a fresh output directory.

```sh
python -B verify/check.py --mode stars --out runs/stars
```

Require exit zero and `PASS_D4_STARS groups=4` followed by the manifest hash. [The driver](verify/stars.py) unpacks the tables automatically. [The four checks](verify/star/assembly/final/local.py) leave transcripts named `geometry.txt`, `kissing.txt`, `low.txt` and `joint.txt` in the output directory.

## From mass 24 to small excess

The witness paths below start in [data/star/sharp-count](data/star/sharp-count/). A quartet directory supplies `Z.json` for the pair kernel, `face.json` for the shared face polynomial and a compressed `S4` slack.

| Argument | Witnesses | Check |
| --- | --- | --- |
| At most 78 sites | `count_certificates.json`, cutoff `3/4` | [Sturm sequence](verify/star/sharp-count/team/ashell/cap.py) |
| Dispersion $Z < 0.254675$ | `jobs/s2tdl2/direct.json`, `jobs/s2tdq2/S4-2.json.zst` and its quartet directory | [Weighted rows](verify/star/sharp-count/step2/proof/Direct.hpp) |
| Marked row I | `jobs/s2al4/low.json`, `jobs/s2axp1/interval.json`, `jobs/s2aq4/S4-3.json.zst` | [Marked rows](verify/star/sharp-count/step2/proof/Marked.hpp) |
| Marked row II | `jobs/s2cl3/{low,extras}.json`, `jobs/s2cp3/split.json`, `jobs/s2cq3/S4-3.json.zst` | [Singleton extension](verify/star/sharp-count/step2/proof/Angular.hpp) |
| Harmonic upper bound | `team/flags/box.json`, `jobs/zk2/Z.json`, `jobs/qr2/face.json`, `jobs/improve4/S4-5.json.zst` | [Energy difference](verify/star/sharp-count/quartet/verify.py) |
| Exterior lower bound | `team/holes/s3joint.json` supplies the five harmonic prices for **both** bounds | [Exterior matrices](verify/star/sharp-count/team/holes/exterior.py) |

In `joint`, [the first expansion](verify/star/sharp-count/step2/verify_half_b.py) and [the C++ cross-check](verify/star/sharp-count/step2/verify_cpp.py) verify the [three certificates](data/star/sharp-count/step2/proof/inputs.sha256) across 1,013 matrices and 223,839 quartet coefficients.

## Which intervals enter the proof?

The intervals in the table refer to the loss $D$ among the nearest 24 neighbours. The same two angular inequalities apply in different ranges once their geometric hypotheses have been checked.

| Use | Row I | Row II | Where to check |
| --- | --- | --- | --- |
| Main proof at mass **exactly 24** | $[0.003,0.08]$ | $[0.08,0.16]$ | [Endpoint comparisons](verify/star/assembly/short.py) in `geometry` |
| Supplement at the original radii | $[0.00245,0.09]$ | $[0.09,0.2]$ | [Rational checks](verify/star/sharp-count/step2/proof/Audit.hpp) and [ball checks](verify/star/sharp-count/step2/proof/Final.hpp) in `joint` |
| Historical proposals | $[0.0428,0.09]$ | $[0.16,0.2]$ | The [reader](verify/star/sharp-count/step2/proof/Triple.hpp) checks the stored `start` and `end` fields as metadata only. |

The supplementary argument in §7.9 of the paper assumes $24-10^{-6}\le B\le24$ and derives a contradiction if a neighbour lies at distance $d\in[2.08,2.72]$. The [dispersion allowance](verify/star/sharp-count/step2/allowance.py) pays for a mass shortfall of at most $10^{-6}$. The [marked comparisons](verify/star/sharp-count/step2/bridge.py) allow $10^{-5}$ when choosing the marks, so row I reaches squared norm one at $D=0.08001$. For $D<0.00245$, [the single mark](verify/star/sharp-count/step2/gap.py) is $5/16$.

The [independent Sturm check](../audit/check_radial.py) reads the printed bounds in [§7.6](../latex/sections/stars.tex) and [§7.9](../latex/sections/radial.tex). Run it from the outer `data/` directory with Python 3.14. It needs no compiled workers.

```sh
python -IB ../audit/check_radial.py
```

For §7.6 it charges the five printed residual errors with their respective multiplicities. The full expansions establish the errors themselves. Write $V_{\rm rem}$ for $V$ minus the harmonic terms and $p$ for the printed lower bound on the sum of $V$ over the 276 pairs. The check forms $276V_{\rm rem}-p$ from the two sets of exact coefficients. It also checks the three upper bounds for §7.9. All five polynomials are strictly positive at both endpoints. The Sturm counts below exclude interior roots. The mapped coordinate $x\in[-1,1]$ is affine in the cosine. For rows I and II the cosine is $t=(c-1+(c+1)x)/2$, where $c$ is the cap of that row.

| Polynomial in the mapped coordinate | Degree | Variations at $-1$ | Variations at $1$ |
|---|---:|---:|---:|
| $276V_{\rm rem}-p$, row I | 16 | 8 | 8 |
| $276V_{\rm rem}-p$, row II | 21 | 11 | 11 |
| $6.870035917-M_j$, each of $j=0,1,2$ | 16 | 8 | 8 |

Using the printed upper bounds for all four shortfall terms gives $C\le 2108591231804529/44000000000<47922.528$.

The [radial grid](verify/star/sharp-count/step2/proof/Grid.hpp) divides the **distance** interval $[2.08,2.72]$ into 5,120,000 closed cells. On each $[l,h]$ it checks $24-10^{-6}-w(h)<24-w(l)-5\cdot10^{-7}$. The mass gap supplies the premise that $B-w(d)$ lies below the left side. The density proof uses only the exact-mass argument.

## Pairing and rigidity

The original certificate comes from David de Laat, Nando M. Leijenhorst and Willem H. H. de Muinck Keizer, [*Optimality and uniqueness of the D4 root system*](https://arxiv.org/abs/2404.18794v2). The [4TU.ResearchData archive](https://doi.org/10.4121/74ce1c25-6fca-4680-8a36-e9c18e7e9594) lists the MIT license. Its 331 files under `LasserreSphericalCodes/proofs/4_24/` are divided between [kissing-0](data/kissing-0.tar.zst) and [kissing-1](data/kissing-1.tar.zst). The [member index](data/archive.json) records sizes and SHA-256 hashes.

1. In `kissing`, [the exact identities](verify/star/assembly/archive/Identities.hpp) check 127 matrices and all ordered unions. They compare the regenerated frame and lower-order coefficients with [frames](data/frames.tar.zst) and [lower-orders](data/lower-orders.tar.zst).
2. In `low`, [the perturbation check](verify/star/sharp-count/perturb/replay.py) uses `jobs/quartet1/a1.txt` through `a6.txt` and `jobs/anti4/proposal6.json`. It bounds the quartet contribution above cosine $1/2$ and checks the matching inequality.
3. The paper rounds the twelve matched lines and aligns the directions. In `geometry`, [the tangent check](verify/star/sharp-count/team/apair/tangent.py) reconstructs the 96 contact edges and the integer quadratic form from the roots.
