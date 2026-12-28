# Independent comparison for `GU-Signed-Integral`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026) (`main.tex`, lines 334 and 505–507), for a finite signed Radon measure $\nu$ with Jordan decomposition $\nu = \nu^+ - \nu^-$ and a $|\nu|$-integrable (in particular continuous bounded) function $f$ on $Q$, the integral of $f$ against $\nu$ is
$$\int f\,d\nu := \int f\,d\nu^+ - \int f\,d\nu^-.$$

## Five definition checks

1. **Body:** `def integralSigned (ν : SignedMeasure (SpaceTime d)) (f : STField d) : ℝ := (∫ z, f z ∂(ν.toJordanDecomposition.posPart)) - ∫ z, f z ∂(ν.toJordanDecomposition.negPart)`. Exact Jordan-decomposition formula for $\int f\,d\nu$ whenever $f$ is integrable with respect to $|\nu| = \nu^+ + \nu^-$.
2. **Carrier and type:** Total function taking `{d : ℕ}`, `(ν : SignedMeasure (SpaceTime d))`, and `(f : STField d)`, returning `ℝ`.
3. **Well-definedness independent of representatives:** `SignedMeasure` has a unique Jordan decomposition (`toJordanDecomposition`), and both Bochner integrals depend only on the `|ν|`-a.e. equivalence class of `f`.
4. **Characterization vs. mere consistency:** Exact definition of $\int f\,d\nu$ for $|\nu|$-integrable functions `f`.
5. **Arbitrary choice and junk values:** Because `integralSigned` is total in `f`, each Bochner integral returns `0` if `f` is not integrable for that Jordan part. Both Statement and Fidelity explicitly document this totalization and note that every use (`IsBVCylinder.green` and `IsVISolution.variational`) applies `integralSigned` to a continuous spatially periodic `f` (hence bounded on $\bar Q$) and a finite `ν` carried by `cylinder T d`, where `f` is genuinely $|\nu|$-integrable. No `Classical.choose` is used.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(ν : SignedMeasure (SpaceTime d))` | source | Finite signed measure $\nu$ (used for $du_t$). |
| `(f : STField d)` | source | Integrand $f$ on space-time (test function $\varphi$ or test density $\mu$). |

## Note vs. Lean check

The note accurately describes `TimeDependentMFGChallenge.Cylinder.integralSigned`, the Jordan decomposition, the Bochner-integral totalization for non-integrable `f`, and why every use in the paper's definitions is an honest integral. No discrepancies found.
