Verdict: PASS

# Fidelity Audit: `Integrable-Transverse-Power-Weight`

- **Note:** `vault/AnalysisBase/Lp/Integrable-Transverse-Power-Weight.md`
- **Lean declaration:** `AnalysisBase.Lp.integrable_one_add_norm_rpow_neg_sub_one`
- **Challenge:** `Challenges/AnalysisBase/Lp/HyperplaneSplitting.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Fix a dimension $d \ge 1$ and a real number $\delta > 0$.
- **Claim:** The function $y \mapsto (1 + \|y\|)^{-(d-1)-\delta}$ is Lebesgue integrable on $\mathbb{R}^{d-1}$. For $d = 1$, $\mathbb{R}^0$ is a single point with Dirac mass and the function is the constant $1$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{d : ℕ}` | source | Ambient dimension $d$; the transverse space is $\mathbb{R}^{d-1}$. |
| `(hd : 1 ≤ d)` | source | Ensures $d \ge 1$ so `d - 1` does not truncate under `ℕ` subtraction. |
| `{δ : ℝ}` | source | Excess decay exponent $\delta$. |
| `(hδ : 0 < δ)` | source | Ensures the exponent $r = (d - 1) + \delta$ strictly exceeds $\dim(\mathbb{R}^{d-1}) = d - 1$. |

## Proof sketch (project lemma, `plan.md` §7)

The space $E = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ (d - 1))$ is a finite-dimensional real normed space of dimension $d - 1$. Setting $r = (d - 1) + \delta$, the hypothesis $\delta > 0$ gives $\mathrm{finrank}_\mathbb{R}(E) = d - 1 < r$. By Mathlib's Japanese-bracket integrability lemma `integrable_one_add_norm` (which holds by polar coordinates for $d \ge 2$ and trivially on the singleton $\mathbb{R}^0$ with unit mass for $d = 1$), $y \mapsto (1 + \|y\|)^{-r} = (1 + \|y\|)^{-(d-1)-\delta}$ is integrable with respect to Lebesgue measure `volume` on $E$.

## Detailed comparison

1. **Quantifiers and exponent:** `-((d - 1 : ℕ) : ℝ) - δ` equals $-(d - 1) - \delta$ without natural-number underflow because `hd : 1 ≤ d`.
2. **Edge cases:** At `d = 1`, `EuclideanSpace ℝ (Fin 0)` is a singleton with Lebesgue/Dirac measure `1`, and `(1 + 0) ^ (-0 - δ) = 1` is integrable. Since $1 + \|y\| \ge 1 > 0$, `Real.rpow` never hits a singularity or junk value.
3. **Constants and witnesses:** None in the conclusion.
4. **Vacuity and fidelity:** Non-vacuous for all $d \ge 1$ and $\delta > 0$. The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
