Verdict: PASS

Note: `Wiener-Algebra-Fourier-Operations` (`vault/AnalysisBase/FunctionalAnalysis/Wiener-Algebra-Fourier-Operations.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that it is a project definition adapted from a private formalization).
Lean: `AnalysisBase.FunctionalAnalysis.diffFourier`, `AnalysisBase.FunctionalAnalysis.evalFourier`, `AnalysisBase.FunctionalAnalysis.RealFourier` (`lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that it is a project definition, the comparison checks the note's `## Statement` against all three Lean definitions:
- Derivative multiplier for $c : \mathbb{Z} \to \mathbb{C}$: $(Dc)_k = 2\pi i \, k \, c_k$.
- Fourier series evaluation for $a \in \mathbb{R}$: $(Fc)(a) = \sum_{k \in \mathbb{Z}} c_k e^{2\pi i k a}$ (or $0$ if not summable).
- Hermitian condition: $c_{-k} = \overline{c_k}$ for all $k \in \mathbb{Z}$.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(c : ℤ → ℂ)` | ruled (plan.md, section 7, project lemma) | Complex sequence over $\mathbb{Z}$ in `## Statement` |
| `(k : ℤ)` (in `diffFourier`) | ruled (plan.md, section 7, project lemma) | Frequency index $k \in \mathbb{Z}$ |
| `(a : ℝ)` (in `evalFourier`) | ruled (plan.md, section 7, project lemma) | Evaluation coordinate $a \in \mathbb{R}$ on the unit-period circle |

## Definition verdicts

- **Body:**
  - `diffFourier c k := (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * c k` matches $(Dc)_k = 2\pi i \, k \, c_k$.
  - `evalFourier c a := ∑' k : ℤ, c k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (a : ℂ))` matches $(Fc)(a) = \sum_{k \in \mathbb{Z}} c_k e^{2\pi i k a}$.
  - `RealFourier c := ∀ k : ℤ, c (-k) = star (c k)` matches $c_{-k} = \overline{c_k}$ for all $k \in \mathbb{Z}$ because `star` on `ℂ` is complex conjugation.
- **Carrier / type:** `diffFourier c : ℤ → ℂ`, `evalFourier c : ℝ → ℂ`, and `RealFourier c : Prop`, matching a multiplier operator on sequences, a $1$-periodic complex Fourier series on $\mathbb{R}$, and a reality predicate.
- **Well-definedness independent of representatives:** Functions `ℤ → ℂ` and `ℝ` are canonical without quotient representatives.
- **Characterization:** Exactly characterizes termwise differentiation of $1$-periodic Fourier series, Fourier series evaluation, and the Hermitian coefficient symmetry characterizing real-valued Fourier series.
- **Arbitrary choice / junk values:** No `Classical.choose`. When the Fourier series is not summable, `evalFourier` returns `tsum = 0`, which is explicitly disclosed in `## Statement` and `## Fidelity`.
