Verdict: PASS

## Source & Premises Reconstruction

The note `vault/AnalysisBase/FunctionalAnalysis/Wiener-Algebra-Derivative-Estimate.md` is tagged `project-lemma` with `sources: []` (adapted from a private formalization of a paper by the author, per `plan.md`, section 7). Its statement defines the scope:
- With $A_\rho$ (`WienerSummable ρ`) and $\|\cdot\|_\rho$ (`wienerNorm ρ`) as in `[[Wiener-Algebra-Convolution-Bound]]`, let $(Dc)_k = 2\pi i k c_k$ (`diffFourier c k`).
- If $\rho < \rho'$ and $c \in A_{\rho'}$, then $Dc \in A_\rho$ (`wienerSummable_diffFourier`) and
  $$\|Dc\|_\rho \le \frac{2\pi}{e(\rho' - \rho)} \|c\|_{\rho'}$$
  (`wienerNorm_diffFourier_le`).
- Moreover, if $c$ is Hermitian ($c_{-k} = \overline{c_k}$ for all $k$, `RealFourier c`), then so is $Dc$ (`realFourier_diffFourier`).

## Comparison: Vault Note vs. Lean Declarations

All three declarations in `Challenges/AnalysisBase/FunctionalAnalysis/WienerAlgebra.lean` (backed by `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean`) match the vault statement:
- `wienerSummable_diffFourier {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ} (hc : WienerSummable ρ' c) : WienerSummable ρ (diffFourier c)`
- `wienerNorm_diffFourier_le {ρ ρ' : ℝ} (hρ : ρ < ρ') {c : ℤ → ℂ} (hc : WienerSummable ρ' c) : wienerNorm ρ (diffFourier c) ≤ (2 * Real.pi / (Real.exp 1 * (ρ' - ρ))) * wienerNorm ρ' c`
- `realFourier_diffFourier {a : ℤ → ℂ} (ha : RealFourier a) : RealFourier (diffFourier a)`

Note on `diffFourier`: `(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * c k` matches $(Dc)_k = 2\pi i k c_k$.

## Binder and Hypothesis Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{ρ ρ' : ℝ}` (in `wienerSummable_diffFourier`, `wienerNorm_diffFourier_le`) | ruled (plan.md, section 7, project lemma) | Real exponent parameters matching the project lemma statement. |
| `(hρ : ρ < ρ')` (in `wienerSummable_diffFourier`, `wienerNorm_diffFourier_le`) | ruled (plan.md, section 7, project lemma) | Strict inequality $\rho < \rho'$ stated in the note; keeps denominator $e(\rho' - \rho) > 0$. |
| `{c : ℤ → ℂ}` (in `wienerSummable_diffFourier`, `wienerNorm_diffFourier_le`) | ruled (plan.md, section 7, project lemma) | Complex Fourier coefficient sequence matching the note. |
| `(hc : WienerSummable ρ' c)` (in `wienerSummable_diffFourier`, `wienerNorm_diffFourier_le`) | ruled (plan.md, section 7, project lemma) | Membership $c \in A_{\rho'}$ stated in the note; avoids `tsum` junk `0`. |
| `{a : ℤ → ℂ}` (in `realFourier_diffFourier`) | ruled (plan.md, section 7, project lemma) | Complex Fourier coefficient sequence matching the note. |
| `(ha : RealFourier a)` (in `realFourier_diffFourier`) | ruled (plan.md, section 7, project lemma) | Hermitian symmetry $a_{-k} = \overline{a_k}$ stated in the note. |

## Vacuity, Junk Values, and Proof Sketch

- **Junk values:** The strict hypothesis `hρ : ρ < ρ'` guarantees `Real.exp 1 * (ρ' - ρ) > 0`, preventing division-by-zero junk in the Cauchy bound. Hypothesis `hc : WienerSummable ρ' c` ensures genuine convergence of `wienerNorm ρ' c` and `wienerNorm ρ (diffFourier c)`. `realFourier_diffFourier` is algebraic and involves no `tsum` or limits.
- **Non-vacuity:** Non-vacuous; e.g., $c = \delta_1$ ($c_1 = 1$, $0$ elsewhere) and $\rho = 0 < 1 = \rho'$.
- **Proof sketch:** For $x = \lvert k \rvert \ge 0$ and $\delta = \rho' - \rho > 0$, $\delta x \le e^{\delta x - 1}$ (from $y + 1 \le e^y$ with $y = \delta x - 1$) yields $x e^{-\delta x} \le (e\delta)^{-1}$. Writing $\lVert 2\pi i k c_k \rVert e^{\rho \lvert k \rvert} = 2\pi \lvert k \rvert e^{-(\rho' - \rho)\lvert k \rvert} \cdot \lVert c_k \rVert e^{\rho' \lvert k \rvert} \le \frac{2\pi}{e(\rho' - \rho)} \lVert c_k \rVert e^{\rho' \lvert k \rvert}$ gives summability (`wienerSummable_diffFourier`) and the norm bound (`wienerNorm_diffFourier_le`). For `realFourier_diffFourier`, $\text{star}(2\pi i (-k) a_{-k}) = -2\pi (-i)(-k)\overline{a_{-k}}$ simplifies to $2\pi i (-k) a_{-k} = \text{diffFourier } a (-k)$ from $a_{-k} = \overline{a_k}$.
- **Mechanical warnings:** `mfg.py coherence` reports no warnings for this note.
