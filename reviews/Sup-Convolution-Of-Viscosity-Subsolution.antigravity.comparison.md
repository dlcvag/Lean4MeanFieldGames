# Fidelity audit: `Sup-Convolution-Of-Viscosity-Subsolution`

- **Note:** `vault/PDEBase/HamiltonJacobi/Sup-Convolution-Of-Viscosity-Subsolution.md`
- **Lean declarations:**
  - `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_shift`
  - `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_norm_le`
  - `PDEBase.HamiltonJacobi.lipschitzWith_quadraticSupConvolution`
  - `PDEBase.HamiltonJacobi.quadraticSupConvolution_isStaticViscositySubsolution_min`
- **Challenge:** `Challenges/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean` (lines 27–84) and `Challenges/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.json`
- **Implementation:** `lean/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean` (lines 54–249)
- **Fingerprint:** `0c4cdceacedfda83cd5d857383a7e9909f248c3e857a22554e749ca7055a06c7`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix F, Example F.3 (`appendix-sup-convolution.tex`, lines 115–144).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-sup-convolution.tex` (lines 115–144):
- Let $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ be a Hamiltonian, let $u : \mathbb{R}^n \to \mathbb{R}$ be bounded and upper semicontinuous with $\|u\|_{L^\infty(\mathbb{R}^n)} \le M$ ($M > 0$; pointwise $|u(y)| \le M$), and assume $u$ is a viscosity subsolution of $H(x, Du(x)) \le 0$ in $\mathbb{R}^n$.
- For each $\varepsilon > 0$, let $u^\varepsilon$ be the sup-convolution of $u$ and $\delta = 2\sqrt{M\varepsilon}$. Then:
  1. $u^\varepsilon$ is a viscosity subsolution of $H(x + \varepsilon Du^\varepsilon(x), Du^\varepsilon(x)) \le 0$ in $\mathbb{R}^n$ (`\eqref{eq: HJ sup-conv 2}`, lines 128–130);
  2. $u^\varepsilon$ is a viscosity subsolution of $|Du^\varepsilon(x)| \le \delta/\varepsilon$ in $\mathbb{R}^n$ (lines 132–134);
  3. $u^\varepsilon$ is Lipschitz in $\mathbb{R}^n$ with Lipschitz constant $\delta/\varepsilon$ (line 135);
  4. with $\widetilde{H}(x, p) = \min_{|z| \le \delta} H(x + z, p)$, $u^\varepsilon$ is a viscosity subsolution of $\widetilde{H}(x, Du^\varepsilon(x)) \le 0$ in $\mathbb{R}^n$ (lines 136–143).

## Binder and hypothesis audit

### `quadraticSupConvolution_isStaticViscositySubsolution_shift`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `ε` | `{ε : ℝ}` | source | Sup-convolution parameter $\varepsilon$. |
| `M` | `{M : ℝ}` | source | Uniform bound $M$ on $u$ (drops unneeded $M > 0$; $M \ge 0$ follows from `hbound`). |
| `hε` | `(hε : 0 < ε)` | source | Positivity $\varepsilon > 0$ (line 124). |
| `H` | `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(x, p)$; continuity is not needed for the shifted equation, strengthening the source. |
| `u` | `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$ (line 118). |
| `husc` | `(husc : UpperSemicontinuous u)` | source | Upper semicontinuity of $u$ (line 118). |
| `hbound` | `(hbound : ∀ y, abs (u y) ≤ M)` (written with absolute-value bars in Lean) | source | Pointwise bound $\lvert u(y) \rvert \le M$ (line 119). |
| `hsub` | `(hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u)` | source | $u$ is a static viscosity subsolution of $H(x, Du) \le 0$ on $\mathbb{R}^n$ (lines 120–122). |

### `quadraticSupConvolution_isStaticViscositySubsolution_norm_le` and `lipschitzWith_quadraticSupConvolution`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$. |
| `ε` | `{ε : ℝ}` | source | Sup-convolution parameter $\varepsilon$. |
| `M` | `{M : ℝ}` | source | Uniform bound $M$ on $u$ ($M \ge 0$ follows from `hbound`). |
| `hε` | `(hε : 0 < ε)` | source | Positivity $\varepsilon > 0$. |
| `u` | `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$ (omitting `H` and `hsub` strictly strengthens parts 2 and 3). |
| `husc` | `(husc : UpperSemicontinuous u)` | source | Upper semicontinuity of $u$ (line 118). |
| `hbound` | `(hbound : ∀ y, abs (u y) ≤ M)` (written with absolute-value bars in Lean) | source | Pointwise bound $\lvert u(y) \rvert \le M$ (line 119). |

### `quadraticSupConvolution_isStaticViscositySubsolution_min`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Ambient dimension $n$. |
| `ε` | `{ε : ℝ}` | source | Sup-convolution parameter $\varepsilon$. |
| `M` | `{M : ℝ}` | source | Uniform bound $M$ on $u$. |
| `hε` | `(hε : 0 < ε)` | source | Positivity $\varepsilon > 0$. |
| `H` | `{H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | source | Hamiltonian $H(x, p)$ (line 117). |
| `hH_cont` | `(hH_cont : Continuous (Function.uncurry H))` | source | $H \in C(\mathbb{R}^n \times \mathbb{R}^n)$ (line 117), ensuring the infimum over the closed ball is attained as a genuine minimum. |
| `u` | `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | source | Function $u : \mathbb{R}^n \to \mathbb{R}$. |
| `husc` | `(husc : UpperSemicontinuous u)` | source | Upper semicontinuity of $u$ (line 118). |
| `hbound` | `(hbound : ∀ y, abs (u y) ≤ M)` (written with absolute-value bars in Lean) | source | Pointwise bound $\lvert u(y) \rvert \le M$ (line 119). |
| `hsub` | `(hsub : IsStaticViscositySubsolution Set.univ (fun x _ p => H x p) u)` | source | $u$ is a static viscosity subsolution of $H(x, Du) \le 0$ on $\mathbb{R}^n$ (lines 120–122). |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Constants:** None are existential. The radius $\delta = 2\sqrt{M\varepsilon}$ (`2 * Real.sqrt (M * ε)`) and Lipschitz/gradient bound $\delta / \varepsilon = 2\sqrt{M\varepsilon} / \varepsilon$ (`⟨2 * Real.sqrt (M * ε) / ε, by positivity⟩`) match Example F.3 verbatim. Since `M ≥ 0` (from `hbound 0`) and `0 < ε`, `M * ε ≥ 0` and `ε ≠ 0`, so neither `Real.sqrt` nor division takes a junk value.
- **Definitions in closure:**
  - `IsStaticViscositySubsolution Set.univ F u` (`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73–77`): on the open set `Set.univ`, `frechetSuperdiffWithin Set.univ u x` coincides with the ambient Fréchet superdifferential `frechetSuperdiff u x` ($D^+ u(x)$), matching Tran's Definition 1.9 (with `F(x, r, p)` independent of `r` and regularity `UpperSemicontinuous u` supplied explicitly).
  - `quadraticSupConvolution ε u` (`lean/AnalysisBase/Spec/Convex/QuadraticSupConvolution.lean:30–32`): under `0 < ε` and `∀ y, |u y| ≤ M`, the supremum is over a nonempty set bounded above by `M`, so no `sSup` junk value arises.
  - Perturbed Hamiltonian in part 4: `sInf ((fun z => H (x + z) p) '' Metric.closedBall 0 (2 * Real.sqrt (M * ε)))`. Since `0 ≤ 2 * Real.sqrt (M * ε)`, the closed ball in `EuclideanSpace ℝ (Fin n)` is nonempty and compact; by `hH_cont`, the image is nonempty and compact, so `sInf` is the attained minimum $\min_{|z| \le \delta} H(x + z, p)$ and never a conditionally complete lattice junk value.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Satisfiable by $u \equiv 0$, $M = 0$, $\varepsilon = 1$, $H(x, p) = \|p\|$ (where $u^\varepsilon \equiv 0$ is a subsolution). Non-trivial: dropping `hsub` breaks parts 1 and 4 (take $u \equiv 0$, $H \equiv 1$); dropping `husc` breaks parts 1 and 4 (for $u(y) = 1$ on $\mathbb{R} \setminus \{0\}$ and $u(0) = 0$, $u^\varepsilon \equiv 1$ has $0 \in D^+ u^\varepsilon(0)$ even if $H(0, 0) > 0$ while $u$ has empty superdifferential at $0$).
- **Challenge/implementation match:** `Challenges/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean:32–83` matches `lean/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.lean:59–100` and `217–227`, and `Challenges/PDEBase/HamiltonJacobi/SupConvolutionSubsolution.json:5–8`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-sup-convolution.tex`, lines 115–144; omission of `Continuous H` in parts 1–3; `sInf` vs attained minimum; pointwise bound vs $L^\infty$ notation), and vacuity check accurately match all four Lean declarations and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Sup-Convolution-Of-Viscosity-Subsolution` (the note links to both Lean dependencies: `[[Quadratic-Sup-Convolution]]` and `[[Static-Viscosity-Subsolution]]`).
