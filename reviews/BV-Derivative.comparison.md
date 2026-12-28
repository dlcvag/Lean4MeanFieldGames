# Fidelity comparison: BV-Derivative

Auditor: antigravity (`antigravity-audit-1`). Date: 2026-11-10. Independent fidelity audit.

Fingerprint taken before reading the note or Lean: `6058c108f72f18fac56ef2db24f50695e96d68f1d9c69a8d53173e43bd1470fb`.

## Source premises and quantifiers reconstructed before reading the note or Lean

Source: Evans and Gariepy (2015), *Measure Theory and Fine Properties of Functions*, Revised Edition, Chapter 5, Section 5.1 ("Definitions, structure theorem"), printed pp. 193–198 (PDF pp. 209–214).

- **Standing setting (p. 193)**: $U \subseteq \mathbb{R}^n$ is an open subset of Euclidean space $\mathbb{R}^n$ equipped with $n$-dimensional Lebesgue measure $\mathcal{L}^n$ and the Euclidean norm $|\cdot|$.
- **Definition 5.1(i) (p. 194)**: A function $f \in L^1(U)$ has bounded variation in $U$ ($f \in BV(U)$) if
  $$\sup\left\{\int_U f\,\operatorname{div}\phi\,dx \;\middle|\; \phi \in C_c^1(U; \mathbb{R}^n),\; |\phi| \le 1\right\} < \infty.$$
  Remark (i) notes that functions in $BV(U)$ agreeing $\mathcal{L}^n$-a.e. are not identified.
- **Theorem 5.1 (Structure Theorem for $BV_{\text{loc}}$ functions, pp. 194–195) and Notation/Remarks (pp. 196–197)**: Let $f \in BV_{\text{loc}}(U)$. There exist a Radon measure $\mu = \|Df\|$ on $U$ and a $\|Df\|$-measurable function $\sigma : U \to \mathbb{R}^n$ with $|\sigma(x)| = 1$ for $\|Df\|$-a.e. $x \in U$ such that for all $\phi \in C_c^1(U; \mathbb{R}^n)$,
  $$\int_U f\,\operatorname{div}\phi\,dx = -\int_U \phi \cdot \sigma\,d\|Df\|.$$
  When $f \in BV(U)$, $f \in L^1(U)$ and $\|Df\|(U) < \infty$ (p. 196). Writing $[Df] \equiv \|Df\| \mathbin{\llcorner} \sigma = (\mu^1, \dots, \mu^n)$ where $\mu^i \equiv \|Df\| \mathbin{\llcorner} \sigma^i$ ($1 \le i \le n$), $[Df]$ is an $\mathbb{R}^n$-valued Radon measure (finite when $f \in BV(U)$), and componentwise integration by parts holds against scalar test functions $\varphi \in C_c^1(U)$:
  $$\int_U f \frac{\partial \varphi}{\partial x_i}\,dx = -\int_U \varphi\,d\mu^i \quad \text{for all } \varphi \in C_c^1(U),\; i = 1, \dots, n.$$

## Binder and hypothesis classification

The note covers `AnalysisBase.BoundedVariation.ScalarTest` and `AnalysisBase.BoundedVariation.HasBVGradient` in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` (lines 34–38 and 57–63), together with `E` (line 23) and `coordDeriv` (lines 26–27).

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `d : ℕ` | typing | Euclidean dimension $n$, indexing `E d := EuclideanSpace ℝ (Fin d)`. |
| `Ω : Set (E d)` | source | Domain subset $U \subseteq \mathbb{R}^d$. Openness (`IsOpen Ω`) is omitted from the predicate and placed as a hypothesis on theorems using it, per `SPEC_CHANGES` (3 November 2026, Decision D4). |
| `u : E d → ℝ` | source | Unquotiented scalar function on $\mathbb{R}^d$ restricted to $\Omega$, matching $f : U \to \mathbb{R}$ in Evans–Gariepy Remark (i) (p. 194). |
| `D : VectorMeasure (E d) (E d)` | ruled | Vector measure representing $[Du]$ on $\mathbb{R}^d$ extended by zero outside $\Omega$, per `SPEC_CHANGES` (3 November 2026, Decision D4) and `section 14` of `plan.md`. |
| `ScalarTest.val : E d → ℝ` | typing | Underlying scalar test function $\varphi : \mathbb{R}^d \to \mathbb{R}$. |
| `ScalarTest.regular : ContDiff ℝ 1 val` | source | $C^1$ regularity of the scalar test function $\varphi \in C_c^1(U)$. |
| `ScalarTest.compact : HasCompactSupport val` | source | Compactness of $\operatorname{supp}(\varphi)$ in $\mathbb{R}^d$. |
| `ScalarTest.inside : tsupport val ⊆ Ω` | source | Topological support $\overline{\{x \mid \varphi(x) \ne 0\}} \subseteq \Omega$, matching $\varphi \in C_c^1(U)$ extended by zero outside $U$. |
| `Integrable u (volume.restrict Ω)` | source | $u \in L^1(\Omega)$ with respect to Lebesgue measure, matching $f \in BV(U) \subseteq L^1(U)$ (pp. 194, 196). |
| `D.variation univ < ⊤` | source | Finite total variation $\|Du\|(\Omega) < \infty$ of the BV derivative measure for $u \in BV(\Omega)$ (p. 196). |
| `D.variation Ωᶜ = 0` | ruled | Zero variation outside $\Omega$ so `D` on ambient `E d` canonically represents a measure on $\Omega$, per `SPEC_CHANGES` (3 November 2026, Decision D4). |
| `∀ φ : ScalarTest d Ω` | source | Universal quantification over scalar test functions $\varphi \in C_c^1(\Omega)$. |
| `D.Integrable φ.val` | ruled | Guard ensuring the vector-measure integral `∫ᵛ x, φ.val x ∂•D` never evaluates via junk fallback; automatic for continuous compactly supported $\varphi$ and finite-variation $D$, per `SPEC_CHANGES` (3 November 2026, Decision D4). |
| `∀ i : Fin d` | source | Coordinate index $i \in \{1, \dots, d\}$. |
| `Integrable (fun x => u x * coordDeriv φ.val i x) (volume.restrict Ω)` | ruled | Guard ensuring the Lebesgue set integral never evaluates via junk fallback; automatic for $u \in L^1(\Omega)$ and bounded continuous $\partial_i \varphi$, per `SPEC_CHANGES` (3 November 2026, Decision D4). |
| `(∫ x in Ω, u x * coordDeriv φ.val i x) = -(∫ᵛ x, φ.val x ∂•D) i` | source | Componentwise integration by parts $\int_\Omega u \partial_i \varphi\,dx = -\int_\Omega \varphi\,dD_i$ (pp. 195–196). |

## Source against note; note against Lean

- **Source vs. note**: The note accurately presents Evans–Gariepy's distributional gradient measure $[Du] = (\mu^1, \dots, \mu^d)$ on $BV(\Omega)$ and documents the representation choices: ambient functions and vector measures on `E d` with `D.variation Ωᶜ = 0`, global $C^1$ tests with compact support in $\Omega$, openness left as a theorem hypothesis rather than bundled into the predicate, and explicit integrability conjuncts guarding both integrals.
- **Note vs. Lean**: The note's LaTeX formulas and prose match `ScalarTest` and `HasBVGradient` in `lean/AnalysisBase/Spec/BoundedVariation/Basic.lean` conjunct for conjunct.

## Five-point definition audit, junk values, and vacuity

1. **Body**: **PASS**. `ScalarTest` and `HasBVGradient` accurately encode $u \in L^1(\Omega)$, finite total variation $\|D\| < \infty$, support on $\Omega$, and the componentwise weak derivative identity $\int_\Omega u \partial_i \varphi\,dx = -\int_\Omega \varphi\,dD_i$ for all $\varphi \in C_c^1(\Omega)$ and $i \in \operatorname{Fin} d$.
2. **Carrier / type**: **PASS**. `E d := EuclideanSpace ℝ (Fin d)` carries the standard Euclidean norm (matching $|\sigma| = 1$ in Evans–Gariepy) and Lebesgue measure `volume`. `VectorMeasure (E d) (E d)` with `D.variation univ < ⊤` and `D.variation Ωᶜ = 0` represents finite $\mathbb{R}^d$-valued measures on $\Omega$ (independent proof sketch of equivalence to measures on open $\Omega$: pushforward along the subtype inclusion $\iota : \Omega \hookrightarrow \mathbb{R}^d$ gives a bijection between finite vector measures on the Borel $\sigma$-algebra of $\Omega$ and finite vector measures on $\mathbb{R}^d$ with zero variation on $\Omega^c$, preserving total variation and integrals of functions supported in $\Omega$).
3. **Representative independence**: **PASS**. Following Evans–Gariepy Remark (i) (p. 194), `HasBVGradient` takes an unquotiented function `u : E d → ℝ`, and every conjunct involving `u` (`Integrable u (volume.restrict Ω)`, `Integrable (fun x => u x * coordDeriv φ.val i x) (volume.restrict Ω)`, and `∫ x in Ω, u x * coordDeriv φ.val i x`) is invariant under $\mathcal{L}^d\mathbin{\llcorner}\Omega$-a.e. modification of `u` and independent of values of `u` on $\Omega^c$.
4. **Characterizes what the source means**: **PASS**. Componentwise integration by parts against all $\varphi \in C_c^1(\Omega)$ for $i = 1, \dots, d$ is equivalent by linearity to $\int_\Omega u \operatorname{div} \phi\,dx = -\int_\Omega \phi \cdot dD$ for all $\phi = (\varphi_1, \dots, \varphi_d) \in C_c^1(\Omega; \mathbb{R}^d)$. When $\Omega$ is open in $\mathbb{R}^d$, any $\varphi \in C_c^1(\Omega)$ extended by zero outside $\Omega$ belongs to `ScalarTest d Ω` and conversely, so no boundary compact-support trap arises.
5. **No arbitrary choice (`Classical.choose` or junk value)**: **PASS**. `HasBVGradient` is a relational `Prop` predicate rather than a `Classical.choose` witness. In `coordDeriv φ.val i x := fderiv ℝ φ.val x (EuclideanSpace.single i 1)`, `φ.regular : ContDiff ℝ 1 φ.val` ensures `φ.val` is differentiable everywhere so `fderiv` never takes its junk value `0`. Both the Bochner set integral and the vector-measure integral are explicitly guarded by `Integrable` conjuncts. Non-vacuity is witnessed by `hasBVGradient_zero` in `lean/AnalysisBase/BoundedVariation/Examples.lean`.

## Mechanical warnings and scope

No mechanical coherence warnings apply to `BV-Derivative`. None of the known traps (compact support on manifolds with boundary, $(L^\infty)^*$, vector-valued norm conventions—here `EuclideanSpace ℝ (Fin d)` has the $\ell^2$ norm matching Evans–Gariepy—or $L^1$ weak compactness) cause any discrepancy.

Verdict: PASS
