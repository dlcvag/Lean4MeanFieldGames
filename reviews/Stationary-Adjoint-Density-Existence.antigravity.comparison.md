# Fidelity audit: `Stationary-Adjoint-Density-Existence`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Stationary-Adjoint-Density-Existence.md`
- **Challenge declaration:** `PDEBase.HamiltonJacobi.existsUnique_stationaryAdjointDensity` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:74-79`, config `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.1, `eq: adjoint 0 ep` and unnumbered existence/uniqueness prose (lines 1038–1049), under `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30) and `eq: cell 0 ep` (lines 940–944); authorized as a `project-lemma` under `plan.md` section 7 (line 547) and owner decisions 2 and 7 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 337–342, 870, 884, 889)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `206e8cae87cb72dae9327d605f0915a590d0fc8e11f09f1dc97e575c7413d421`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.1 (lines 18–30, 940–944, 1038–1049):
- Standing Chapter 7 assumption `eq: H weak KAM` / `eq: L weak KAM` (lines 18–30): $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{pp} H \le \theta^{-1} I_n$ and corresponding Tonelli Lagrangian $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ with $\theta I_n \le D^2_{vv} L \le \theta^{-1} I_n$.
- For $\varepsilon > 0$, let $u^\varepsilon$ be a periodic classical solution of the viscous cell problem `eq: cell 0 ep`: $H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon + c$ in $\mathbb{T}^n$ (lines 942, 950; classical $C^2$ solution per owner decision 7).
- Linearizing `eq: cell 0 ep` around $u^\varepsilon$ gives $\mathcal{L}^\varepsilon[\phi] = D_p H(x, Du^\varepsilon) \cdot D\phi - \varepsilon \Delta \phi$, whose formal adjoint equation `eq: adjoint 0 ep` is
  $$(\mathcal{L}^\varepsilon)^*[\sigma^\varepsilon] = -\operatorname{div}\bigl(D_p H(x, Du^\varepsilon)\sigma^\varepsilon\bigr) - \varepsilon \Delta \sigma^\varepsilon = 0 \qquad \text{in } \mathbb{T}^n.$$
- On lines 1046–1048, Tran states in unnumbered prose without proof that $0$ is the principal eigenvalue of $(\mathcal{L}^\varepsilon)^*$, so `eq: adjoint 0 ep` admits a unique nonnegative solution $\sigma^\varepsilon$ with $\int_{\mathbb{T}^n} \sigma^\varepsilon(x)\,dx = 1$. Formalizing this as an explicit `project-lemma` ensures Lemma 7.24 and Theorem 7.23 are non-vacuous.

## Binder and hypothesis table

Every binder and hypothesis of `PDEBase.HamiltonJacobi.existsUnique_stationaryAdjointDensity` (`Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:74-79`), including every field of `IsPeriodicTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`) and every conjunct of `IsViscousCellSolution` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:53-59`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `standing` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$). |
| `{θ : ℝ}` | `standing` | Uniform convexity/boundedness constant $\theta$ in `eq: L weak KAM` (`chapter-weakkam.tex`, lines 24–30). |
| `{L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}` | `standing` | Periodic Tonelli Lagrangian $L(y, v)$ with Hamiltonian `H = hamOfTonelli L` (`chapter-weakkam.tex`, lines 18–30). |
| `hL.theta_pos : 0 < θ` | `standing` | $\theta > 0$ (`chapter-weakkam.tex`, line 27). |
| `hL.periodic : ∀ v, IsPeriodic (fun y => L y v)` | `standing` | $\mathbb{Z}^n$-periodicity of $L$ (`chapter-weakkam.tex`, line 27). |
| `hL.contDiff : ContDiff ℝ 2 (Function.uncurry L)` | `standing` | $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ (`chapter-weakkam.tex`, line 27). |
| `hL.hess_lower : ∀ y v w, θ * ‖w‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (L y)) v w w` | `standing` | $\theta I_n \le D^2_{vv} L(y, v)$ (`chapter-weakkam.tex`, line 28). |
| `hL.hess_upper : ∀ y v w, fderiv ℝ (fderiv ℝ (L y)) v w w ≤ θ⁻¹ * ‖w‖ ^ 2` | `standing` | $D^2_{vv} L(y, v) \le \theta^{-1} I_n$ (`chapter-weakkam.tex`, line 28). |
| `{ε : ℝ}` | `source` | Viscosity parameter $\varepsilon$ (`chapter-weakkam.tex`, line 940). |
| `(hε : 0 < ε)` | `source` | $\varepsilon > 0$ (`chapter-weakkam.tex`, line 940). |
| `{c : ℝ}` | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 2, line 884)` | Viscous cell constant $c = \overline{H}^\varepsilon(0)$, uniquely forced by `(hL, hε, hu)`. |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Viscous cell solution $u^\varepsilon$ (`chapter-weakkam.tex`, lines 942, 949, 1044). |
| `hu` conjunct 1 (`ContDiff ℝ 2 u`) | `ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decision 7, lines 329–332, 889; plan.md, section 7, line 547)` | Classical $C^2$ regularity of $u$ replacing Tran's unproved smoothness claim. |
| `hu` conjunct 2 (`IsPeriodic u`) | `source` | $\mathbb{Z}^n$-periodicity encoding $u$ on $\mathbb{T}^n$. |
| `hu` conjunct 3 (`∀ x, hamOfTonelli L x (gradient u x) = ε * Δu x + c`) | `source` | Viscous cell PDE `eq: cell 0 ep` (`chapter-weakkam.tex`, line 942). |

## Constants and witness dependencies

- The unique existence conclusion `∃! σ : EuclideanSpace ℝ (Fin n) → ℝ, IsStationaryAdjointDensity (hamOfTonelli L) ε u σ` determines a single function `σ` (pointwise everywhere on $\mathbb{R}^n$, because `Continuous σ` and `IsPeriodic σ` leave no almost-everywhere ambiguity) from `n`, `θ`, `L`, `ε`, `c`, and `u`.

## Proof sketch (project lemma check)

1. **Dimension $n = 0$:** `EuclideanSpace ℝ (Fin 0)` is the singleton `{0}` with `volume (euclideanCell 0) = 1`, so `σ ≡ 1` is the unique continuous periodic unit-mass function (and every test identity holds trivially since `gradient` and `∑ i : Fin 0` are `0`).
2. **Existence ($n \ge 1$):** Under `hL`, `H = hamOfTonelli L` is $C^2$ and $\mathbb{Z}^n$-periodic in $x$; combined with `hu` (`ContDiff ℝ 2 u` and `IsPeriodic u`), the drift $b(x) = D_p H(x, Du(x))$ is $C^1$ and $\mathbb{Z}^n$-periodic on $\mathbb{R}^n$. For $\varepsilon > 0$, the uniformly elliptic operator $\mathcal{L}^\varepsilon \varphi = b \cdot D\varphi - \varepsilon \Delta \varphi$ on $\mathbb{T}^n$ is Fredholm of index $0$ from $C^{2,\alpha}(\mathbb{T}^n)$ to $C^{0,\alpha}(\mathbb{T}^n)$ (or $W^{2,p}(\mathbb{T}^n)$ to $L^p(\mathbb{T}^n)$ for $p > n$), and by the strong maximum principle $\ker(\mathcal{L}^\varepsilon)$ consists strictly of constants. Alternatively, by Lax–Milgram / Fredholm alternative for $-\varepsilon \Delta + b \cdot D + \lambda$ with $\lambda > 0$ large, the compact positive resolvent operator $T_\lambda = (\mathcal{L}^\varepsilon + \lambda I)^{-1}$ on $C(\mathbb{T}^n)$ satisfies the hypotheses of the Krein–Rutman theorem with spectral radius $\lambda^{-1}$ attained as a simple eigenvalue, yielding a continuous periodic positive eigenfunction $\sigma$ with $\int_{\mathbb{T}^n} \sigma\,dx = 1$ solving $(\mathcal{L}^\varepsilon)^* \sigma = 0$ in the sense of distributions against $C^2(\mathbb{T}^n)$ test functions (i.e., `IsStationaryAdjointDensity`).
3. **Uniqueness ($n \ge 1$):** Suppose $\sigma_1, \sigma_2$ satisfy `IsStationaryAdjointDensity`. Then $\eta = \sigma_1 - \sigma_2$ is continuous, $\mathbb{Z}^n$-periodic, satisfies $\int_{(0,1]^n} \eta\,dx = 0$, and satisfies $\int_{(0,1]^n} (\mathcal{L}^\varepsilon \varphi) \eta\,dx = 0$ for all periodic $\varphi \in C^2(\mathbb{R}^n)$. Because $\mathrm{ran}(\mathcal{L}^\varepsilon|_{C^{2,\alpha}(\mathbb{T}^n)})$ has codimension $1$ in $C^{0,\alpha}(\mathbb{T}^n)$ and contains no nonzero constant (by the strong maximum principle or testing against $\sigma_1 > 0$), every $f \in C^\infty(\mathbb{T}^n)$ admits $k_f \in \mathbb{R}$ and periodic $\varphi \in C^2(\mathbb{R}^n)$ with $\mathcal{L}^\varepsilon \varphi = f - k_f$. Hence $\int_{(0,1]^n} f \eta\,dx = 0$ for all smooth periodic $f$, forcing $\eta \equiv 0$ pointwise everywhere by continuity and $\mathbb{Z}^n$-periodicity.

## Comparison checks

- **Project-lemma compliance (`plan.md` section 7, line 547):** Passed. `vault/PDEBase/HamiltonJacobi/Stationary-Adjoint-Density-Existence.md` carries `project-lemma` in `tags` and states plainly in `## Fidelity` item 1 that Tran asserts existence and uniqueness in prose (`chapter-weakkam.tex`, lines 1044–1048) with no proof or theorem number.
- **Source against note:** Faithful. Every assumption (`Periodic-Tonelli-Lagrangian`, `ε > 0`, `Viscous-Cell-Solution` at `c`) and unique existence in the `Stationary-Adjoint-Density` class match the note and Section 7.2.1 cleanly.
- **Note against Lean:** Exact match between `## Statement` and `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:74-79`.
- **Vacuity and junk values:** Non-vacuous ($L(x, v) = \frac{1}{2}\lVert v \rVert^2$, $u = 0$, $c = 0$, unique density $\sigma \equiv 1$). Both `σ` (`Continuous`, `IsPeriodic`) and test functions `φ` (`ContDiff ℝ 2`, `IsPeriodic`) are classical, eliminating derivative and integral junk values.
- **Readability and weak targets:** Clear, faithful statement keeping Lemma 7.24 (`Viscous-Cell-Hessian-Adjoint-Bound`) and Theorem 7.23 non-vacuous.
- **Challenge configuration:** `PDEBase.HamiltonJacobi.existsUnique_stationaryAdjointDensity` is listed in `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.json` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Stationary-Adjoint-Density-Existence`.
