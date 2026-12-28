# Fidelity audit: `Stationary-Adjoint-Density`

Verdict: PASS

- **Note:** `vault/PDEBase/HamiltonJacobi/Stationary-Adjoint-Density.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsStationaryAdjointDensity` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:67-76`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter-weakkam.tex`, equation `eq: adjoint 0 ep` and normalization (lines 1038–1049) and its weak form in Theorem 7.23 (lines 1080–1084), with owner decision 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, lines 295–305, 890)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `6c1a1a28eed021c98e536762c1c902f06d23ea4ab2b25b191a5a582a002a8dd6`
- **Date:** 2026-12-13

## Premises from the source (before reading Lean)

In `literature/books/Tran2021/chapter-weakkam.tex`, Section 7.2.1 (lines 1038–1049, 1080–1084):
- For $\varepsilon > 0$ and a solution $u^\varepsilon$ of the viscous cell problem `eq: cell 0 ep` on $\mathbb{T}^n$, the adjoint equation `eq: adjoint 0 ep` to the linearized operator $\mathcal{L}^\varepsilon[\phi] = D_p H(x, Du^\varepsilon) \cdot D\phi - \varepsilon \Delta \phi$ is
  $$(\mathcal{L}^\varepsilon)^*[\sigma^\varepsilon] = -\operatorname{div}\bigl(D_p H(x, Du^\varepsilon)\sigma^\varepsilon\bigr) - \varepsilon \Delta \sigma^\varepsilon = 0 \qquad \text{in } \mathbb{T}^n,$$
  with $\sigma^\varepsilon \ge 0$ and normalization $\int_{\mathbb{T}^n} \sigma^\varepsilon(x)\,dx = 1$.
- Multiplying `eq: adjoint 0 ep` by a periodic test function $\varphi \in C^2(\mathbb{T}^n)$ and integrating by parts over $\mathbb{T}^n$ gives the weak identity used in Theorem 7.23 (lines 1080–1084):
  $$\int_{\mathbb{T}^n} \bigl(D_p H(x, Du^\varepsilon) \cdot D\varphi - \varepsilon \Delta \varphi\bigr)\,\sigma^\varepsilon\,dx = 0.$$

## Binder and parameter table

Every binder of `PDEBase.HamiltonJacobi.IsStationaryAdjointDensity` (`lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:67-76`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n \ge 0$ of $\mathbb{T}^n$ (modeled on $\mathbb{R}^n$ via `euclideanCell n = (0, 1]ⁿ`). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Static Hamiltonian $H(x, p)$ (`chapter-weakkam.tex`, line 1044; totalized outside `hamOfTonelli L`, disclosed in `## Statement`). |
| `(ε : ℝ)` | `source` | Viscosity parameter $\varepsilon$ (`eq: adjoint 0 ep`, line 1044). |
| `(u : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Solution $u^\varepsilon$ around which the operator is linearized (totalized outside $C^2$, disclosed in `## Statement`). |
| `(σ : EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Candidate stationary adjoint density $\sigma^\varepsilon$ (`chapter-weakkam.tex`, lines 1044–1048). |

## Separate definition verdicts

1. **Body — PASS:**
   `Continuous σ ∧ IsPeriodic σ ∧ (∀ x, 0 ≤ σ x) ∧ ∫ x in euclideanCell n, σ x = 1 ∧ ∀ φ, ContDiff ℝ 2 φ → IsPeriodic φ → ∫ x in euclideanCell n, (inner ℝ (gradient (H x) (gradient u x)) (gradient φ x) - ε * ∑ i : Fin n, fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) * σ x = 0`.
   Matches `eq: adjoint 0 ep`, the unit-mass normalization, and the integrated weak identity of lines 1080–1084 verbatim, using `gradient (H x)` for $D_p H$ per owner decision 8 (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 890).
2. **Carrier / type — PASS:**
   `Prop` predicate on `(H, ε, u, σ)` modeling periodic functions on $\mathbb{T}^n$ as $\mathbb{Z}^n$-periodic functions on $\mathbb{R}^n$ integrated over `euclideanCell n = (0, 1]ⁿ`.
3. **Well-defined independently of representatives — PASS:**
   Direct Euclidean predicate with explicit $\mathbb{Z}^n$-periodicity on both `σ` and test functions `φ`; shifting the fundamental cell leaves integrals of $\mathbb{Z}^n$-periodic functions invariant.
4. **Characterizes what the source means — PASS:**
   In the intended target regime (`ε > 0`, `IsPeriodicTonelli`, `IsViscousCellSolution`), uniquely and faithfully characterizes Tran's stationary adjoint density $\sigma^\varepsilon$ of `eq: adjoint 0 ep` (with elliptic regularity making the weak solution smooth and uniquely normalized). Outside the smooth regime (non-differentiable `H` or `u`), `## Statement` line 25 explicitly discloses the `gradient = 0` degeneracy with a concrete counterexample ($H(x, p) = \lvert p \rvert$, $u = 0$, $\sigma = 1$).
5. **Dependence on arbitrary choice / junk values — PASS:**
   No `Classical.choose` is used. Continuity and periodicity of `σ` ensure `∫ σ = 1` is a genuine Bochner integral; for $C^2$ periodic `H`, `u`, `φ`, every integrand in the weak form is continuous and periodic hence integrable, and non-differentiable gradient fallbacks are explicitly disclosed in `## Statement`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Stationary-Adjoint-Density.md` matches the Lean definition accurately and discloses both the weak-form convention and the degenerate non-differentiable behavior.
- `python3 tools/mfg.py coherence` reports `coherence: 1531 notes, 0 problems` with zero mechanical warnings on `Stationary-Adjoint-Density`.
