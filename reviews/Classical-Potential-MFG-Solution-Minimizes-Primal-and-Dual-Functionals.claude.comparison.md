# Classical-Potential-MFG-Solution-Minimizes-Primal-and-Dual-Functionals: Claude fidelity audit

Verdict: PASS. `cylinder_classical_solution_minimizes_primal_and_dual` states, on the periodic cylinder (0, T) × 𝕋ᵈ, the converse verification result of Gomes–Ricciardi (Proposition 7.2 `reverse` in the copy held, together with Proposition 3.1's classical framework): a C¹ potential u and a density m ≥ 0 satisfying Hamilton–Jacobi vacuum complementarity, terminal complementarity and the weak continuity equation with w = −m D_pH(·, ∇u) give zero duality gap and minimize both the primal and the dual functional. I checked it is true under exactly the stated hypotheses (proof sketch below). The changes from the source (periodic setting, relaxed terminal condition, competitors constrained only against u, H only convex and differentiable) are disclosed and either generalize or are the project's periodic setting. Remarks, not affecting the verdict: the locators "§3.1, Propositions 3.1 and 3.2, pp. 9–10" and "§6, proof of Theorem 2.6, pp. 26–28" do not match the numbering of `literature/papers/GomesRicciardi2026/final_version.tex` (there: Proposition 3.1 `pro_1promfg`, Theorem 7.1 `teo:ex_mfg`, Proposition 7.2 `reverse`), and the GPV copy in `literature/` is a preprint without §1.2.4, so that citation could not be checked.

## Premises, from the source

Gomes and Ricciardi (`literature/papers/GomesRicciardi2026/final_version.tex`):

- Setting and functionals as in Problems 1–3 (see the weak-duality audit): bounded domain Ω with Neumann flux j, F, F*, H*, L, perspective convention.
- Assumption 1: f continuous, strictly increasing in m; H continuous, strictly convex and differentiable in p; growth bounds.
- Definition 2.x `defmfg` (weak solution): u is a subsolution −u_t + H(x, ∇u) ≤ f(m) with u(T) = u_T; equality −u_t^{ac} + H = f(m) a.e. on {m > 0}; m solves m_t − div(m H_p(x, ∇u)) = 0, m(0) = m₀, flux j, weakly with w = −m H_p; integrability; the energy equality (dual_eq). "Classical solutions of the MFG system clearly satisfy Definition."
- Proposition 7.2 `reverse`: if (u, m) solves the MFG in that sense, α = f(m), w = −m H_p(∇u), then (u, α) minimizes 𝒦 and (m, w) minimizes 𝓜. Its proof: F* convex with m ∈ ∂F*(α), the weak continuity equation tested with v ∈ C¹, Fenchel–Young for L, and (dual_eq).

## Comparison of source and note

The note's hypotheses 1–6 are: nonnegativity; terminal complementarity u(T) ≤ u_T with equality where m_T > 0 (GR: u(T) = u_T, so this generalizes); HJ vacuum complementarity (GR Definition items 1–2 in classical form); a.e. finiteness of the primal integrand (typing; in fact automatic); the weak continuity identity for every C¹ periodic test, with w = −m dH(∇u) (GR item 3 on the torus, with the terminal density m_T made explicit); integrability (typing). The conclusions: zero gap; primal optimality over C¹ periodic v with v(T) ≤ u_T (GR: over v ∈ 𝓘, v(T) = u_T, and over 𝒦); dual optimality over (m′, w′, m_T′) satisfying the continuity identity only against u (a larger class than GR's 𝓜, so a stronger conclusion). The setting is periodic instead of Neumann, disclosed. Nothing in the source's conclusion is lost.

## Comparison of note and Lean

Definitions as in the weak-duality audit (`conjugate`, `halfLineExtend`, `hamiltonianLagrangian`, `perspective`, `cylinderMeasure`, `torusMeasure`, `C1PeriodicTest`, `c1SpaceGrad`). Additional binders: `dH` with `hH_diff : HasFDerivAt (H z) (innerSL ℝ (dH z p)) p` for all p, so `dH z p` is the gradient of H(z, ·); `hH_conv : ConvexOn ℝ univ (H z)`. The flux is `-m z • dH z (c1SpaceGrad u z)`. All `.toReal` values are finite: for (u, m, w) the perspective is finite a.e. (shown in the proof) and the conjugate by `hconj_u_fin`; for competitors by the stated finiteness hypotheses. All integrals are of integrable functions, as in the weak-duality audit. The note's Statement matches the Lean clause by clause, including the exact competitor hypotheses in conclusions 2 and 3.

### Proof sketch (my own)

Pointwise a.e., with α = −u_t + H(∇u), p = ∇u, m ≥ 0:

- Coupling: F has derivative f on [0, ∞) (right derivative at 0), f strictly increasing, so F is convex on [0, ∞) with F(n) ≥ F(m) + f(m)(n − m). If m > 0, α = f(m) and sup_{n ≥ 0}(αn − F(n)) = αm − F(m). If m = 0, α ≤ f(0) and αn − F(n) ≤ f(0)n − F(n) ≤ −F(0). So F̃*(α) + F(m) = αm.
- Hamiltonian: if m > 0, Φ(m, w) = m L_H(dH(p)) = m(⟨dH(p), p⟩ − H(p)) by convexity and differentiability (Fenchel equality at the gradient); if m = 0, w = 0 and Φ = 0. So Φ + ⟨w, p⟩ + mH(p) = 0, and Φ is finite.
- Sum: F̃*(α) + F(m) + Φ = −m u_t − ⟨w, ∇u⟩. Integrating and using `hcont` with v = u: ∫(F̃* + F + Φ) = −∫ m_T u(T) + ∫ m₀ u(0). Terminal complementarity and m_T ≥ 0 give m_T u(T) = m_T u_T a.e. Hence 𝓘(u) + 𝓜(m, w, m_T) = 0.
- Primal optimality: weak duality (the companion note) for v and (m, w, m_T) gives −𝓜(m, w, m_T) ≤ 𝓘(v), and −𝓜(m, w, m_T) = 𝓘(u).
- Dual optimality: weak duality for u and (m′, w′, m_T′), whose continuity identity is required only against u and whose terminal condition u(T) ≤ u_T holds, gives −𝓜(m′, w′, m_T′) ≤ 𝓘(u) = −𝓜(m, w, m_T).

Vacuity: the note's example (H = ‖p‖²/2, dH = p, f = s, F = s²/2, u = 1 − t, u_T ≡ 0, m ≡ m₀ ≡ m_T ≡ 1, so w = 0, −u_t + H = 1 = f(1)) satisfies every hypothesis, including `hcont`: ∫∫ v_t = ∫ v(T) − ∫ v(0).

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `d : ℕ` | ruled | periodic torus in place of GR's Neumann domain: plan.md section 14, owner's decision D1 (3 November 2026); proof sketch above |
| `T : ℝ` | source | horizon |
| `f F H` | source | coupling, primitive, Hamiltonian |
| `dH` | typing | names the gradient D_pH |
| `m0 mT uT m` | source | data, terminal density, density |
| `u : C1PeriodicTest d` | source | classical (C¹) potential |
| field `toFun` | source | u |
| field `contDiff` | source | u ∈ C¹ |
| field `periodic` | ruled | torus setting: plan.md section 14, decision D1 |
| `hf_mono` | source | Assumption 1, f strictly increasing |
| `hF_deriv` | source | (def:F) |
| `hH_conv` | source | Assumption 1 (GR: strictly convex; Lean weakens to convex, proof sketch above) |
| `hH_diff` | source | Assumption 1, H differentiable in p |
| `hm_nonneg`, `hmT_nonneg` | source | m ≥ 0 |
| `huT_comp` | source | GR's u(T) = u_T, weakened to u(T) ≤ u_T with equality on {m_T > 0}; implied by the source's condition |
| `hHJ_comp` | source | Definition items 1–2 |
| `hconj_u_fin` | typing | finiteness for `.toReal` (automatic under the other hypotheses) |
| `hcont` | source | Fokker–Planck equation in weak form with w = −m H_p, on the torus |
| `hm_int`, `hw_int` | source | m, w ∈ L¹ |
| `hF_int`, `hpersp_int`, `hconj_u_int` | typing | integrability of the functionals' integrands |
| `hm0_int`, `hmT_int`, `huTmT_int` | typing | integrability of time-boundary terms |
| competitor `v` with its three hypotheses | source | primal admissible class (Problem 3 constraint, finiteness and integrability as typing) |
| competitor `m' w' mT'` with their hypotheses | source | dual admissible class, continuity identity against u only (larger class, stronger conclusion); integrability and finiteness as typing |

## Constants and witnesses

None; the conclusions compare functional values, as in the source.

## Readability

Each hypothesis is a standard condition; the statement is long only because every finiteness and integrability condition is explicit. No `Prop` without arguments. No challenge exists (none expected).
