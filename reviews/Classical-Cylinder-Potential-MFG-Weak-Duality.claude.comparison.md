# Classical-Cylinder-Potential-MFG-Weak-Duality: Claude fidelity audit

Verdict: PASS. `cylinder_primal_dual_weak_duality_c1` is the weak-duality inequality −𝓜(m, w, m_T) ≤ 𝓘(v) between the primal functional of C¹ test functions with v(T, ·) ≤ u_T and the dual (Benamou–Brenier) functional of density–flux–terminal triples, on the periodic cylinder (0, T) × 𝕋ᵈ. It is true under exactly the stated hypotheses (proof sketch below), every integral in it is genuine, and the note says plainly that the setting is the periodic cylinder rather than Gomes–Ricciardi's bounded domain with Neumann conditions. Two remarks that do not change the verdict: (1) the locators "§3.1, Proposition 3.2, pp. 9–10" and "§6, proof of Theorem 2.6" do not match the numbering of the copy in `literature/papers/GomesRicciardi2026/final_version.tex`, where the corresponding content is Theorem 4.1 and Proposition 4.2 (duality), Corollary 5.x `cor:dual` (inequality (dual_leq)) and Proposition 7.2 `reverse`; they should be updated to the version held. (2) The GPV copy in `literature/books/GomesPimentelVoskanyan2016.pdf` is a preprint without a §1.2.4, so that citation could not be checked.

## Premises, from the source

Gomes and Ricciardi, *Time dependent first-order MFGs with Neumann boundary conditions* (`literature/papers/GomesRicciardi2026/final_version.tex`):

- Setting: Ω ⊂ ℝᴺ open bounded (later convex C²), Q_T = [0, T] × Ω, boundary inflow j ≥ 0.
- (def:F): F(t, x, m) = ∫₀ᵐ f(t, x, s) ds for m ≥ 0, +∞ for m < 0; (legtransF): F*(s) = sup_{m ≥ 0} (sm − F(m)).
- (legtransH): H*(x, p*) = sup_p (p·p* − H(x, p)); L(x, p*) = H*(x, −p*); convention m L(w/m) = +∞ if m = 0, w ≠ 0, and 0 if m = 0, w = 0.
- Assumption 1: f continuous, strictly increasing in m, growth bounds; H continuous, strictly convex and differentiable in p, growth bounds; m₀ ≥ 0.
- Problem 1: 𝓘(v) = ∫∫ F*(−v_t + H(x, ∇v)) − ∫ v(0) m₀ − ∫∫_{∂Ω} j v over v ∈ C¹(Q_T), v(T) = u_T. Problem 3 relaxes to v(T) ≤ u_T.
- Problem 2 and Remark 3.5 (eq:seconda): 𝓜(m, w) = ∫∫ [m L(x, w/m) + F(m)] + ∫ u_T m(T) over m ≥ 0 solving m_t + div w = 0 weakly with m(0) = m₀ and flux j.
- Corollary `cor:dual`, (dual_leq): ∫ v(0) m₀ + ∫∫ j v ≤ ∫ m(T) u_T + ∫∫ [m L(w/m) + m α] for (m, w) ∈ 𝓜, (v, α) ∈ 𝒦; combined with F*(α) + F(m) ≥ αm this is weak duality 𝓘 + 𝓜 ≥ 0, which Theorem 4.1 sharpens to equality of inf and −min.

## Comparison of source and note

The note states the same inequality for C¹ periodic tests on (0, T) × 𝕋ᵈ: no boundary flux term (no boundary), a terminal density m_T given explicitly and tied to (m, w) only through the weak continuity identity tested against v, relaxed terminal constraint v(T, ·) ≤ u_T (as in Problem 3), and all finiteness and integrability conditions made explicit. Generalizations: no convexity, growth or smoothness on H, no growth on f, any T ∈ ℝ. Change of setting: periodic instead of Neumann. The Fidelity section discloses each of these. The sign convention of the perspective Φ(m, w) = m L_H(−w/m) with L_H = H* agrees with GR's m L(x, w/m) where L(p*) = H*(−p*).

## Comparison of note and Lean

Definitions (`lean/MFG/Spec/Potential/Basic.lean`, `lean/AnalysisBase/Spec/Convex/Basic.lean`, `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`, `lean/AnalysisBase/Spec/Domains/Torus.lean`):

- `conjugate f p = ⨆ x, (p x : EReal) - f x`. With `halfLineExtend F` (F on [0, ∞), ⊤ on (−∞, 0)) and p = α • id, this is sup_{s ≥ 0} (αs − F(s)) (terms with s < 0 are ⊥). It is never ⊥ (the s = 0 term is −F(0)).
- `hamiltonianLagrangian H v = conjugate (H ·) (innerSL v) = sup_q (⟨v, q⟩ − H(q))`, never ⊥.
- `perspective L m w = m · L(−m⁻¹ • w)` if m > 0, 0 if m = 0 ∧ w = 0, ⊤ otherwise. Never ⊥ here, since L is never ⊥.
- `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`, torus measure normalized Haar.
- `C1PeriodicTest d`: `toFun` C¹ on ℝ × ℝᵈ, integer-periodic in x. `timeDeriv`, `spaceDeriv i` are `fderiv` in the directions (1, 0) and (0, eᵢ), genuine because the function is C¹ everywhere. `c1SpaceGrad` collects the spatial partials. `toCylinder` evaluates through the measurable cell section.

Junk values: `.toReal` is applied only where `hconj_fin` and `hpersp_fin` make the value finite a.e. (and it is never ⊥ as above); every Bochner integral in `hcont` and in the conclusion is of an integrable function (m, w integrable times bounded continuous derivatives of v on the compact [0, T] × 𝕋ᵈ; m₀, m_T integrable times bounded v(0, ·), v(T, ·); the rest by `hF_int`, `hpersp_int`, `hconj_int`, `huTmT_int`). No division by zero (m⁻¹ only under 0 < m).

The note's Statement matches the Lean hypothesis by hypothesis and the conclusion term by term.

### Proof sketch (my own, for the generalized setting)

Fix z with m(z) ≥ 0 and both extended values finite; write α = −v_t + H(∇v), p = ∇v. Fenchel–Young for the half-line conjugate: F̃*(α) ≥ α m − F(m) since m ≥ 0. For the perspective: if m > 0, Φ = m L_H(−w/m) ≥ m(⟨−w/m, p⟩ − H(p)) = −⟨w, p⟩ − m H(p); if m = 0 then finiteness forces w = 0 and Φ = 0 = −⟨w, p⟩ − mH(p). Adding: F̃*(α) + F(m) + Φ ≥ αm − mH(p) − ⟨w, p⟩ = −m v_t − ⟨w, ∇v⟩. Integrate over the cylinder and use `hcont`: ∫(F̃* + F + Φ) ≥ −∫ m_T v(T) + ∫ m₀ v(0) ≥ −∫ u_T m_T + ∫ m₀ v(0), the last step by m_T ≥ 0 and v(T) ≤ u_T a.e. This is the conclusion. It uses no convexity of H, no growth, and no property of f or F beyond finiteness (so `hf_mono`, `hF_deriv` are unused but are source hypotheses). If T ≤ 0 the cylinder measure is 0 and the statement reduces, via `hcont`, to ∫ m₀ v(0) = ∫ m_T v(T) ≤ ∫ u_T m_T, still true.

Vacuity: the note's example (d = 1, T = 1, f(s) = s, F = s²/2, H = ‖p‖²/2, v ≡ 0, u_T ≡ 0, m ≡ m₀ ≡ m_T ≡ 1, w ≡ 0) satisfies everything: F̃*(0) = 0, Φ(1, 0) = L_H(0) = 0, and `hcont` reads 0 = 0.

## Binders

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `d : ℕ` | ruled | periodic torus 𝕋ᵈ in place of GR's bounded Neumann domain: plan.md section 14 (periodic cell and cylinder settings for MFG; torus model adopted by the owner's decision D1, 3 November 2026); proof sketch above |
| `T : ℝ` | source | time horizon; T ≤ 0 also covered, harmless |
| `f F` | source | coupling and primitive, (def:F) |
| `H` | source | Hamiltonian |
| `m0 mT uT` | source | initial density, terminal density m(T), terminal cost |
| `m`, `w` | source | density and flux of Problem 2 |
| `v : C1PeriodicTest d` | source | test function v ∈ C¹ of Problems 1 and 3 |
| field `toFun` | source | the function v |
| field `contDiff` | source | v ∈ C¹ |
| field `periodic` | ruled | periodicity of the torus setting: plan.md section 14, owner's decision D1 |
| `hf_mono` | source | Assumption 1 item 3, f strictly increasing |
| `hF_deriv` | source | (def:F), F' = f |
| `hm_nonneg` | source | m ≥ 0 in 𝓜 |
| `hmT_nonneg` | source | m(T) ≥ 0, a consequence of m ≥ 0 |
| `hvT` | source | v(T) ≤ u_T, Problem 3 |
| `hconj_fin` | typing | makes `.toReal` the true value; the source's inequality is trivial when the primal is +∞ |
| `hpersp_fin` | typing | as above, for the dual |
| `hcont` | source | weak continuity equation (either) tested with v, on the torus |
| `hm_int`, `hw_int` | source | m, w ∈ L¹ in 𝓜 |
| `hF_int`, `hpersp_int`, `hconj_int` | typing | integrability so the real integrals are the functionals |
| `hm0_int`, `hmT_int`, `huTmT_int` | typing | integrability of the boundary-in-time terms |

## Constants and witnesses

None; the inequality relates the two functionals at the given arguments, as in the source.

## Readability

Long, but each hypothesis is standard (nonnegativity, a.e. finiteness, integrability, weak continuity equation). No `Prop` without arguments. No challenge exists (none expected).
