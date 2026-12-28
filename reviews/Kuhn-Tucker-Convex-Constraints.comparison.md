# Fidelity comparison: Kuhn-Tucker-Convex-Constraints

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the Lean

Source read: Ekeland and Témam, Chapter III, §5, Theorem III.5.1 with footnotes (printed p. 68, PDF p. 83), and the finite-dimensional discussion with (5.33)–(5.37) and Theorem III.5.2 (Kuhn–Tucker), printed p. 69 (PDF p. 84). Setting: V = R^n, Y = R^m with the cone of non-negative vectors, 𝒜 a closed convex subset of R^n, J a lower semicontinuous convex function of 𝒜 into R, B = (B_1,...,B_m) with each B_i lower semicontinuous and convex on 𝒜. Problem (5.33): minimize J(u) over u in 𝒜 with B_i u ≤ 0. Qualification (5.34): some u_0 in 𝒜 with B_i u_0 < 0 for all i. Theorem III.5.2: ū in 𝒜 is a solution iff there is p̄ in R^m, with the sign convention of footnote (1) on p. 68 (replace p* by −p*, so multipliers are non-negative), such that the saddle inequalities L(ū, p) ≤ L(ū, p̄) ≤ L(u, p̄) hold for all u in 𝒜 and all admissible p; "in this case" the complementarity (5.37) holds: for each i either B_i ū < 0 and p̄_i = 0 or B_i ū = 0. The printed "for all p ≥ 0" in (5.36) is inconsistent with the sign in footnote (1) (a typo, as the note says).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| V, `NormedAddCommGroup V`, `NormedSpace ℝ V` | ruled | Source V = R^n; the Lean is for any real normed space. Plan.md section 14 ("most general version", weakest hypotheses, functional analysis in normed spaces); the true generalization is proved below, no topology is used. |
| m : ℕ | source | Number of constraints; m = 0 is allowed and consistent (see below). |
| A : Set V, hA_conv : Convex ℝ A | source | 𝒜 convex. |
| (source's closedness of 𝒜) | ruled | Dropped in the Lean; not needed (sketch below). Section 14 weakest hypotheses. |
| J : V → ℝ, hJ_conv : ConvexOn ℝ A J | source | J real, convex on 𝒜. |
| (source's lower semicontinuity of J, B_i) | ruled | plan.md section 14 (The setting): dropped, since the proof does not use it (weakest hypotheses); sketch below. |
| B : Fin m → V → ℝ, hB_conv : ∀ i, ConvexOn ℝ A (B i) | source | B_i convex on 𝒜. |
| hslater : ∃ u₀ ∈ A, ∀ i, B i u₀ < 0 | source | Qualification (5.34). |
| u_bar, hu_bar : u_bar ∈ A | source | ū in 𝒜 (the theorem is about points of 𝒜). |
| LHS: (∀ i, B i u_bar ≤ 0) ∧ ∀ u ∈ A, (∀ i, B i u ≤ 0) → J u_bar ≤ J u | source | ū solves (5.33): feasible and optimal. |
| ∃ lam : Fin m → ℝ, ∀ i, 0 ≤ lam i | source | Multipliers of the footnote-(1) sign (p̄ with sign changed). |
| ∀ i, B i u_bar ≤ 0 | source | Equivalent to the left saddle inequality L(ū,p) ≤ L(ū,p̄) for all admissible p (take p to infinity along e_i); put in explicitly. |
| ∀ i, lam i * B i u_bar = 0 | source | Complementarity (5.37); in the book a consequence of the saddle point, in the Lean a conjunct, which is equivalent (see below). |
| ∀ u ∈ A, J ū + Σ lam_i B_i ū ≤ J u + Σ lam_i B_i u | source | Right saddle inequality L(ū,p̄) ≤ L(u,p̄). |

## Equivalence of the Lean's right side with the book's saddle point

With λ = −p̄ ≥ 0 and L(u,λ) = J(u) + Σ λ_i B_i(u): the saddle point says (a) λ·B(ū) ≥ μ·B(ū) for all μ ≥ 0 and (b) L(ū,λ) ≤ L(u,λ) for u in 𝒜. (a) holds iff B_i(ū) ≤ 0 for all i and λ·B(ū) ≥ 0, i.e. = 0 (terms nonpositive), i.e. each λ_i B_i(ū) = 0. So the Lean's four conjuncts are exactly the saddle point, and the source's own statement that complementarity "holds in this case" is consistent. Both directions of the book's iff are present.

## My proof sketch of the generalized statement (normed space, no closedness, no lsc)

(⇐) For feasible u: Σ λ_i B_i(u) ≤ 0 = Σ λ_i B_i(ū), so J(ū) = J(ū) + Σ λ B(ū) ≤ J(u) + ΣλB(u) ≤ J(u). (⇒) Let J* = J(ū). The set S = {(r,z) ∈ R × R^m : ∃ u ∈ A, J(u) ≤ r, B_i(u) ≤ z_i} is convex (J, B_i convex on convex A) and has non-empty interior (it contains the open orthant above (J(u_0), B(u_0))). (J*,0) is not interior to S: otherwise (J* − δ, 0) ∈ S gives a feasible u with J(u) ≤ J* − δ. Finite-dimensional separation yields (μ_0, μ) ≠ 0 with μ_0 r + μ·z ≥ μ_0 J* on S; since S is closed upward, μ_0 ≥ 0 and μ ≥ 0. If μ_0 = 0 then μ ≠ 0 and μ·B(u_0) ≥ 0, contradicting B(u_0) < 0 componentwise. So μ_0 > 0; set λ = μ/μ_0 ≥ 0: J(u) + λ·B(u) ≥ J* for all u in 𝒜. At u = ū this gives λ·B(ū) ≥ 0, while each term is ≤ 0, so λ_i B_i(ū) = 0, and J(ū) + λ·B(ū) = J* ≤ J(u) + λ·B(u). This uses no topology, no completeness, any m ≥ 0 (for m = 0 the claim reduces to J(ū) ≤ J(u) on 𝒜, and Slater only says 𝒜 is non-empty). So the generalization is true.

## Traps

- Junk values: none; no division, integrals, fderiv, sSup.
- Vacuity: hypotheses are satisfiable (J(x) = x², B(x) = x − 1 on R, A = R, Slater at u_0 = 0); both sides of the iff are non-trivial. Without the primal-feasibility conjunct on the right, an infeasible unconstrained minimizer with λ = 0 would satisfy the right side (the note observes this); the Lean includes it, which is the content of the saddle point's left inequality, not an extra hypothesis.
- Restriction of the source's class: none; the Lean is more general (normed space; no closedness, no lsc), and the proof above shows it is true. Both directions and both conclusions (saddle inequality and complementarity) of Theorem III.5.2 are present.
- The Statement stands alone; "Slater's condition" is spelled out; all mathematics in LaTeX.
- Mathlib restatement: no; proof goes through the project's cone duality results (Cone-Slater-Stability).
- Possible source erratum: the printed "for all p ≥ 0" in (5.36) conflicts with the sign convention of footnote (1) p. 68 (the note already says so).

Verdict: PASS

Reasons: the Lean contains every hypothesis of Theorem III.5.2 (except closedness and lower semicontinuity, dropped as unneeded) and both directions of the equivalence; the conclusion is an equivalent expansion of the book's saddle point plus complementarity. The generalization from R^n to normed spaces and the removal of closedness/lsc are covered by plan.md section 14's most-general-version rule, and the proof sketch above shows the generalized statement is true.
