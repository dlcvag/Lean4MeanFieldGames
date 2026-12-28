# Hopf-Lax-Semiconcavity-Uniformly-Convex: Claude fidelity audit

Verdict: PASS. The Lean is Evans §3.3.3 Lemma 4. If H is C² and uniformly convex with constant θ > 0, L = H*, and g is Lipschitz, then u(x + z, t) − 2u(x, t) + u(x − z, t) ≤ |z|²/(θt) for all x, z and t > 0. The constant 1/(θt) is Evans's. The hypotheses are Evans's definition (35), the standing L = H* and (20). The standing convexity and superlinearity of H are omitted because (35) implies them. Nothing is excess and no junk value enters.

Auditor: Claude (Anthropic seat). Declaration: `PDEBase.HamiltonJacobi.hopfLax_semiconcave_of_uniformConvex` (`lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean:325`). No challenge.

## Premises from the source

Source: Evans, *Partial Differential Equations*, 2nd ed., `literature/books/foundations/Evans2010.pdf`, §3.3.2–3.3.3, printed pp. 120–130 (text extraction).

- Standing from §3.3.2: H = L* and L = H* (13)–(15), (19) H smooth, convex and superlinear, (20) g Lipschitz, (21) the Hopf–Lax u. n ≥ 1.
- Definition (p. 130): a C² convex function H : ℝⁿ → ℝ is uniformly convex with constant θ > 0 if (35) Σ H_{p_i p_j}(p) ξ_i ξ_j ≥ θ|ξ|² for all p, ξ.
- Lemma 4 (p. 130): suppose H is uniformly convex with constant θ and u is given by (21). Then u(x + z, t) − 2u(x, t) + u(x − z, t) ≤ (1/(θt))|z|² for all x, z ∈ ℝⁿ and t > 0. The proof uses (37), ½L(v₁) + ½L(v₂) ≤ L((v₁ + v₂)/2) + (1/(8θ))|v₁ − v₂|². With v₁,₂ = (x ± z − y)/t this gives 2t · (1/(8θ)) · |2z/t|² = |z|²/(θt).
- Quantifiers: ∀ H, θ, g satisfying the hypotheses, ∀ x z, ∀ t > 0. The constant depends only on θ and t.

## Source against note

The note matches the lemma, with the constant made explicit. It omits smoothness of H beyond C², and omits convexity and superlinearity of H. These are not generalizations of the setting: (35) with H ∈ C² implies that H is convex (Hessian ≥ θ I > 0) and that H(p) ≥ H(0) + DH(0)·p + (θ/2)|p|², which gives superlinearity. So every H allowed by the Lean also satisfies Evans's standing hypotheses, apart from C^∞ smoothness. Evans's own definition of uniform convexity asks only for C², and Lemma 4's proof uses nothing more. The Lean proof confirms the result for C² H. Nothing is lost.

## Note against Lean

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | source | ℝⁿ. n = 0 gives 0 ≤ 0 |
| `H L g : EuclideanSpace ℝ (Fin n) → ℝ` | source | Hamiltonian, Lagrangian and initial datum |
| `K : NNReal` | typing | the Lipschitz constant in (20) |
| `θ : ℝ`, `hθ : 0 < θ` | source | "constant θ > 0" in (35) |
| `hH_smooth : ContDiff ℝ 2 H` | source | "A C² … function H" in the definition before (35) |
| `hH_uconv : ∀ p ξ, θ * ‖ξ‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ` | source | (35), stated without coordinates: D²H(p)(ξ, ξ) = Σ H_{p_i p_j} ξ_i ξ_j by bilinearity in the standard basis of `EuclideanSpace` |
| `hL : ∀ q, L q = ⨆ p, inner ℝ p q − H p` | standing | L = H* (Theorem 3 (ii), (15)), with real `iSup` |
| `hg : LipschitzWith K g` | standing | (20) |
| `t : ℝ`, `ht : 0 < t` | source | "t > 0" |
| `x z : EuclideanSpace ℝ (Fin n)` | source | "for all x, z" |

The conclusion is `hopfLax L g (x + z) t − 2 * hopfLax L g x t + hopfLax L g (x − z) t ≤ 1 / (θ * t) * ‖z‖ ^ 2`, which is Lemma 4 verbatim.

## Constants and witnesses

The constant is 1/(θt). It depends only on θ and t, not on g, K or H otherwise, which matches the source.

## Vacuity and junk values

- `fderiv ℝ (fderiv ℝ H) p` is genuine, since H is C², so (35) is not vacuous through a zero default.
- The real `iSup` in hL would be 0 if unbounded, but H ≥ a quadratic with positive leading coefficient, so ⟨p, q⟩ − H(p) is bounded above and the supremum is the true H*(q). If the hypothesis forced a junk L, the theorem would still be about that L. Here hL pins L to the true conjugate.
- The `iInf` in `hopfLax` is bounded below (L has linear lower bounds of every slope and g is Lipschitz), so it is genuine.
- θt > 0, so neither division is by zero.
- The hypotheses are satisfiable (H = ½|p|², θ = 1, L = ½|q|², g = 0), and the conclusion is non-trivial (g = |x| gives a genuine bound at small t).
