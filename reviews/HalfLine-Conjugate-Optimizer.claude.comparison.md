# HalfLine-Conjugate-Optimizer: Claude comparison

Verdict: PASS. The Lean is true, as the proof sketch below shows, and it is a faithful, corrected statement of what Gomes-Ricciardi assert about the half-line conjugate F* in Remarks 2.1 and 2.3. The Lean's hypotheses are properties the paper itself states for its F (strict convexity, derivative f, lower growth), so the Lean generalizes the paper's setting without adding anything. The conjugate is shown finite inside the statement, so none of the `toReal` calls hit a junk value. Two remarks, neither of which fails the audit, are at the end: the Fidelity section points to internal planning labels ("G4", "owner points 2-3") that a reader cannot resolve, and the paper's false claim that F* is strictly convex everywhere is not in a misprint list.

## Premises (from the source)

Sources:

- D. Gomes and M. Ricciardi, *Time dependent first-order MFGs with Neumann boundary conditions*, `literature/papers/GomesRicciardi2026/final_version.tex`: (def:F) at lines 444-453, Assumption 2.1 at lines 602-620, Remarks 2.1 and 2.3 at lines 626-659.
- Ekeland-Témam, *Convex Analysis and Variational Problems*, Proposition I.5.1 (Fenchel equality F(u) + F*(u*) = <u*, u> iff u* is in ∂F(u)), `literature/books/foundations/EkelandTemam1999.pdf`.

What the paper assumes, pointwise in (t, x), which is dropped here:

- q > 1 and C > 0.
- f is continuous and strictly increasing in m > 0, with C⁻¹ m^{q-1} - C <= f <= C(m^{q-1} + 1). f(t, x, 0) is used, so f extends to m = 0.
- F(m) = ∫_0^m f for m >= 0 and F = +∞ for m < 0. So F(0) = 0, F is C^1 on [0, ∞) with F' = f (one-sided at 0), and F is strictly convex there.
- F*(s) = sup_{m >= 0} (s m - F(m)).

What the paper claims:

- Remark 2.1: F is strictly convex, "hence F* is strictly convex in s", and C⁻¹ m^q - C <= F(m) <= C(m^q + 1).
- Remark 2.3: the supremum is attained at some m >= 0, F* is nondecreasing, and F* = 0 for s <= f(0).

The paper's global strict convexity claim is false. For f(m) = m, which satisfies the assumption with q = 2, F*(s) = max(s, 0)²/2, which is constant on s <= 0. The note records this.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/ConjugateOptimizer.lean`, line 494) and challenge (`Challenges/AnalysisBase/Convex/ConjugateOptimizer.lean`, line 51) are the same statement.

- The extended function `fun m => if 0 ≤ m then (F m : EReal) else ⊤` is (def:F)'s +∞ extension. `conjugate · (s • id)` is sup_m (s m - F̃(m)) in EReal. Points with m < 0 contribute s m - ⊤ = ⊥, so this is the paper's sup over m >= 0.
- Conclusion 1 is strict convexity of F* on (f(0), ∞), the corrected form of Remark 2.1. Conclusion 2 says that for every s there is a unique m >= 0 with: F*(s) = s m - F(m) (attainment, so F* is finite: Remark 2.3, and Fenchel's equality); (F*)'(s) = m; m = 0 iff s <= f(0); and m > 0 implies f(m) = s. With m = 0 for s <= f(0), F*(s) = -F(0), which is the paper's "F* = 0 for s <= f(0)" when F(0) = 0. So the paper's claim follows, and nothing is lost.
- Junk values: each `toReal` is applied to a conjugate that conclusion 2 shows is a real number for every s, so `toReal` is exact. `HasDerivAt` and `HasDerivWithinAt` are relations, not totalized derivatives. `m ^ q` is `Real.rpow` with m >= 0. `C⁻¹` has C > 0.
- `hderiv` at m = 0 is the right derivative, F'(0+) = f(0), as the note says. f's values for m < 0 never enter.
- Note against Lean: the Statement matches the Lean clause by clause, and says F(0) is arbitrary and the equality is in EReal.
- Vacuity: F(m) = m², f(m) = 2m, q = 2, C = 1 satisfy every hypothesis (m² >= m² - 1).

Proof sketch (the hypotheses are a generalization of the paper's setting, so I check that the statement is true):

1. Attainment. g_s(m) = s m - F(m) on [0, ∞). Since F(m) >= C⁻¹ m^q - C with q > 1, g_s(m) -> -∞, and F is continuous on [0, ∞) because it is differentiable within it. So a maximum is attained, and it is unique because F is strictly convex. Call the maximizer M(s). Then F*(s) = s M(s) - F(M(s)), which is finite.
2. Threshold. F is convex with right derivative f(0) at 0, so g_s is concave with right derivative s - f(0) at 0. If s <= f(0), g_s is nonincreasing, and strict convexity makes 0 the unique maximizer. If s > f(0), g_s increases near 0, so M(s) > 0.
3. Interior condition. If M(s) > 0, it is an interior maximum, so g_s'(M(s)) = 0, that is f(M(s)) = s.
4. Derivative. M is nondecreasing (cyclic monotonicity of maximizers), and continuous (the maximizer of a strictly concave coercive family is unique, and the family is continuous in s). From s' M(s) - F(M(s)) <= F*(s') <= s' M(s') - F(M(s')), we get M(s)(s' - s) <= F*(s') - F*(s) <= M(s')(s' - s), so (F*)'(s) = M(s).
5. Strict convexity on (f(0), ∞). There M > 0 and f(M(s)) = s, so M is injective. Being nondecreasing, it is strictly increasing. A function whose derivative is strictly increasing is strictly convex.
6. Uniqueness in ∃!. Any m satisfying the equality is a maximizer, hence m = M(s).

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `F : ℝ → ℝ` | source | the primitive F(t, x, ·) of (def:F) on m >= 0, at fixed (t, x) |
| `f : ℝ → ℝ` | source | f(t, x, ·) |
| `q : ℝ`, `hq : 1 < q` | source | Assumption 2.1, q > 1 |
| `C : ℝ`, `hC : 0 < C` | source | Assumption 2.1, C > 0 |
| `hstrict : StrictConvexOn ℝ (Ici 0) F` | source | Remark 2.1: F strictly convex in m |
| `hderiv : ∀ m ≥ 0, HasDerivWithinAt F (f m) (Ici 0) m` | source | (def:F): F is the primitive of f, so F' = f on [0, ∞) |
| `hlower : ∀ m ≥ 0, C⁻¹ * m ^ q - C ≤ F m` | source | Remark 2.1, (hp:FFstar), lower bound |

The +∞ extension and the conjugate are definitions from (def:F) and (legtransF), not hypotheses. The paper's upper growth bounds and F(0) = 0 are not assumed, which is a generalization. Following plan.md section 14, it is justified by the proof sketch above.

## Constants and witnesses

The optimizer m depends on s (and on F and f), as in the paper. It is unique, so no arbitrary choice enters. No constant in the conclusion depends on q or C. Those enter only through attainment.

## Remarks (not grounds for failure)

- The Fidelity section opens with "This follows the exact G4 statement and the plan's owner points 2-3". These refer to internal planning documents (`docs/CONVEX_DUALITY_PLAN.md`, `docs/GR_VARIATIONAL_PLAN.md`) and mean nothing to a reader of the note. It should say directly that the statement corrects Remarks 2.1 and 2.3 of Gomes-Ricciardi.
- Remark 2.1's claim that F* is strictly convex in s, everywhere, is false, as the note's own counterexample shows. There is no `paper_registry/misprints/GomesRicciardi2026.md` to record it, although `AGENTS.md` asks for every misprint found to be recorded. It may also deserve a `finding`.

## Mechanical warnings

No `Prop`-valued definition with no arguments appears. `conjugate` takes arguments.
