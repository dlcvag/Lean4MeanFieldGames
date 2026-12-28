# Fidelity comparison: Sqrt-Sinh-Turnpike-Bound

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For positive real T,mu, an open real set I containing [0,T], a real C2 function u on I, and an arbitrary real function w, assume at every point of [0,T]: u>=0, w>=0, (u-prime)^2<=4uw, and u-double-prime>=2(w+mu squared times u). Then at every point of [0,T], sqrt(u) is bounded above by the sinh interpolation of the square roots of its endpoint values. No positivity away from zero or regularity of w is assumed.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `sqrt_sinh_turnpike_bound`: `T : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `μ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hT : 0 < T` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `I : Set ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hI : IsOpen I` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hIT : Icc 0 T ⊆ I` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `u : ℝ → ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `w : ℝ → ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hu_cd : ContDiffOn ℝ 2 u I` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hu_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ u t` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t : ℝ` inside `hu_nonneg` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t ∈ Icc 0 T` inside `hu_nonneg` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hw_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ w t` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t : ℝ` inside `hw_nonneg` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t ∈ Icc 0 T` inside `hw_nonneg` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hcs : ∀ t ∈ Icc 0 T, (deriv u t)² ≤ 4 * u t * w t` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t : ℝ` inside `hcs` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t ∈ Icc 0 T` inside `hcs` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `hode : ∀ t ∈ Icc 0 T, 2 * (w t + μ² * u t) ≤ deriv (deriv u) t` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t : ℝ` inside `hode` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t ∈ Icc 0 T` inside `hode` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `t ∈ Icc 0 T` in the conclusion | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `s : ℝ` universally quantified by the subset hypothesis `hIT` | ruled (plan.md section 7, project-lemma provision) |
| `sqrt_sinh_turnpike_bound`: `s ∈ Icc 0 T` in that subset hypothesis | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

Every hypothesis and the conclusion at `lean/AnalysisBase/TimeSpaces/SinhComparison.lean:219` match the note and `Challenges/AnalysisBase/TimeSpaces/SinhComparison.lean:53`. The function w has no continuity or differentiability assumption. All four inequalities are on the closed interval, as stated, and the C² assumption is on an open neighborhood, including the endpoints. There are no project-defined bundles or hidden fields.

Independent proof handling the zero set: for δ>0 set `f=sqrt(u+δ²)`. On a sufficiently small open neighborhood of [0,T], the argument of the square root is positive, so f is C² and

`f'' = u''/(2f) - (u')²/(4f³)`.

On [0,T], the two differential inequalities imply

`f'' ≥ (w+μ²u)/f - uw/f³ = μ²u/f + wδ²/f³ ≥ μ²u/f`.

The last inequality uses w≥0; no derivative of w is taken. Because f≥δ, one has `u/f=f-δ²/f≥f-δ`. Thus `g=f-δ` satisfies g''≥μ²g. Apply the sinh interpolation theorem to g, then let δ decrease to zero. Continuity of the real square root on nonnegative values makes all three terms converge to precisely the asserted quantities. This justifies the claim at zeros of u without ever differentiating sqrt(u) there. The implementation's regularizing neighborhood and estimate occur at `:232` onward and agree with this calculation.

Nonvacuity is not limited to u=0,w=0. On I=ℝ let `u(t)=sinh(μt)²` and `w(t)=μ² cosh(μt)²`. These are nonnegative, `(u')²=4uw`, and `u''=2(w+μ²u)` everywhere. On [0,T] their square root is sinh(μt), so the conclusion is equality, including a zero at the left endpoint. This tests the delicate zero case and all constants simultaneously.

Because I is open and contains the closed interval, `ContDiffOn ℝ 2 u I` implies genuine first and second derivatives at every point tested, including the endpoints. Neither derivative can be the zero fallback. `hu_nonneg` prevents Lean's zero value for square roots of negative numbers from concealing a claim about a nonexistent real square root. μT>0 gives sinh(μT)>0, so neither kernel uses division by zero. The regularization parameter is internal to the proof and disappears in the limit; no bound depends on it or on an arbitrary choice of neighborhood.

The only dependencies in the conclusion are μ,T,u(0),u(T),t. There is no extra constant depending on w, I, derivatives, or a positive lower bound for u. The statement explicitly retains the closed-interval hypotheses and open C² neighborhood; it claims no weaker endpoint formulation. It is a complete, readable project lemma with a proof independent of a printed source. No integral, quotient representative, compact-support/density claim, scalar-duality assertion, vector-target assumption, or weak-L¹ compactness argument is involved.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.
