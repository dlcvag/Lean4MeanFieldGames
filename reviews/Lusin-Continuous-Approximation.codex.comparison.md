# Independent fidelity comparison: Lusin-Continuous-Approximation

## Source reconstruction recorded before project statement inspection

Audit system: codex. Source-only reconstruction, 23 November 2026. I read AGENTS.md and plan.md section 7 and section 14, then Evans–Gariepy (2015), Theorem 1.15, printed p. 22, with Theorems 1.13 and 1.14, printed pp. 19–22, and section 1.1's outer-measure conventions, through the supplied local PDF extraction. I have not read this note, its metadata, its Lean/challenge, or any earlier comparison in this audit.

The source's “measure” is an outer measure on all subsets, with Carathéodory measurable sets. Borel regular means every Borel set is measurable and every subset has a Borel superset of the same measure; neither finite total measure nor finite measure on compact sets is assumed. For arbitrary dimensions n,m, a Borel regular μ on Euclidean R^n, a μ-measurable pointwise f:R^n→R^m, a μ-measurable A⊆R^n with μ(A)<∞, and ε>0, Theorem 1.15 asserts the existence of a globally continuous F:R^n→R^m such that μ({x∈A:F(x)≠f(x)})<ε. F may depend on μ,A,f,ε. There is no boundedness or compact support conclusion. Theorem 1.14 first gives a compact K⊆A with μ(A\K)<ε on which the actual map f is continuous. Theorem 1.13 states that every continuous map K→R^m on a compact K⊆R^n extends continuously to all R^n, coordinate by coordinate. The exceptional set is measured in the outer measure sense, so null modifications of f do not impose Borel-measurability restrictions absent from the source.


## Inspected project material

After recording the independent source premises above, I read `vault/AnalysisBase/Lp/Lusin-Continuous-Approximation.md`, the actual named declaration in `lean/AnalysisBase/Lp/Lusin.lean`, and its target in `Challenges/AnalysisBase/Lp/Lusin.lean`. The note names Antigravity as its statement author. I also inspected the upstream measure/measurability definitions and `docs/SPEC_CHANGES.md`; there is no target-specific ruling in that log.

## Binder table

No project-defined bundle occurs. The table also expands the upstream local-finiteness field so its strength is visible.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, domain dimension | source |
| `m : ℕ`, target dimension | source |
| Canonical Euclidean metric/topology and Borel sigma-algebras on the two Euclidean spaces | typing |
| `μ : Measure (EuclideanSpace ℝ (Fin n))`, the Borel-measure presentation | standing |
| `[IsLocallyFiniteMeasure μ]`; decision of 22 November 2026, plan.md section 7 | ruled |
| Its upstream field `finiteAtNhds : ∀ x, μ.FiniteAtFilter (𝓝 x)`; same decision of 22 November 2026, plan.md section 7 | ruled |
| Point `x` in the local-finiteness field; decision of 22 November 2026, plan.md section 7 | ruled |
| Existential finite-measure neighborhood in `FiniteAtFilter`; decision of 22 November 2026, plan.md section 7 | ruled |
| `f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | source |
| `hf : Measurable f`, here Borel measurability; decision of 22 November 2026, plan.md section 7 | ruled |
| `A : Set (EuclideanSpace ℝ (Fin n))` | source |
| `hA : MeasurableSet A`, here Borel measurability; decision of 22 November 2026, plan.md section 7 | ruled |
| `hμA : μ A ≠ ∞` | source |
| `ε : ℝ≥0∞`, including infinity; plan.md section 14, extension proof below | ruled |
| `hε : 0 < ε` | source |
| Existential `g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` | source |
| `Continuous g` on the whole domain | source |
| `x` bound in the exceptional-set comprehension | typing |
| Membership condition `x ∈ A` in that comprehension | source |
| Disagreement condition `g x ≠ f x` in that comprehension | source |
| `μ {x ∈ A : g x ≠ f x} < ε` | source |

## Source, note, and target

The actual `lusin_continuous_approximation` and its independent challenge have the same parameters and conclusion. The Statement names a locally finite Borel measure; the Fidelity section expressly says it is a restricted case of Theorem 1.15, with the source's Borel regular outer measure and μ-measurable inputs replaced by local finiteness and Borel inputs. This meets all three conditions of the decision of 22 November 2026, plan.md section 7: the Statement states its restriction, the restricted assertion is true, and Fidelity states that the source proves more. It must not be counted as full coverage of the book theorem.

The distinction is real: counting outer measure on R is Borel regular and a singleton A has finite mass, although no neighborhood of a point has finite mass. The source theorem applies, while the local-finiteness binder excludes it. Completed-measurable, non-Borel null-set modifications give another difference in admissible input functions. These are acknowledged limits of this target, not evidence that its mathematical conclusion is false.

Independent proof sketch: use compact inner regularity on the finite-measure Borel pieces of a countable-basis Lusin construction to obtain K⊆A with μ(A\K)<ε and f|K continuous. K is compact and hence closed in Euclidean space. Tietze extension applied to its finitely many real coordinates extends f|K to a globally continuous g:R^n→R^m. Pointwise agreement on K gives {x∈A:g(x)≠f(x)}⊆A\K, and monotonicity of the associated outer measure gives the strict bound. This is exactly the combination of source Theorems 1.14 and 1.13 used in Theorem 1.15. The implementation constructs a continuous map on subtype K and transports the ordinary finite-product Tietze property to EuclideanSpace; that is a proof device rather than a new target assumption.

For the ENNReal tolerance extension under plan.md section 14, finite positive ε matches the source; at ε=∞ choose the constant zero g, since the exceptional set is contained in A and μ(A)<∞. This proves the added case independently. The existential g can depend on μ,A,f,ε and both dimensions. The target promises global continuity and agreement outside a small set in A, with no unjustified compact support, uniform bound, linear dependence on f, or common witness for all ε.

The conclusion is the substantive global continuous approximation result on its declared class. It does not replace that result by the weaker claim that a continuous function exists or that an already continuous f approximates itself.

## Definitions, non-vacuity, and known traps

The target uses no project-defined structure, bundle, or hypothesis wrapper. I inspected Mathlib's `IsLocallyFiniteMeasure` and `FiniteAtFilter`: they mean finite mass in some neighborhood of each point, not merely sigma-finiteness. `Measurable` and `MeasurableSet` use the canonical Borel sigma-algebra on `EuclideanSpace`, whose metric is the `PiLp 2` metric. Consequently Borel, rather than completed μ-measurable, inputs are required, as the note's Fidelity section says. On finite-dimensional Euclidean space, a locally finite Borel measure is Radon and has the compact-inner-approximation property needed in the proof; finite mass on compact sets follows by a finite neighborhood subcover. There is no project bundle hiding an assumption that already asserts Lusin's theorem.

The standard definitions' bodies and carriers have their intended meaning. Continuity refers to the given pointwise function, with no arbitrary representative silently substituted. The source's completed outer-measure input class is wider, but the documented Borel restriction is expressly allowed by the 22 November decision. A.e.-quotient invariance is not being claimed: this is a theorem about actual representatives. Existential choices of approximating compact sets or continuous extensions are legitimate witnesses, not definitions depending on an unspecified choice.

For satisfiability take ordinary Lebesgue measure, f=0, and A=[0,1] in dimension one. All ε>0 are allowed. A=∅, zero measure, n=0, and m=0 are harmless. The strict measure bound is preserved, and finiteness `μ A ≠ ∞` is exactly `μ A < ∞` in ENNReal. There is no exponent or finite-exponent endpoint exclusion. There are no integrals, derivatives, divisions, or summations in the target that could exploit junk values. Vector values are genuinely finite-dimensional Euclidean values. Restricted-measure compact support, scalar duality, and weak L¹ compactness are irrelevant here.

The parent coherence run reported no target-specific/nullary-Prop closure warning. Its unrelated stale-book failure and aggregate upstream-note warnings do not insert any premise into this target. No build or approval/audit-record mutation was performed. No previous comparison or seeded fixture was read.

The declared restricted theorem matches its Lean target, and its differences from the source are accurately disclosed under the recorded ruling.

Verdict: PASS
