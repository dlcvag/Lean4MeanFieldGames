# Independent fidelity comparison: Lusin-Theorem

## Source reconstruction recorded before project statement inspection

Audit system: codex. Source-only reconstruction, 23 November 2026. I read AGENTS.md and plan.md section 7 and section 14, then Evans–Gariepy (2015), Theorem 1.14, printed pp. 21–22, together with section 1.1 (Definitions 1.1, 1.3, 1.9 and 1.10), through the supplied local PDF extraction. I have not read this note, its metadata, its Lean/challenge, or any earlier comparison in this audit.

The source calls an outer measure on every subset a “measure”: μ(∅)=0 and countable covering subadditivity. Its μ-measurable sets are Carathéodory measurable and therefore include all μ-null subsets. A Borel regular measure on R^n has all Borel sets measurable and, for every subset S, a Borel superset B with μ(S)=μ(B). This does not require global finiteness or local finiteness. A map is μ-measurable when inverse images of open sets are μ-measurable. Theorem 1.14 quantifies over Euclidean dimensions n,m, a Borel regular outer measure μ on R^n, a μ-measurable pointwise map f:R^n→R^m, a μ-measurable subset A⊆R^n of finite μ-measure, and an arbitrary real ε>0. It concludes that there exists a compact K⊆A such that μ(A\K)<ε and f restricted to K is continuous. K may depend on μ,A,f,ε. A need not itself be Borel or bounded; μ need not be finite on all R^n. The proof applies compact inner approximation to μ restricted to A, uses finite disjoint Borel partitions of the finite-dimensional target, and obtains uniform convergence on K. Continuity is of the given pointwise representative restricted to K, not merely an a.e.-equivalent representative without agreement information.


## Inspected project material

After recording the independent source premises above, I read `vault/AnalysisBase/Lp/Lusin-Theorem.md`, the actual named declaration in `lean/AnalysisBase/Lp/Lusin.lean`, and its target in `Challenges/AnalysisBase/Lp/Lusin.lean`. The note names Antigravity as its statement author. I also inspected the upstream measure/measurability definitions and `docs/SPEC_CHANGES.md`; there is no target-specific ruling in that log.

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
| Existential `K : Set (EuclideanSpace ℝ (Fin n))` | source |
| `K ⊆ A` | source |
| `IsCompact K` | source |
| `μ (A \ K) < ε` | source |
| `ContinuousOn f K` | source |

## Source, note, and target

The implemented `lusin_theorem` and independent challenge agree exactly. The Statement expressly requires a *locally finite Borel measure*; its Fidelity paragraph explicitly identifies both the extra local-finiteness assumption and Borel measurability of f and A as restrictions of the source's Borel-regular outer-measure/μ-measurable setting. This satisfies the decision of 22 November 2026, plan.md section 7: the Statement names the restricted measure class, is mathematically true, and Fidelity says that the source is broader and this note proves less. The generic title is not a claim that the restriction is absent, because the rule permits the restriction to appear in the Statement.

The restriction is substantive: counting outer measure on R is Borel regular (finite sets are Borel; infinite sets have the same infinite measure as a Borel superset), and A={0} has finite measure, but this measure is not locally finite. The source covers that case and this note does not. That is a separation example, not a counterexample to the restricted theorem. The Borel restriction also excludes some source-measurable null-set modifications. These losses are disclosed rather than being mistaken for mere Lean typing.

Independent proof sketch: for a countable basis (U_j) of the target, approximate the two Borel finite-measure pieces A∩f⁻¹(U_j) and A\f⁻¹(U_j) from inside by compact sets K_j⁺ and K_j⁻ with summable errors totaling less than ε. Let K be the intersection of the finite unions K_j⁺∪K_j⁻. This is closed inside the first compact union, hence compact and contained in A. Its complement in A has measure less than ε. On K the preimage of U_j equals K minus the closed set K_j⁻, so f|K is continuous. This reconstructs the real theorem from regularity and countable bases rather than assuming its conclusion in a premise.

For the ENNReal tolerance extension under plan.md section 14, finite positive ε is the ordinary source tolerance; if ε=∞ take K=∅, since μ(A)<∞ and continuity on the empty set is automatic. Thus no conclusion is lost by that representation. The compact witness can depend on n,m,μ,A,f,ε exactly as in the source, and actual pointwise continuity of f on K is asserted. The map need not be globally continuous or bounded. Zero-dimensional cases are trivial Euclidean instances.

This is a full Lusin conclusion on its declared restricted input class, not just a pre-existing compact case or a conditional extension lemma. The restriction does not count as full coverage of Theorem 1.14 under the same ruling.

## Definitions, non-vacuity, and known traps

The target uses no project-defined structure, bundle, or hypothesis wrapper. I inspected Mathlib's `IsLocallyFiniteMeasure` and `FiniteAtFilter`: they mean finite mass in some neighborhood of each point, not merely sigma-finiteness. `Measurable` and `MeasurableSet` use the canonical Borel sigma-algebra on `EuclideanSpace`, whose metric is the `PiLp 2` metric. Consequently Borel, rather than completed μ-measurable, inputs are required, as the note's Fidelity section says. On finite-dimensional Euclidean space, a locally finite Borel measure is Radon and has the compact-inner-approximation property needed in the proof; finite mass on compact sets follows by a finite neighborhood subcover. There is no project bundle hiding an assumption that already asserts Lusin's theorem.

The standard definitions' bodies and carriers have their intended meaning. Continuity refers to the given pointwise function, with no arbitrary representative silently substituted. The source's completed outer-measure input class is wider, but the documented Borel restriction is expressly allowed by the 22 November decision. A.e.-quotient invariance is not being claimed: this is a theorem about actual representatives. Existential choices of approximating compact sets or continuous extensions are legitimate witnesses, not definitions depending on an unspecified choice.

For satisfiability take ordinary Lebesgue measure, f=0, and A=[0,1] in dimension one. All ε>0 are allowed. A=∅, zero measure, n=0, and m=0 are harmless. The strict measure bound is preserved, and finiteness `μ A ≠ ∞` is exactly `μ A < ∞` in ENNReal. There is no exponent or finite-exponent endpoint exclusion. There are no integrals, derivatives, divisions, or summations in the target that could exploit junk values. Vector values are genuinely finite-dimensional Euclidean values. Restricted-measure compact support, scalar duality, and weak L¹ compactness are irrelevant here.

The parent coherence run reported no target-specific/nullary-Prop closure warning. Its unrelated stale-book failure and aggregate upstream-note warnings do not insert any premise into this target. No build or approval/audit-record mutation was performed. No previous comparison or seeded fixture was read.

The declared restricted theorem matches its Lean target, and its differences from the source are accurately disclosed under the recorded ruling.

Verdict: PASS
