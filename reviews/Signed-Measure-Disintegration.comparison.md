# Fidelity comparison: Signed-Measure-Disintegration

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

No printed source is declared (sources: []); the source-identification text explicitly calls this a project lemma under plan.md §7. Thus there is no source theorem whose premises can honestly be reconstructed. The independent mathematical specification to check is: for arbitrary measurable base X, standard Borel fibre T, finite signed μ on T×X and σ-finite positive reference η dominating the variation marginal, produce a measurable signed kernel ν_x with integrable variation, rectangle reconstruction and equality of integrated fibre variation with total variation of μ. Disintegration must not silently require a standard Borel base or lose the negative part. A proof sketch, rather than an invented source, is required below.

Verdict: PASS — The explicitly labeled project lemma reconstructs the signed measure and its variation without an unstated assumption on the base.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| T : Type* | typing | Fibre carrier |
| X : Type* | typing | Base carrier |
| [MeasurableSpace T] | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| [MeasurableSpace X] | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| [StandardBorelSpace T] | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| μ : SignedMeasure (T×X) | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| η : Measure X | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| [SigmaFinite η] | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| hμ : snd marginal of variation ≪ η | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| ν : X→SignedMeasure T | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| A in signed measurability | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| MeasurableSet A in signed measurability | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| A in variation measurability | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| MeasurableSet A in variation measurability | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| A in evaluation integrability | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| MeasurableSet A in evaluation integrability | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| A in rectangle identity | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| B in rectangle identity | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| MeasurableSet A in rectangle identity | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |
| MeasurableSet B in rectangle identity | ruled | plan.md §7, owner decision of 22 November 2026 on project lemmas; independent proof below |

## Note → Lean and independent proof

There is no invented claim of a verbatim source theorem: the note has `project-lemma` and says no source prints this result. AFP/Bogachev are contextual comparisons, not used here as verified sources. Read `lean/AnalysisBase/BoundedVariation/SignedDisintegration.lean:118` and its challenge; the signatures agree after whitespace normalization. All six conclusion clauses match the note, including ENNReal-valued variation measurability and real-valued finite variation mass.

Independent construction: if T is empty take ν=0. Otherwise write μ=s|μ| with a measurable Hahn sign s taking values ±1. Swap factors to obtain a finite positive measure ρ on X×T. A standard Borel fibre admits a probability conditional kernel κ_x over its first marginal even when the base is an arbitrary measurable space. Put r=dρ_X/dη, chosen finite and nonnegative everywhere by changing its null exceptional set, and ν_x(A)=r(x)∫_A s(t,x)dκ_x(t). Kernel integration ensures evaluation measurability. Since |s|=1, |ν_x|=r(x)κ_x and |ν_x|(T)=r(x). Integrating yields total mass |μ|(T×X). The conditional-kernel identity and Radon–Nikodym identity reconstruct every rectangle; |ν_x(A)|≤r(x) gives all requested evaluation integrability. This is a proof of the stated generality, not an appeal to a Euclidean-only disintegration theorem.

The source-code helper constructs precisely this kernel with `ρ.condKernel` and `rnDeriv.toReal`. The infinite-value-to-zero conversion is confined to an η-null set because the marginal is finite and η is σ-finite. `SignedMeasure` already has finite total variation; no finiteness is being inferred just from a signed mass value. The statement uses upstream measure structures, not a project bundle hiding a theorem.

The witness ν depends on μ,η and the measurable spaces, and may be chosen arbitrarily on null fibres; no canonical choice or uniqueness is promised. Integrability of ν_x(A) on all X explicitly precedes every restricted integral, and finite variation prevents junk `toReal` masses. For a concrete nonzero example take finite discrete spaces, η a point mass at x₀ and μ=δ_(t₁,x₀)−δ_(t₂,x₀); the fibre has variation mass 2, not zero despite zero signed mass. μ=0 covers empty spaces. This is the full announced reconstruction result, with no positivity/compactness of the base covertly added. No L¹ bounded-sequence compactness argument or RNP assumption on an arbitrary Banach target is used: the measure is scalar signed.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
