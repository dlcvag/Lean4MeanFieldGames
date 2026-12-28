# Fidelity comparison: Schaefer-Fixed-Point-Convex

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Evans2010.pdf, §9.2.2, p. 540, convex-set variant.

X is a real Banach space. K is convex and contains zero. A:K→K is continuous and compact, with bounded {u∈K: u=λA(u), λ∈[0,1]}. The claimed conclusion is a fixed point in K. Closedness is not printed; under ambient precompactness this omission is substantive: K=[0,1), A(u)=(u+1)/2 has no fixed point.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| X : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup X] | standing | Normed additive vector-space structure. |
| [NormedSpace ℝ X] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| [CompleteSpace X] | standing | Completeness in the source’s Banach/Hilbert convention. |
| K : Set X | source | Explicit source data or assumption. |
| hK_closed : IsClosed K | ruled | plan.md section 7, “Restricted statements and project lemmas”, decision of 22 November: the title/Statement explicitly say closed; Fidelity explicitly explains Evans’s omitted condition and the counterexample. |
| hK_convex : Convex ℝ K | source | Explicit source data or assumption. |
| hK_zero : 0∈K | source | Explicit source data or assumption. |
| A : X → X | typing | An arbitrary total extension encodes a map on K; values outside K are unused. |
| hA_cont : ContinuousOn A K | source | Explicit source data or assumption. |
| hA_maps : MapsTo A K K | source | Explicit source data or assumption. |
| hA_compact : ∀ s⊆K, IsBounded s → IsCompact (closure (A image s)) | source | Explicit source data or assumption. |
| s : Set X in hA_compact | source | Explicit source data or assumption. |
| s⊆K inside hA_compact | source | Explicit source data or assumption. |
| IsBounded s inside hA_compact | source | Explicit source data or assumption. |
| h_bdd : bounded homotopy set in K | source | Explicit source data or assumption. |
| u : X with u∈K in that set | source | Explicit source data or assumption. |
| t : ℝ, existential per u; t∈[0,1]; u=t•A u | source | Explicit source data or assumption. |
| u : X with u∈K, existential conclusion | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: the note states a corrected restricted version, not Evans’s literally unqualified convex-set claim. Closedness is visible in its title and Statement; the Fidelity section explicitly identifies the discrepancy and its reason, satisfying the §7 restricted-statement ruling. It must not be counted as proving the source’s literally broader claim. No separate closedness ruling was found in docs/SPEC_CHANGES.md; the cited §7 ruling is the basis used here.

Counterexample to the printed omission: X=ℝ, K=[0,1), A(u)=(u+1)/2. K is convex and contains zero; A is continuous, maps K into K, and every bounded image has compact closure in ℝ. All homotopy solutions lie in bounded K (u=t/(2−t), 0≤t<1), yet a fixed point would be u=1∉K. This is not a counterexample to the audited closed-set statement. No Evans misprint record was found under paper_registry/misprints; that source correction should be recorded separately by an authorized editing task.

Note → Lean: implementation line 93 and challenge line 18 coincide. The ambient function representation imposes no extension-continuity requirement outside K. Compactness is tested for every bounded subset of K, not only near zero. Zero membership supplies nonemptiness.

Proof sketch: choose M strictly above homotopy norms. Radial truncation of A maps K∩closedBall(0,M) into itself because K is convex and contains zero. The image is relatively compact; its closed convex hull is compact, remains in K by closedness, and is invariant under truncation. Schauder and the same homotopy contradiction as in the whole-space case yield the fixed point in K. The chosen M and u can depend on K and A; no uniformity or uniqueness is claimed. The implemented denominator max(M,||A(u)||) is positive.

Vacuity: K={0}, A=0 works. No junk integral, derivative, local bundle, or assumed conclusion appears. The target is the advertised restricted fixed-point theorem, not a weaker approximation statement. None of the four known functional-analysis traps applies.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

