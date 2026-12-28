# Fidelity comparison: Schauder-Fixed-Point

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Evans2010.pdf, §9.2.2, pp. 538–539, Theorem 3.

X is a real Banach space in the subsection. K⊆X is compact and convex and A:K→K continuous. There exists u∈K with A(u)=u. Nonemptiness is implicit in choosing finitely many covering centers in K; the literal empty-set version is false. Completeness outside K is unused in the finite-dimensional approximation argument.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| X : Type* | standing | Ambient space, universally quantified. |
| [NormedAddCommGroup X] | standing | Normed additive vector-space structure. |
| [NormedSpace ℝ X] | standing | Real/complex scalar structure and, where stated, Hilbert inner product. |
| Ambient X need not be complete | ruled | plan.md section 14 functional-analysis generalization; proof below uses completeness of compact K only. |
| K : Set X | source | Explicit source data or assumption. |
| hK_ne : K.Nonempty | standing | Implicit in Evans’s finite covering centers and convergent subsequence argument; excludes the empty-set counterexample. |
| hK_compact : IsCompact K | source | Explicit source data or assumption. |
| hK_convex : Convex ℝ K | source | Explicit source data or assumption. |
| A : X → X | typing | Total representation of the self-map on K. |
| hA_cont : ContinuousOn A K | source | Explicit source data or assumption. |
| hA_maps : MapsTo A K K | source | Explicit source data or assumption. |
| u : X, existentially quantified with u∈K | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: the three departures are accurately disclosed: nonemptiness made explicit, completeness of the ambient space removed, and a self-map represented by an ambient function with MapsTo. The implicit nonempty convention is necessary: K=∅ is compact and convex and admits an empty continuous self-map but no fixed point. Generality serves the source theorem and shared normed-space API.

Note → Lean: `FixedPoints/Schauder.lean:928` and challenge line 26 agree. There is no global continuity hypothesis on A and no finite-dimensional or bounded-operator premise. The conclusion is an actual fixed point in K.

Own proof of the §14 generalization: finite ε-nets in compact K and normalized continuous distance weights give Pε into the finite convex hull. Brouwer gives a fixed point of Pε∘A on that hull, with ||A(uε)−uε||<ε. Take ε→0, extract a convergent subsequence in compact K, and use continuity on K. This needs neither the completeness of all X nor a linear structure on the self-map. The final u depends on K and A; no uniqueness or canonical choice is asserted.

Vacuity witness: any singleton K and constant map to its point. No custom definitions, representatives, junk integrals or derivatives enter. Auxiliary normalization occurs only on K, where its denominator is positive. Compact support, L∞ duality, vector integrability and weak L¹ compactness do not arise.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

