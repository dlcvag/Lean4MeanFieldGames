# Fidelity comparison — Measure-Continuity-Set-Limit

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

Friedman1982.pdf, PDF page 7 (two-page scan), printed pp. 6–7, Theorem 1.2.2 and Corollary 1.2.3: μ is a measure on a sigma algebra and E_n is a sequence of measurable sets. If the set limit exists (liminf=limsup) and μ(union_n E_n)<∞, then μ(lim E_n)=lim μ(E_n). All sets and the measure are arbitrary under these assumptions; indices begin at 1, an immaterial reindexing. No probability or sigma-finiteness assumption.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| α : Type* | standing | Underlying measure-space set |
| MeasurableSpace α | typing | Sigma algebra in which source sets lie |
| μ : Measure α | source | Arbitrary countably additive measure |
| E : ℕ → Set α | source | Sequence of sets; indexing from zero rather than one is harmless |
| hE: every n : ℕ, MeasurableSet (E n) | source | All sets belong to the source sigma algebra |
| hlim : liminf E atTop = limsup E atTop | source | Existence of the source set limit |
| hfin : μ (⋃ n, E n) < ⊤ | source | Finite measure of the full union |
| n in measure convergence | source | Sequence index tending to infinity |

## Comparison and adversarial checks

The source was visually checked because the local PDF is a scan with no extractable text. On PDF page 7, the right-hand printed page 7 states Corollary 1.2.3 with exactly existence of the set limit and finite measure of the union. The left-hand printed page 6 supplies the liminf/limsup inequalities. The note’s citation and quantification are correct despite its empty front-matter sources list; the body identifies the actual book and locator.

The declaration at `lean/AnalysisBase/Lp/MeasureComplements.lean:71` and the challenge match the Statement: measurability of every E_n, pointwise set-liminf equality with limsup, finiteness of the entire union, and convergence to μ(limsup E). Lattice liminf/limsup of sets mean eventual membership/infinite recurring membership; equality implies eventual stabilization of each point’s indicator to the common limit. There is no project-defined object in the closure.

Independent proof: all indicators are dominated by 1_U for U=⋃E_n with μ(U)<∞, and converge pointwise to the common-limit indicator. Dominated convergence proves convergence of their integrals. Alternatively, use the two inequalities on source p. 6 to squeeze liminf and limsup of measures. All relevant sets are measurable and their measures finite, so convergence in ENNReal is the usual finite-real convergence. There is no Bochner integral in the theorem itself, no `toReal` fallback and no unguarded infinity subtraction.

Taking E_n a fixed finite-measure measurable set provides a nonempty example; E_n=∅ also works. The finiteness condition is substantive: E_n=[n,∞) in Lebesgue ℝ has set limit empty and all measures infinite, so the conclusion fails without it. No probability, sigma-finiteness or extra ambient-topology assumption is inserted. There is no constant or witness in the conclusion. The target is the full cited corollary, and none of the support, scalar-duality, vector-target or L¹ compactness traps applies.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
