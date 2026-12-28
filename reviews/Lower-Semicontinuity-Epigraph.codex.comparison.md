# Fidelity comparison: Lower-Semicontinuity-Epigraph

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

Brezis2011 §1.4, p. 10, basic fact 1: E is any topological space; φ:E→(−∞,+∞]; epi φ={(x,t)∈E×ℝ:φ(x)≤t}; φ is lower semicontinuous iff this real-height epigraph is closed. Finite domain nonemptiness, convexity, completeness, and a norm on E are not required for this fact. The source excludes −∞ by convention and explicitly allows +∞; its l.s.c. definition is closure of every real sublevel set. The converse follows by pulling the epigraph back along x↦(x,t).

The cited local editions were checked against bibliography/mfgv10_nn.bib. No other panel comparison or seeded fixture was read.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| E : Type* | typing | Carrier for the stated real normed space. |
| [NormedAddCommGroup E] | standing | Source normed-vector-space setting; its topology is the norm topology. |
| [NormedSpace ℝ E] | standing | Real linear structure and continuous real dual. |
| f : E → EReal | source | Extended-real function. |
| hf : IsProper f | standing | Proper extended-real function convention. |
| hf.1: ∀ z, f z ≠ ⊥ | standing | No value −∞; z ranges over the entire domain carrier. |
| hf.2: ∃ z, f z ≠ ⊤ | ruled | Finite-domain restriction; plan.md section 7, recorded decision of 22 November 2026 allowing explicitly disclosed restricted cases. |
| properness: a finite point exists | ruled | Restriction expressly identified in Statement and Fidelity; plan.md section 7, recorded decision of 22 November 2026 allowing explicitly disclosed restricted cases. |
| z : E × ℝ in the epigraph | source | Every point and every real height; no infinite heights. |
| x in lower-semicontinuity quantification | source | Every basepoint in the norm topology. |
| real sublevel thresholds | source | All real thresholds, as in Brezis §1.4. |

## Source comparison and scope

Brezis §1.4 p. 10 gives exactly the real-height epigraph equivalence, on any topological space and without requiring a nonempty effective domain. The note explicitly restricts to proper functions on a real normed space. The properness restriction is named in both Statement and Fidelity, so plan.md §7 permits this stepping stone. The normed setting is the convex-analysis interface setting used throughout the note. The phrase in Fidelity that both sources allow arbitrary extended-real functions should be read with care: Brezis explicitly excludes −∞ in this section; Ekeland's general convention is broader. The verified Brezis fact already supports the present narrower statement.

The production theorem and challenge are identical. `IsClosed {z : E × ℝ ...}` really uses real heights, not an EReal product accidentally admitting infinity-height fibers. `LowerSemicontinuous f` uses EReal's order topology, which expresses the standard extended-value lower semicontinuity. No convexity or completeness has been slipped into the signature.

## Independent equivalence and definitions

If f is l.s.c. and (x,t) lies outside its epigraph, t<f(x). Choose a real intermediate level a between t and f(x); lower semicontinuity gives a neighborhood of x where f>a, and t has a neighborhood below a. Their product misses the epigraph. Conversely, for every real a, the continuous map x↦(x,a) pulls the closed epigraph back to {f≤a}, proving these sublevels closed. The −∞ sublevel is empty under properness, and the +∞ sublevel is the whole space. This proves the source equivalence in the declared setting.

Definition-body verdict: PASS for the real-height epigraph and IsProper. Carrier verdict: PASS for E×ℝ and EReal-valued f. Representative-independence verdict: PASS, no quotient data. Characterization verdict: PASS by the sublevel argument. Arbitrary-choice verdict: PASS, no choice or totalized scalar conversion occurs. IsProper's universal nonbottom clause excludes −∞ and its existential clause excludes the identically +∞ function; this is an actual restriction, not merely a typing requirement. The theorem happens not to need the existential clause, but that does not defeat the explicitly permitted restricted case.

## Vacuity, witnesses, junk values, and strength

Take f=0 on ℝ: its epigraph is the closed upper half-plane. An indicator of a nonempty closed set gives a proper extended-valued example. The equivalence is not vacuous: on ℝ, f(0)=1 and f(x)=0 for x≠0 is proper, fails l.s.c., and has a nonclosed epigraph, with (1/n,0) converging to the missing point (0,0).

There are no output constants or witnesses, integrals, derivatives, `toReal`, or quotient choices. This is the actual biconditional, not one direction presented as an equivalence. The known PDE-support and Lp-duality traps do not arise. The only limitations are the explicit proper/normed setting restrictions.

## Mechanical check and audit limits

`python3 tools/mfg.py coherence` printed no warning for this note, its target, or a nullary Prop in its closure. Its exit status 1 concerned the stale generated book and ledger; its three task warnings concern GPSM15/GPSM16. Neither was rewritten. I inspected the actual production signature and independent challenge, which are identical after whitespace normalization. This comparison does not claim a new compilation or kernel replay. No other panel comparison or seeded fixture was read, and no audit record was written.

Verdict: PASS
The real-height epigraph and lower-semicontinuity notions coincide, the extra properness restriction is disclosed and ruled, and the exact biconditional matches Lean.
