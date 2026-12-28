# Fidelity comparison: Cylinder-Sobolev-Max

Auditor: codex (OpenAI). Date: 2026-11-30.

## Premises reconstructed before opening Lean

Source read: Evans–Gariepy 2015, §4.2.2 Theorem 4.4(iii)–(iv), printed pp. 153–154 (PDF pp. 169–170). For an open Euclidean U, 1≤p<∞ and f∈W1p(U), f+ has derivative Df on {f>0} and zero on {f≤0}; moreover Df=0 a.e. on {f=0}. Max(u,v)=u+(v−u)+ then has the derivative of u on {u≥v} and of v on {u<v}, with agreement on the tie set. The cylinder assertion, including the endpoint p=∞, is an unprinted project consequence in the concrete periodic space-time geometry; all time and spatial derivatives must be included. No boundary zero-trace assumption should be imposed on u or v.

## Binder classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Finite spatial dimension including zero.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| T | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Any real upper time endpoint.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| p | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Extended exponent, including infinity.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| [Fact (1≤p)] | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Sobolev exponent range.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| u | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. First arbitrary graph element.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| v | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Second arbitrary graph element.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| w | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Existential maximum graph element.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| dir | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Every Option(Fin d), including none for time.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| z | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. AE cylinder point.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| SobolevGraph.value | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Native Lᵖ class indexed by none.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| SobolevGraph.time derivative | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Native Lᵖ class indexed by some none.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| SobolevGraph.spatial derivatives | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Native Lᵖ classes indexed by some(some i).  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| SobolevGraph.membership | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. All weakGraph kernel identities for all directions and admissible tests.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| C1PeriodicTest.toFun | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Real function on time×Euclidean space.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| C1PeriodicTest.contDiff | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Global C¹ regularity.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| C1PeriodicTest.periodic | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Spatial integer periodicity for every time.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| φ | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Every C¹ periodic test.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| InteriorTime: VanishesAt 0 | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Time tests vanish at initial face.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| InteriorTime: VanishesAt T | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Time tests vanish at terminal face.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| x in VanishesAt | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Every spatial point.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| t in test periodicity | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Every real time.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| k in IsPeriodic | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Every integer spatial vector.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| i in graph construction | ruled | plan.md §7 permits explicitly identified project lemmas; §14 permits this setting. Independent proof below. Every time/spatial direction; time-face condition only when i=none.  Recorded owner decision in plan.md section 7, 22 November 2026 (restricted statements and project lemmas). |
| weakGraph.zero_mem | typing | Proved submodule closure field of weakGraph, not an assumed analytic restriction. |
| weakGraph.add_mem | typing | Proved submodule closure field of weakGraph, not an assumed analytic restriction. |
| weakGraph.smul_mem | typing | Proved submodule closure field of weakGraph, not an assumed analytic restriction. |

## Comparison and checks

Verdict: PASS

Source versus note: this is explicitly the consequence of Evans–Gariepy Theorem 4.4(iii) obtained by max(u,v)=u+(v−u)⁺, not item (i)'s product theorem. The note discloses the cylinder setting and the added infinity endpoint. The challenge and production target match in both the value identity and the quantifier over all time/spatial directions.

Bundle inspection: `Spec/Sobolev/Cylinder.lean` defines cylinderMeasure as unnormalized restricted time Lebesgue measure on (0,T) times normalized Haar measure. SobolevGraph contains the native Lᵖ value, time derivative and spatial derivatives, with the exact integration-by-parts kernel equations. The C¹ periodic test bundle has only function, regularity and periodicity fields; time tests vanish at both faces, whereas spatial tests have no face condition. These tests include all smooth compact interior time tests, and the extra zero-face tests give the same distributional derivative by approximation. No trace-zero condition is imposed on u or v.

Independent extension proof: in periodic coordinate charts, apply truncation to v−u. The positive-part derivative is 1_{v>u}(Dv−Du) in each direction. Adding Du gives Dv on {u<v} and Du on {v≤u}; locality gives equal derivatives AE on the tie set, so the convention there is sound. The same argument applies to time, with tests of zero endpoint values. For p=∞ first apply the local W¹,¹ truncation formula (finite cylinder measure), then use the pointwise derivative bound to recover L∞ membership. For d=0 the time direction remains. For T≤0 the measure is zero and all AE identities are trivial; this case is disclosed and does not trivialize the positive-time theorem.

Definition checks: body PASS (weak equations); carrier PASS (full value/time/spatial graph); representative independence PASS (finite unions of null sets suffice for max and piecewise derivatives); characterization PASS (distributional W¹,p on the cylinder); choice PASS (no canonical pointwise representative promised). C¹ tests and their derivatives are bounded on the compact closure of one cell, so pairings with Lᵖ classes are integrable even at p=1. All fderiv calls are genuine. The witness w depends on u,v,d,T,p and has the prescribed components, so the existential target is not weakened to arbitrary membership. Zero and smooth periodic data witness non-vacuity.

Mechanical check: `python3 tools/mfg.py coherence` reported no warning or failure for this note or target. This is a fidelity review; no new build, audit record, or approval is claimed.
