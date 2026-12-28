# Fidelity comparison: Interior-Lipschitz

Auditor: codex. Date: 2026-11-27.

## Source premises recorded before opening Lean or challenges

Ekeland–Témam I.2, Corollary 2.5 p. 13 (PDF p. 28): a lower semicontinuous convex function on a barrelled space, in particular a Banach space, is continuous on the interior of its effective domain. Together with Corollary 2.4 pp. 12–13, a proper convex function on a normed space is locally Lipschitz there once locally bounded above. Thus on a real Banach space, for every proper l.s.c. convex f and every x in int(dom f), there exist a neighborhood radius and a finite Lipschitz constant valid for every pair of points in that neighborhood. They may depend on f and x. This does not assert uniform Lipschitz continuity over the whole interior.

These premises were written before reading the complete note, its Lean statement, or its challenge. Only citation lines from the notes were inspected to locate sources. Local PDFs were inspected directly (the Ekeland–Témam scan visually); no other auditor comparison was read.

Verdict: PASS — The Banach-space local Lipschitz statement follows the cited continuity and Lipschitz results without hidden hypotheses.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| universe u | typing | Universe levels do not impose a mathematical size restriction. |
| E : Type* | standing | Real ambient space in the cited source; normed setting under plan.md section 14. |
| [NormedAddCommGroup E] | standing | Additive group and norm of the ambient real normed space. |
| [NormedSpace ℝ E] | standing | Compatible real scalar multiplication. |
| [CompleteSpace E] | source | Banach case explicitly stated in Ekeland–Témam Corollary I.2.5. |
| f : E → EReal | source | Proper convex l.s.c. function. |
| hf : IsProper f | standing | Source proper-function convention: no minus infinity and a nonempty finite domain. |
| hf.1 : ∀ z, f z ≠ ⊥ | standing | First conjunct of the project predicate; every z in the ambient space. |
| hf.2 : ∃ z, f z ≠ ⊤ | standing | Second conjunct; combined with the first, a finite-value witness, not an optimizer. |
| hc : ConvexOn on finite domain | source | Source convexity. |
| hl : LowerSemicontinuous f | source | Corollary I.2.5. |
| x : E | source | Every interior point. |
| hx : x ∈ interior {y : f y < ⊤} | source | Interior of effective domain in the norm topology. |
| ∃ r : ℝ, 0 < r | source | A genuine neighborhood, not an empty radius-zero ball. |
| ball x r ⊆ finite domain | source | Local finiteness in the source continuity/Lipschitz conclusion. |
| ∃ L : ℝ≥0 | source | Finite local Lipschitz constant. |
| all y,z ∈ ball x r in LipschitzOnWith | source | Uniform bound for every pair in that neighborhood. |

The table expands the project-defined predicates used by this target. There is no additional project-defined structure with hidden fields; `StrongDual`, `ContinuousLinearMap`, `ConvexOn`, and normed-space instances are upstream types. In particular `ConvexOn` includes convexity of the domain as well as the Jensen inequality.

## Source against note; note against Lean

The exact source is Ekeland–Témam Corollaries I.2.4 and I.2.5, pp. 12–13. The note states the Banach case explicitly named in the source, with properness, convexity, l.s.c., and an interior point. Lean returns a positive radius, finite values throughout the ball, and a finite Lipschitz constant. It does not substitute differentiability, finite dimension, reflexivity, or global Lipschitz continuity. The broad Brezis citation is not the precise locator; Ekeland–Témam supplies the needed result.

For an independent check, Baire applied to the closed finite sublevel sets on the open interior of dom f gives an upper bound on some ball. Convexity transports a finite upper bound to a neighborhood of the given interior x, using a point beyond x still in dom f. The two-sided ball estimate from Corollary I.2.4 then yields local Lipschitz continuity. Completeness is used in the Banach/Baire step, not in the elementary local estimate.

## Definition checks

**Body: PASS.** `IsProper f` unfolds to `(∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤`. `conjugate f p` is the complete-lattice supremum of `p x − f x` over all x. Where used, `subdifferential` explicitly requires both finite-value guards and the global affine supporting inequality. These are precisely the source formulas, not surrogate properties.

**Carrier/type: PASS.** Functions take values in EReal, and slopes are continuous real linear functionals; pairing values are finite real numbers. **Independence of representatives: PASS.** These are actual functions and functionals, with no quotient representatives. **Characterization: PASS.** The bodies give the full source definitions. **Arbitrary choice: PASS.** Supremum/infimum in EReal is mathematically specified; noncomputability is not a zero fallback or a selected optimizer. Convexity is `ConvexOn ℝ {x : f x < ⊤} (fun x => (f x).toReal)`: its first conjunct makes the finite domain convex. Properness excludes bottom there, so the second conjunct is exactly Jensen convexity for finite values. Outside the domain the extended-real inequality is automatic; coefficients zero or one cause no change.

## Quantifiers and witness dependence

The radius r and constant L may depend on E,f,x. They precede the pairwise y,z quantifiers within LipschitzOnWith and must work for every pair in the ball. No dimension-only or globally uniform constant is promised by the source or note.

## Vacuity, junk values, and known traps

f=0 on R has full interior domain and witnesses r=1,L=0. An indicator of a closed half-space tests a nontrivial finite domain; the assertion applies at interior points, not on its boundary. hf excludes bottom and the returned ball inclusion excludes top, so toReal there is the true finite value, never its zero fallback. An empty interior gives no x satisfying hx, which is the correct conditional theorem, not a hidden global existence claim.

The compact-support/restricted-measure trap, the false identification of the dual of L-infinity with L1, weak compactness from an L1 bound, and missing vector-valued integration hypotheses do not occur here. The dual is the actual continuous real dual, not a representation by integrable functions. No integral, `fderiv`, or arbitrary `Classical.choose` value occurs in the statement or its local definitions.

## Mechanical warnings and scope of verification

`python3 tools/mfg.py coherence` completed with exit code 1: the built book edition is out of date. It printed three unrelated open-task warnings (GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold, GPSM16-Lemma-Parameters) and the aggregate notice that 388 upstream declarations have no note. It printed **no warning for this statement**, including no zero-argument Prop warning. Inspection of the actual local definition closure found no fixed proposition smuggled in as a hypothesis. The book failure is not a mathematical failure of this target.

The production and challenge signatures were compared directly, with whitespace normalized, and match. This was a statement/definition audit, not a new compilation or proof certification. No other auditor comparison or seeded-test fixture was read. No audit/approval record was made.
