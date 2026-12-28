# Fidelity comparison: Essential-Support

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises reconstructed before reading the note's Lean

Source read: Brezis (2011), Proposition 4.17 (and definition of the support) and Remark 9, printed pp. 105-106 (PDF pp. 120-121, page images inspected).

Proposition 4.17: let f : R^N -> R be ANY function (no measurability). Let (omega_i) be the family of all open sets on which f = 0 a.e., and omega their union. Then f = 0 a.e. on omega. By definition supp f is the complement of omega. The proof handles the uncountable family by second countability: every open set is a union of members of a countable basis, so omega is a countable union of the a.e.-null pieces. Remark 9: the support does not depend on the representative; for continuous f it is the usual support. Lebesgue measure on R^N throughout.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : N | ruled | plan.md section 14 (explicit Euclidean setting); d = 0 is a point with Dirac volume, where the four claims hold trivially. |
| E : Type*, [Zero E] | ruled | plan.md section 14, "Target spaces: ask only for the structure the argument uses". Own proof sketch for arbitrary E with a zero: "f = 0 a.e. on U" means volume(U inter {f != 0}) = 0 (outer measure; U is measurable). Let B be a countable basis of R^d. If omega = union of the open sets U_i with that property, each x in omega lies in some U_i and then in a basis member B_x inside U_i, which is also null. So omega is the union of the countably many null basis members it contains, hence volume(omega inter {f != 0}) = 0. No topology, linear structure or measurability on E or f is used. |
| f : EuclideanSpace R (Fin d) -> E | source | "any function f : R^N -> R", here with a general codomain; no measurability assumed, as in the book. |
| Conclusion 1: f =ᵐ[volume.restrict omega] 0 with omega = the union over all open U with f =ᵐ[volume.restrict U] 0 | source | Printed claim: f = 0 a.e. on omega. |
| Conclusion 2: (volume.restrict (support f)).support = omega^c | standing | Brezis defines supp f := omega^c; this says that this set is Mathlib's `Measure.support` of Lebesgue measure restricted to {f != 0} (the points all of whose neighbourhoods have positive measure there). Proof: x lies outside that support iff some open neighbourhood U has volume(U inter {f != 0}) = 0 iff x lies in some open set where f = 0 a.e. A conclusion, not a hypothesis, and true; it is the bridge used by the note Convolution-Essential-Support-Subset. |
| Conclusion 3: IsClosed (volume.restrict (support f)).support | standing | omega is a union of open sets, hence open, so its complement supp f is closed; true by the definition. |
| Conclusion 4: f =ᵐ[volume.restrict ((volume.restrict (support f)).support)^c] 0 | standing | The same as Conclusion 1 once Conclusion 2 is used (the complement of the support is omega). |

## Constants and witnesses

None; no constants. The conclusions are equalities and almost-everywhere statements about explicit sets.

## Traps

- Junk values: `f =ᵐ[mu] 0` is exactly `mu {f != 0} = 0`, with no integral or `eLpNorm`, so no junk. For non-measurable f, `volume.restrict U {f != 0} = volume (U inter {f != 0})` for measurable U (`restrict_apply'`), which is the outer measure, matching the book's "any function". Mathlib's `Measure.support` is defined as the set of points with `∃ᶠ u in (𝓝 x).smallSets, 0 < mu u`, i.e. every neighbourhood has positive measure (read in `Mathlib/MeasureTheory/Measure/Support.lean`, line 59): the correct topology (the standard topology of R^d) and the correct notion.
- Vacuity: f = 0 gives omega = R^d and support empty, all four claims hold consistently; f = indicator of a ball gives the closed ball. Non-trivial.
- Restriction: none; the Lean generalizes the codomain. Extra hypotheses: none.
- Mathlib restatement: the proof is not a one-line application of a single Mathlib lemma in the file I read (the note's proof idea uses Lindelof/second countability and `compl_support_eq_sUnion`-style lemmas); I did not find a reason to ask for `restates_mathlib`, though the result is close to Mathlib's description of the complement of a measure's support (`compl_support_eq_sUnion`, `support_mem_ae`). A finding for the project, not a failure.
- Standalone Statement: "measure support of Lebesgue measure restricted to {f != 0}" is used in item 2 without being defined (points all of whose neighbourhoods have positive measure there). The object is identified via the printed definition of omega, so the Statement is readable; recorded as a minor finding. Mathematics in LaTeX.
- Error in the note's Fidelity section: it says Brezis states Proposition 4.17 "for measurable real-valued functions on an open set Omega". The page says "any function f : R^N -> R" on all of R^N. This does not affect the verdict (the Lean matches the book).

Verdict: PASS

The Lean states Brezis's Proposition 4.17 in a codomain-general form I proved above, with the support identified as Mathlib's `Measure.support`, correct topology, no measurability or other hypothesis added.
