# Fidelity comparison: Unitary-Spectrum-On-Circle

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the note's Lean or challenge)

Source read: Brezis (2011), Section 11.4, definition of isometry and unitary operator on printed p. 369 (PDF p. 384), Proposition 11.37 on printed p. 370 (PDF p. 385). Setting: H is a Hilbert space over C and T is in L(H). An isometry satisfies |Tu| = |u| for all u. A unitary operator is a surjective isometry. Proposition 11.37 has three assertions: (1) for an isometry, EV(T) is inside S^1; (2) for a unitary T, sigma(T) is inside S^1; (3) for an isometry that is not unitary, sigma(T) is the whole closed unit disc. The proof is left as "an easy adaptation" of Problem 44, question 6. The spectrum is the complement of the set of lambda with T - lambda I bijective (printed p. 366).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]` | ruled | Book: complex Hilbert space. Complex Banach space is more general; plan.md section 14 ("Normed, Banach or Hilbert spaces, as the argument requires"). Sketch below. |
| `[CompleteSpace E]` | source | Completeness of the Hilbert space. Needed (Neumann series). |
| `{T : E →L[ℂ] E}` | source | T in L(H): bounded and C-linear. |
| `hT : ∀ u, ‖T u‖ = ‖u‖` | source | T is an isometry. |
| `hs : Surjective T` | source | T is surjective, i.e. unitary. |
| conclusion `{μ ∣ ¬ Bijective (T - μ • 1)} ⊆ Metric.sphere 0 1` | source | sigma(T) inside S^1 = {\|lambda\| = 1}. |

Constants and witnesses: none.

## Own proof sketch for the Banach generalization

Let E be a complex Banach space (E nontrivial; the trivial case has empty spectrum), T a surjective isometry. Then ||T|| = 1, so mu in sigma(T) implies |mu| <= 1 (Neumann series for T - mu = -mu(I - T/mu) when |mu| > 1... equivalently the spectral radius is at most ||T||). T is injective (isometry) and surjective, so bijective, and by the bounded inverse theorem T^{-1} is bounded, and in fact ||T^{-1}y|| = ||y|| because T is an isometry. Hence for |mu| < 1 we have T - mu I = T(I - mu T^{-1}), with ||mu T^{-1}|| < 1, so I - mu T^{-1} is invertible by the Neumann series, and T - mu I is bijective. So sigma(T) lies in {|mu| >= 1} intersect {|mu| <= 1}, which is the unit circle. Only completeness of E and the norm are used; the inner product is never used.

## Traps

- Junk values: none. The spectrum is spelled by non-bijectivity. No division, no `sSup`.
- Vacuity: E = C, T = identity gives sigma(T) = {1}, within the circle. Hypotheses are satisfiable.
- Restriction of class: the book's Proposition 11.37 lists three assertions; this note formalizes only the second one (unitary). The other two are separate declarations in the same challenge file (`eigenvalues_subset_sphere_of_isometry`, `spectrum_eq_closedBall_of_isometry`) and the note links `Isometry-Spectrum-Closed-Disc`. I judge this a split of a multi-part proposition into separate notes, each stating its own assertion completely, not an omission within a note: the Statement is a complete and true claim. I flag it to the owner as a judgement call, since the task rule says that omitting one of several listed conclusions is a FAIL. If the owner reads that rule as applying to splits across notes, then both this note and its siblings would need merging. I do not read it that way, because every assertion is covered by some note.
- Stand-alone Statement: T, I, E, the set and the circle are all defined. "Surjective continuous C-linear operator such that ||Tu|| = ||u||" is explicit.
- Mathematical truth of the printed Statement: true (see sketch); no Lean-only convention.
- Mathlib restatement: the proof uses `spectrum.norm_le_norm_of_mem` plus a hand-made Neumann-series argument (`isUnit_sub_smul_of_near`, about 50 lines). It is not one or two Mathlib lemmas.
- Note's Fidelity section: accurate. It says "Generalized from a complex Hilbert space to any complex Banach space" and cites the second assertion of 11.37 and the definition on p. 369.

Verdict: PASS

Reasons: the printed Statement is the second assertion of Brezis Prop. 11.37, stated for complex Banach spaces, which I have shown to be true. No extra hypothesis and nothing lost within this note's claim. The split into three notes is flagged above.
