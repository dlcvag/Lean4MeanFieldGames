# Fidelity comparison: ABGU-Reference-Potential

Auditor: codex (OpenAI family), 2026-11-23.

## Source premises reconstructed before reading the note or Lean

This section was written from the canonical source before opening the note or any Lean or challenge file. The source is `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, identified by the registry with SHA-256 `f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`. The displayed definition labelled `defining phi^0` is at lines 318–321, in the one-dimensional planning problem described at lines 280–317.

Fix a positive time horizon T and the rectangle Ω=(0,T)×(0,1). The spatial state is x∈[0,1]; the potential is used for (t,x)∈[0,T]×[0,1], including its boundary. Fix initial and terminal probability densities m₀,m_T on [0,1]. The source's standing Assumption 2 (lines 465–466) makes each density C¹, strictly positive at every x∈[0,1], and of total mass one. There are no existential parameters or chosen witnesses in this definition. For every point (t,x), define

φ⁰(t,x)=((T−t)/T)∫₀ˣm₀(y)dy+(t/T)∫₀ˣm_T(y)dy.

The two integrals are ordinary finite integrals: continuity of the densities on the compact spatial interval supplies integrability. T is nonzero because this is a positive time horizon. At t=0 and t=T the formula gives the respective cumulative distributions; at x=0 it gives 0 and at x=1 it gives 1. Its x derivative is the convex interpolation of the two densities and is strictly positive, uniformly on the closed rectangle (the source's remark at lines 468–489). The definition itself uses no Hamiltonian, Lagrangian, Legendre transform, unknown solution, distributional derivative or quotient representative. The paper supplies the exact formula directly, rather than citing another source for it.

## Comparison with the note and Lean

The source hash was checked and matches the registry. The note cites `almadehRankingMeanFieldPlanning2026`; that exact key is present in `bibliography/mfgv10_nn.bib` with the matching title and authors. The note's reference to `main.tex`, line 319, points to the displayed definition above. There is no secondary citation to verify for this definition. The source's positive time horizon is a standing convention of its planning rectangle; it is not an extra smoothness or probability assumption created by Lean.

The note was then read, followed by `RankingMFPChallenge.phi0` in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, lines 111–115. Its only project-defined dependency is `SpaceTime := ℝ × ℝ` at line 28. No project structure, assumption bundle, local instance, predicate, or hidden field occurs in this definition's closure. In particular, `HypothesisData` is not an implicit argument of `phi0`. I read its six fields separately to check the note's claim about Assumption 2, but none is smuggled into the definition. There is no theorem challenge assigned to this note.

**Source against note.** The interpolation formula, time-first coordinate order, integrands, limits and coefficients all agree. The note deliberately presents a total real-valued operation on arbitrary real T, arbitrary total real functions, and arbitrary space-time points. Its Statement explicitly gives the nonintegrable-integral and division-by-zero conventions and says when the operation represents the paper's reference potential. Thus it does not assert that arbitrary functions are probability densities, or that a divergent integral is an ordinary finite integral. On the source domain, continuity gives integrability on [0,x], T>0 excludes division by zero, and the operation equals the source formula. The note's broader type does not assert positivity, boundary values or interpolation of probability laws outside that domain.

**Note against Lean.** Lean's body is

```lean
(T - z.1) / T * (∫ y in (0 : ℝ)..z.2, m₀ y)
  + z.1 / T * ∫ y in (0 : ℝ)..z.2, mT y
```

This is exactly the note's formula with t=z.1 and x=z.2. Both integrals are oriented interval integrals with Lebesgue measure; in the paper's x∈[0,1] setting they are the stated integrals from 0 to x. Mathlib's `intervalIntegral.integral_undef` in `Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean` confirms the explicitly stated fallback for non-interval-integrable functions. There is no swapped endpoint, missing coefficient, exponent, derivative, or hidden existential witness.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | source | The source time horizon. The source uses T>0; the definition and note explicitly totalize the formula at all real T and do not claim the source's planning interpretation there. |
| `m₀ : ℝ → ℝ` | source | Initial density. A total ambient representative encodes the source's function on [0,1]; only its restriction to [0,x] matters for the source domain. |
| `mT : ℝ → ℝ` | source | Terminal density, with the same ambient-representative convention. |
| `z : SpaceTime` | source | The point (t,x) of evaluation, with time first; the source interpretation is on [0,T]×[0,1]. |
| First interval integral's bound variable `y : ℝ` | typing | Dummy integration variable for m₀ over the oriented interval from 0 to x. |
| Second interval integral's bound variable `y : ℝ` | typing | Dummy integration variable for mT over the same interval. |

There are no explicit or implicit hypotheses or project-bundle fields in `phi0`. The standing source conditions reconstructed above are semantic conditions for using this total formula as the paper's reference potential, not hidden assumptions of a theorem. The return type is ℝ. `SpaceTime` adds no hypotheses; its projections merely identify the two source coordinates. No `ruled` generalization of a theorem is being invoked, and there is no `excess` binder.

## Separate definition checks

- **Body: PASS.** The linear interpolation is exactly the printed formula, with the correct initial and terminal weights and both correct lower integration limits.
- **Carrier/type: PASS.** A real-valued function of real T, two total scalar functions and a real pair is a concrete totalization of the source expression. The Statement explicitly describes this carrier and its fallbacks; it does not pretend that T=0 or a nonintegrable density is valid paper data. On the source's compact rectangle and C¹ densities, the type represents the source's finite real potential.
- **Independence of representatives: PASS.** Equal density restrictions on [0,1] give equal integrals for every x∈[0,1], irrespective of ambient values elsewhere. More strongly, almost-everywhere equality on [0,1] suffices, by interval-integral congruence (`integral_congr_ae` in the same Mathlib file). Thus extending the source functions to ℝ cannot affect the reference potential on the rectangle. No quotient representative is selected. Values at x outside [0,1] can depend on the extension, and the note explicitly says they are not used for the paper.
- **Characterization: PASS.** This is an equality defining the unique interpolant of the two cumulative functions with precisely these affine-in-time coefficients, not a predicate merely compatible with the source. For T>0 and source data, substituting t=0 and t=T gives the two cumulative functions, and substituting x=0 and x=1 gives 0 and 1. Differentiating in x gives ((T−t)/T)m₀(x)+(t/T)mT(x), so the source's strictly positive reference density is recovered. These direct computations also verify that the ambient carrier has not changed the intended object.
- **Arbitrary choice/fallback: PASS.** There is no `Classical.choose`, noncanonical witness, or arbitrary chosen primitive. The cumulative functions are pinned by lower limit 0. There are fixed junk values at T=0 and for nonintegrable inputs, but both are explicitly part of the Statement and are excluded when it claims the source interpretation. They are not used to establish a source-domain identity.

## Vacuity, boundary cases, readability and known traps

The source assumptions are satisfiable: T=1 and m₀=mT=1 are smooth strictly positive probability densities, and direct integration gives φ⁰(t,x)=x throughout the source rectangle. This is a nonvacuous witness and tests both temporal endpoints and both spatial sides. No Lean compilation was needed to check this elementary definition identity.

The note's two warnings are accurate counterchecks, not counterexamples to its Statement. With T=0 and m₀=mT=1, the totalized value at (0,1/2) is 0 and has no interpolation interpretation. With T=1 and m₀=mT equal to 1/y on y>0 and 0 otherwise, the interval integral up to 1/2 is not integrable, so the totalized potential at (1/2,1/2) is 0. Neither input satisfies the paper's standing domain conditions, and the note explicitly identifies the failed interpretation. This satisfies section 7's requirement that a convention necessary for the mathematical Statement be stated in the Statement itself.

The note and definition have standard scalar mathematical language and serve the named boundary-data use. They contain no theorem conclusion, dependency-sensitive constant, weakened target theorem, compact-support claim, scalar-duality assertion, vector-valued assumption, or weak-compactness argument. The known traps concerning C_c support, (L∞)*, Banach targets and L¹ compactness are therefore inapplicable. No new source misprint was found.

## Mechanical warnings and scope of verification

The coordinator ran read-only `python3 tools/mfg.py coherence`: it inspected 686 notes and exited 1 with six consistency problems. The generated book fragments for the four notes in this audit batch do not match their notes, including `ABGU-Reference-Potential`; the built book edition and `docs/ledger.csv` are stale. These are recorded limitations of generated metadata, not evidence that the audited `phi0` formula disagrees with its note. This comparison concerns the requested source, current note and current Lean definition; it does not certify the stale generated book. Nothing was regenerated or changed to resolve these findings.

The command printed no disguised-zero-argument-`Prop` warning or other semantic-closure warning for this target. Its three proof-done/task-open warnings concern `GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold` and `GPSM16-Lemma-Parameters`; the report also counted 331 upstream declarations without notes. Those warnings concern other notes or repository coverage. In `phi0`'s local closure the only project dependency is the transparent real-pair abbreviation, so no unproved fixed proposition is being assumed.

Verdict: PASS

The source-domain definition is exact, and the broader operation and its junk values are stated explicitly in the note rather than silently treated as the paper's object. Every binder is accounted for; no excess hypothesis, hidden bundle field, arbitrary primitive, changed source value, or vacuous source-domain integral was found.
