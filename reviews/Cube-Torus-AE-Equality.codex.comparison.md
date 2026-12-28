# Fidelity audit: Cube-Torus-AE-Equality

## Premises reconstructed before reading the note statement or Lean

The citation metadata identifies this as a project lemma, not a printed theorem. I checked bibliography/mfgv10_nn.bib, key brezisFunctionalAnalysisSobolev2010: the actual publication is Brezis (2011), available as literature/books/foundations/Brezis2011.pdf. Chapter 4, pp. 89–91, takes a sigma-finite measure space, defines almost everywhere by null exceptional sets, uses real-valued measurable functions, and identifies functions equal almost everywhere. Its Lp convention covers 1 <= p <= infinity. The notation preceding Proposition 4.20 takes an arbitrary open subset Omega of R^N: C_c^infinity(Omega) means smooth functions whose support lies in some compact K contained in Omega, not merely compact support in the ambient space. Exercise 4.18 uses periodicity f(x+T)=f(x) almost everywhere for an arbitrary locally Lp real function; it is not a cube-to-torus transfer theorem.

Thus the cited source supplies conventions, but no premises or quantifiers for the present transfer claim. In particular it does not assert a choice of quotient representatives or a cube-to-torus equivalence. The project-lemma ruling in plan.md section 7 permits an independently justified auxiliary statement, clearly labeled as such. The comparison below must check the actual proposed quantifiers and give its own proof, rather than attribute them to Brezis. This premises record was written before opening the full note, its Lean, or its challenge.

## Binder and hypothesis inventory

The project-specific parameters are authorized by the project-lemma ruling, not falsely attributed to Brezis. Internal Cell fields are listed because the transfer uses that subtype; they are constructed by the section, not extra assumptions on f. Upstream typeclasses are not project-defined bundles.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ; universally quantified dimension | ruled (plan.md section 7, project-lemma ruling) |
| E : Type u; arbitrary target | ruled (plan.md section 7, project-lemma ruling) |
| universe u | typing |
| f : (Fin d → ℝ) → E; arbitrary total function | ruled (plan.md section 7, project-lemma ruling) |
| g : (Fin d → ℝ) → E; independently arbitrary | ruled (plan.md section 7, project-lemma ruling) |
| x under each almost-everywhere equality | typing |
| Cell d: val : Fin d → ℝ (internal representative carrier) | typing |
| Cell d: property ∀ i : Fin d, 0 < val i ∧ val i ≤ 1 | ruled (plan.md section 7, project-lemma ruling) |

## Source against note; note against Lean; independent proof

The note is explicitly tagged `project-lemma` and disclaims a printed theorem. Its mathematical statement agrees with `cubeToTorus_ae_eq_iff`: the same f and g, arbitrary E, both directions, and precisely the two named measures. No measurability, topology, or periodicity is silently required. No challenge is attached, as disclosed; this limits challenge evidence, not the mathematical claim.

Independent proof: apply the section's equivalence of null exceptional sets to A = {x : f(x) ≠ g(x)}. A need not be measurable: a measurable embedding preserves the outer-measure formulation for arbitrary sets. Equivalently apply the predicate result to x ↦ (f(x),g(x)) and equality of its components. This matches the Lean proof and checks both directions. Constants/witnesses: none; the assertion is uniform in d, E, f, g.

Vacuity and traps: f = g is a concrete satisfiable instance; for E = ℝ, f = 0 and g = 1 give false propositions on both sides since the measures have mass one. An empty E admits no f from this nonempty domain, but the theorem is useful and nonvacuous for inhabited targets. It does not confuse equality everywhere with equality almost everywhere. No derivatives, integrals, duality, compact-support claim or weak compactness inference occurs. Arbitrary target types are appropriate because only equality is used. The target is the full advertised bridge, not a weakened density or PDE theorem.

## Definitions and representative checks

Inspected `lean/AnalysisBase/Spec/Domains/CubeTorus.lean`, `Spec/Domains/Torus.lean`, and the bridge in `Domains/TorusModel.lean`. Write s(t) for the coordinates of `torusSection d t`, and Q = [0,1)^d. `cubeToTorus f = f ∘ s`.

- Body: PASS. This is evaluation on the fixed (0,1]^d section, not a zero extension or a conditional fallback.
- Carrier/type: PASS. The torus is the finite product of real circles of period one; coordinate space has its ordinary finite product Lebesgue measure. `torusMeasure` is the product of normalized circle Haar measures, of mass one, including d = 0. `Cell` is precisely the stated half-open cell; its two subtype fields are included in the table.
- Well-definedness: PASS. `cellEquiv` is Mathlib's measurable equivalence to that cell; each torus point has exactly one representative there. Evaluation does not depend on a supplied quotient representative.
- Characterization: PASS. This gives exactly the fixed-cell transfer the note links. It is not claimed to descend an arbitrary nonperiodic function with all its values intact. Pointwise equality with a different cell convention would be false.
- Arbitrary choices: PASS. The choice of half-open cell is explicit and deterministic, with no junk value or unconstrained `Classical.choose` in the definition. For example, in dimension one the zero torus point selects 1, not 0. Periodic functions agree at these endpoints; for general functions the differing cell boundaries have measure zero.

The coordinate section is a measurable embedding and pushes Haar measure to Lebesgue measure restricted to (0,1]^d. I checked the local proof against `UnitAddTorus.measurePreserving_equivPiIoc` in Mathlib/Analysis/Fourier/AddCircleMulti.lean. For d > 0, the symmetric difference with Q lies in finitely many coordinate hyperplanes, of measure zero; for d = 0 both cells are the singleton empty tuple. Thus s pushes Haar measure to volume restricted to Q as well. This is the substantive bridge, not an assumption imposed on f.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It reported no warning for this statement or a nullary Prop in its closure. Its exit status was 1 because the built book and status editions were out of date. Five unrelated warnings concerned open tasks for already proved FGU/GPSM results; it also reported 422 upstream declarations without notes. These are not hypotheses of this theorem and do not establish a fidelity defect here. No book or record was rewritten.

This was a statement/definition audit, not a fresh compilation or kernel replay. I inspected the actual Lean source, not just the generated snippet. No other system's comparison was read. No audit or approval record was made.

Verdict: PASS

The statement faithfully expresses the explicitly labeled project lemma, with the quantifiers and definitions justified above.
