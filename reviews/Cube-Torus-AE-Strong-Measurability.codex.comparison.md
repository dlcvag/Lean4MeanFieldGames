# Fidelity audit: Cube-Torus-AE-Strong-Measurability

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
| [TopologicalSpace E] | ruled (plan.md section 7, project-lemma ruling) |
| Cell d: val : Fin d → ℝ (internal representative carrier) | typing |
| Cell d: property ∀ i : Fin d, 0 < val i ∧ val i ≤ 1 | ruled (plan.md section 7, project-lemma ruling) |

## Source against note; note against Lean; independent proof

The note explicitly calls this a project lemma and states the same arbitrary topological target as `cubeToTorus_aestronglyMeasurable_iff`. Neither version assumes a Borel measurable structure on E, separation, separability, periodicity, or prior measurability of f. No challenge is attached.

Independent proof: strongly measurable functions are pointwise limits of measurable simple functions; almost-everywhere strong measurability means equality almost everywhere to such a function. Pullback along s preserves simple-function measurability and pointwise convergence. In reverse, use the measurable inverse on its measurable image, extend the simple functions by a fixed target value outside that image, and transfer the exceptional null set. A target value exists because f is defined on the nonempty coordinate space. Values outside the cell have zero restricted measure. This argument works for an arbitrary topology: it uses convergence, not uniqueness of limits. I checked `MeasurableEmbedding.aestronglyMeasurable_map_iff` in Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean; its extension argument agrees with this sketch. Plan.md section 14 also permits exactly the target structure needed for measure theory.

Witness dependence: the auxiliary simple approximations and strongly measurable representatives may depend on f and its topology; the theorem does not choose a canonical representative or claim a uniform approximation rate. Vacuity: constant maps to any inhabited topological target are strongly measurable, including d = 0. No hidden Banach or separability requirement is needed here. No totalized integrals, derivatives, compact-support density, duality or weak sequential compactness is claimed. The equivalence is the entire advertised result.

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
