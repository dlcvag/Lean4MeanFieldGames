# Fidelity comparison: Sobolev-Restriction-Open-Subset

Auditor: codex. Scope: the requested statement and its defining predicates.

## Source premises reconstructed first

Evans, literature/books/foundations/Evans2010.pdf, §5.2.1–5.2.2, printed pp. 256–259: on an open Euclidean set Ω, k is a nonnegative integer and 1 ≤ p ≤ ∞. A scalar locally integrable function belongs to W^{k,p} when all distributional partial derivatives of order at most k belong to L^p. Tests are smooth with compact support INSIDE Ω. Functions are identified almost everywhere, and weak derivatives are unique almost everywhere. For every open U ⊆ Ω the same test identity restricts to U by extending tests by zero; each derivative's L^p norm can only decrease. This gives restriction on equivalence classes, with no boundary regularity, finite-volume or nonempty-domain assumption. Evans does not print a named bundled continuous linear restriction map. This is the consequence of the definition to be compared, including p = 1 and p = ∞.

These source premises were recorded before opening the target Lean or challenge and before reading the full note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type u; finite-dimensional real inner-product carrier | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on TauCeti Sobolev spaces) |
| universe u | typing |
| MeasurableSpace E | typing |
| NormedAddCommGroup E | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on TauCeti Sobolev spaces) |
| InnerProductSpace ℝ E | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on TauCeti Sobolev spaces) |
| FiniteDimensional ℝ E | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on TauCeti Sobolev spaces) |
| BorelSpace E; measure and topology agree | typing |
| mu : Measure E | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on TauCeti Sobolev spaces) |
| mu.IsAddHaarMeasure | ruled (docs/SPEC_CHANGES.md, 25 November 2026 owner ruling on TauCeti Sobolev spaces) |
| Omega : Opens E; carrier set | source |
| Omega.isOpen | source |
| U : Opens E; carrier set | source |
| U.isOpen | source |
| p : ENNReal; includes infinity | source |
| Fact (1 ≤ p) | source |
| hU : U ≤ Omega | source |
| k : ℕ | source |
| u : Wkp mu Omega p k; argument of the resulting map | source |
| Wkp order 0: Lp value with finite p-norm | source |
| W1p jet value component in Lp | source |
| W1p jet gradient component in Lp | source |
| W1p subtype property: weak integration-by-parts identities for every test and direction | source |
| WeakDerivStep lower-order component at each successive order | source |
| WeakDerivStep Lp derivative component at each successive order | source |
| WeakDerivStep subtype property: weak derivative identity | source |
| SobolevStage.Space; fixed recursively, not a caller-selected space | typing |
| SobolevStage.normedAddCommGroup | typing |
| SobolevStage.normedSpace | typing |
| SobolevStage.completeSpace | typing |
| SobolevStage.iteratedGradientL; fixed derivative projection | typing |
| weak-identity test phi : smooth scalar function with compact support inside the open set | source |
| weak-identity direction v : E; arbitrary | source |
| resulting continuous linear map: toFun | typing |
| resulting continuous linear map: map_add and map_smul laws | typing |
| resulting continuous linear map: continuity/boundedness | typing |

## Source against note and implementation

The body at `lean/AnalysisBase/Interface/Sobolev/Interpolation.lean:62` is exactly `TauCeti.Wkp.restrictL hU k`. There is no challenge, as declared in the request. The note describes a restriction map and acknowledges that Evans only supplies the implicit restriction property. The finite-dimensional Haar setting has an explicit owner ruling in `docs/SPEC_CHANGES.md` (25 November 2026); no unsupported abstract Sobolev generalization is required. The application is interior estimates in this batch.

For that generalization, choose an orthonormal basis E≃R^n. An additive Haar measure is a positive constant multiple of Lebesgue measure. Distributional test identities transport through that linear isometry and scale on both sides by the same constant. Restriction decreases each Lp norm, including p=1 and p=∞. Thus the proof works in precisely the ruled setting.

## Separate definition judgments

- **Body: PASS.** Upstream `TauCeti/Analysis/Sobolev/Wkp/Restriction.lean` restricts the Lp value at order zero, uses W1p restriction at first order, and recursively restricts the highest weak derivative with `LpToLpOfMeasureLeSMul`. Its `value_restrictL_ae`, `iteratedGradient_restrictL_ae` and `lowerOrder_restrictL` describe restriction at every order. The wrapper adds nothing.
- **Carrier/type: PASS.** `Wkp` in upstream `Wkp/Basic.lean:145` is Lp at order zero, W1p at order one, and iterated closed weak-derivative graph spaces thereafter. `W1p/Basic.lean:321` and `GraphStep.lean:161` impose genuine integration-by-parts identities. Value and derivative components lie in Lp, not in arbitrary function spaces. The graph norm is equivalent to Evans's Sobolev norm; the linked space note, rather than this restriction note, fixes that norm convention. The restriction is a real continuous linear map between the two graph spaces.
- **Representatives: PASS.** Restriction of a.e. equality follows from mu|U ≤ mu|Omega. Weak derivatives are a.e. unique on an open set. Upstream `Wkp.ext` identifies elements by their Lp value, so the output does not depend on which representatives were used.
- **Characterization: PASS.** For every input the output has the same value a.e. on U. That condition determines it uniquely, and its derivative projections are the original projections restricted to U. This characterizes restriction; it is not merely an unspecified map compatible with a few identities. Self-restriction and composition are established in upstream `restrictL_self` and `restrictL_restrictL`.
- **Arbitrary choice: PASS.** There **is** a `Classical.choose` internally: `restrictAux` chooses an element from `exists_restrict_succ`. Its value is forced by `value_restrictAux_ae`, and `Wkp.ext` makes all such choices equal. The definition therefore has no observable choice dependence or zero fallback.

## Vacuity, endpoints, readability and traps

The operator norm is at most one, uniformly in input and domain, not a bound chosen after u. Empty domains give the zero Sobolev space, as they should. k=0 is Lp restriction. p=1 and p=∞ are both included. Take U=Omega to obtain the identity; take a smooth compactly supported nonzero function supported in U to see nontrivial restriction.

No classical derivative of a nonsmooth representative is substituted for a weak derivative. Test functions have compact support **inside** the open set; the upstream construction uses `𝓓(Omega,ℝ)` and genuine weak derivative identities. This is not `HasCompactSupport` relative to restricted measure. Finite-dimensional derivative targets have their appropriate normed structure. No duality or weak L¹ compactness argument occurs. The signature is readable as finite-dimensional Sobolev restriction.

## Mechanical checks

`mfg.py coherence` reported stale built book and status editions and a project-wide count of 475 upstream declarations without notes. It emitted no target-specific zero-argument Prop warning. No other comparison was read; this inspection did not compile Lean or change records.

Verdict: PASS — the map is exactly canonical restriction of Sobolev equivalence classes, including both endpoint exponents; its internal choice is uniquely determined.

Validation: `mfg.py audit-form` checked this comparison after the final edits.
