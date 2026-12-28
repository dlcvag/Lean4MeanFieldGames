# Torus and cylinder trial

Date: 2 November 2026. Agent: Codex. Branch: `work/TORUS-TRIAL`.
Baseline: `f529706a25e736747c2a5ab3f08c5ddfadb67848`.
Lean v4.35.0; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Recommendation, subject to the person's choice

Use `UnitAddTorus (Fin d)` with explicit normalized product Haar measure as the carrier
of torus `Lp` and almost-everywhere classes. Use periodic functions on
`EuclideanSpace ℝ (Fin d)` as the interface for differential calculus and smooth tests.
Keep the fundamental cell as a measure-preserving bridge, with no second implementation
of norms or membership. Use restricted Lebesgue time measure times the same spatial
measure for cylinders. This is a recommendation supported by a trial, not a model decision
or a public Sobolev specification.

The evidence changes the emphasis of the plan's tentative preference for periodic functions
as canonical. Differential calculus transfers cleanly to Euclidean space, but translation,
Young, quotient classes and Fourier theory are already native to the group. In particular,
strong continuity of translations takes a short application of Mathlib on the group, whereas
the sibling proves the cell version using buffered Euclidean truncations. Maintaining both
independent theories would create more compatibility obligations than the differential lift
interface itself. A periodic-facing PDE API remains useful whichever carrier is chosen.

## Seven-way comparison

“Compiled” means a declaration in the two trial files was accepted by Lean; “remaining”
means an interface was identified, without a claim that its proof has been completed.

| Item | Periodic Euclidean model | Group model | Evidence and remaining work |
|---|---|---|---|
| 1. Cell and measure | Use `(0,1]^d` for the bridge; the sibling's `[0,1)^d` has the same restricted volume. Spatial mass is one, with no extra division. | Explicit product of `AddCircle.haarAddCircle`, a probability measure. | Compiled cell normalization, Ico/Ioc a.e. equality and measure equality, and measure-preserving equivalences. For `d>0`, the global quotient from Euclidean volume is **not** measure preserving. |
| 2. Coordinate transfer | `PiLp.continuousLinearEquiv` and the volume-preserving `toLp`/`ofLp` maps transfer periodicity, smoothness, derivatives and integration. | No coordinate conversion is needed for group operations. Differential calculus uses the Euclidean lift. | Compiled periodicity equivalence, smoothness transfer and the derivative chain rule. This coordinate equivalence is **not an isometry** between the sup and Euclidean norms: gradient norms, balls and numerical estimates need review when ported. |
| 3. Norms, integrals and a.e. classes | Native `Lp` over cell-restricted volume works, but its representatives have arbitrary values off the cell. Translation must first periodize or pass through the bridge. | Native `Lp` over normalized Haar has the right quotient classes without extra predicates. | Compiled norm/integral transfer, cell a.e.-equality equivalence, an additive norm-preserving map of actual `Lp` classes, and periodic extension agreeing on the cell. Compiled that the constant one is not in global finite-positive-exponent Euclidean `Lp` for `d>0`. No global `MemLp` assumption belongs in a periodic norm definition. |
| 4. Translation and smoothing | Compact smooth kernel convolution of a locally integrable periodic lift is defined everywhere, smooth and periodic. Cell-to-local-integrability and approximate-identity convergence remain work. | Translation is a native `Lp` isometry; it is strongly continuous for `1≤p<∞`. The completed group Young theorem specializes directly, including its a.e. existence conjunct. | Compiled both translation properties, the actual Young specialization, and the Euclidean smoothing interface. The bridge transports the Young bound to cell norms of lifts. No copied Young proof, unjustified `L∞` translation continuity, or smoothing/convergence theorem for arbitrary group kernels is claimed. |
| 5. Integration by parts and weak derivatives | `fderiv` works directly. Periodicity cancels opposite endpoint terms along lattice directions. | `UnitAddTorus` is not a normed vector space; its group structure alone does not make `fderiv` available. Test through smooth Euclidean periodic lifts. | Compiled one-dimensional and arbitrary-dimensional **line** integration by parts with actual C1 regularity. Full d-dimensional cell integration by parts still needs coordinate Fubini. A candidate weak-derivative equation is below; no Sobolev definition was fixed. |
| 6. Fourier bridge | Euclidean cell integral of a lifted Fourier character gives the group Fourier coefficient. | Mathlib already has `mFourier`, `mFourierLp`, `mFourierBasis`, and L2 expansion/Parseval. | Compiled the actual coefficient-to-cell-integral formula and norm/representative bridges. The existing Fourier theory was inspected, not re-proved or ported. |
| 7. Cylinder and time boundaries | Restricted time volume times cell volume has the same Fubini interface. A cell choice does not create traces. | Restricted time volume times normalized Haar gives mass `ofReal T`; spatial normalization does not normalize time. | Compiled native cylinder `Lp`, Fubini, a.e. slice compatibility, finite-positive-exponent slice membership and norm-power Fubini. A null-slice counterexample proves fixed-time evaluation cannot descend from every `Lp` representative. Continuous closed-cylinder endpoint restrictions and time integration by parts pointwise in space compile. General Sobolev traces and the infinity-exponent slice-membership theorem were not proved. |

## Interfaces tested

The trial uses existing Mathlib objects rather than importing the sibling's parallel
`MemLpPer`, `eLpNormPer` and `lpNormPer` wrappers. The periodicity predicate and trial
measure/cell abbreviations are explicitly experimental. They are not placed in `Spec/`,
`Interface/`, challenges or the vault, and no public target depends on them.

The spatial measure is explicit because the Fourier module uses a local normalized
`MeasureSpace UnitAddCircle` convention. `Measure.pi (fun _ => AddCircle.haarAddCircle)`
matches that convention without relying on a new project-wide volume instance. At this pin,
product reflection invariance for Young needed an explicit local proof using
`measurePreserving_pi`; the other translation and finite-measure instances are available.

The half-open convention changes representative values on the seam but not `Lp` classes or
integrals. A half-open cell cannot itself serve as a smooth global coordinate chart. Even
periodizing an arbitrary smooth function on the cell need not produce a smooth function across
the seam. Smooth periodic tests need an explicit global periodicity/regularity condition.

The smoothing example is `κ ⋆ f` on Euclidean space: `κ` has compact support and is C∞,
while `f` is periodic and locally integrable. The proof includes existence of the convolution,
so smoothness is not an artefact of the default-zero Bochner integral. It does not choose a
normalized kernel family, prove approximation as its scale vanishes, or prove local
integrability from cell `MemLp`; the sibling contains material for those next steps.

A group convolution can instead be lifted and measured on the cell using the compiled norm
identity and Young specialization. The trial does not prove that a periodized Euclidean kernel
produces exactly the same convolution operator; that compatibility should be proved before
using both smoothing constructions interchangeably.

## Provisional weak derivative and trace shapes

For a direction `i`, write `Dᵢφ(x) = fderiv ℝ φ x (EuclideanSpace.single i 1)`.
A reasonable trial weak-derivative relation on the cell Q requires `f,g ∈ L¹(Q)` and

    ∫_Q g φ = - ∫_Q f Dᵢφ

for every smooth globally periodic real-valued test function φ. For `W¹,p`, use native
`MemLp` for the function and its derivatives, usually `p≥1`, so finite cell measure supplies
the needed L1 control. The test products are integrable because smooth periodic tests and
their derivatives are bounded on the cell closure. Integrability must be justified, rather
than treating a totalized integral or a default-zero `fderiv` as the weak equation.

With group-valued a.e. classes, replace f and g in this equation by their Euclidean lifts
along the quotient. The cell/group norm and a.e. bridges are the mechanism for independence
of representative choices. What remains is to package that independence, prove the full-cell
smooth integration-by-parts theorem, and verify that the chosen weak derivative gives the
same object under both presentations. A proof for all smooth periodic lifts to descend and
round-trip through the chosen cell was not added to this trial.

For a cylinder, slices `t ↦ [f(t,·)]` are a.e. in time. They are not evaluations of an arbitrary
`Lp` representative at a chosen t. `trialTimeSpike` is zero a.e. in space-time but equals the
constant one on any designated slice, including an interior time. It changes even the spatial
a.e. class at that time. The issue is therefore not merely exclusion of 0 and T by `(0,T)`.

For continuous representatives on `[0,T] × T^d`, initial and terminal restrictions are ordinary
continuous spatial functions, and the trial defines them. The compiled time integration by parts is pointwise in space and explicitly
retains the values at both endpoints; spatial integration of that identity still needs its
integrability hypotheses justified. For energy/weak solutions the eventual interface should
use a proved time-regular representative, for example continuity into an appropriate spatial
Banach space, or a Sobolev trace theorem. Existence, uniqueness and bounds for such a trace are
new theorems, not consequences of the product measure or the `Lp` abbreviation. Endpoint
restrictions here do not assert trace uniqueness from interior a.e. equality, especially in
the degenerate `T=0` case.

## Provenance and Mathlib search

The read-only sibling is
`<sibling folders>/stationary MFG/StationaryMFG/Periodic`.
Reviewed the requested `Basic`, `UnitCube`, `Integral`, `TestFunctions`, `Lp` and `Translation`;
also inspected `WeakDerivative` for the existing coordinate-Fubini integration-by-parts route.
No sibling file was changed, and no large proof port was needed.

- `Basic.lean:26–27`: integer-lattice periodicity; no norm dependence in the predicate.
- `UnitCube.lean:36–56`: Ico cell and normalization; Mathlib's bridge uses Ioc.
- `TestFunctions.lean:32–40`: smooth periodic tests. Preserve C∞ notation;
  `⊤ : ℕ∞ω` denotes analytic, not smooth. Our smoothing theorem uses the coercion of
  `⊤ : ℕ∞`, which denotes the smooth order in `ℕ∞ω`.
- `Lp.lean:40–61,669–715`: redundant wrappers and construction of periodic representatives.
- `Translation.lean:321–380`: buffered truncation route to periodic translation continuity.
- `WeakDerivative.lean:349–543,935–1059`: full-cell coordinate integration and product-rule route.
  Its base weak-derivative predicate does not itself require f integrable; the candidate above does.

Primary local APIs used include:

- `PiLp.volume_preserving_toLp`, `PiLp.volume_preserving_ofLp`,
  `PiLp.continuousLinearEquiv` and `MeasurePreserving.restrict_preimage_emb`.
- `UnitAddTorus.measurableEquivPiIoc`, `measurePreserving_equivPiIoc`,
  `integral_preimage`, `mFourierCoeff`, and the inspected `mFourierBasis` API in
  `Mathlib/Analysis/Fourier/AddCircleMulti.lean`.
- Native `Lp.compMeasurePreserving`, its norm/isometry results and
  `Continuous.compMeasurePreservingLp`.
- `AnalysisBase.Lp.young_convolution` from the proved production module, not its challenge.
- `HasCompactSupport.convolutionExists_left`, `contDiff_convolution_left`,
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul`.
- `integral_prod`, `Integrable.prod_right_ae`, `Measure.ae_ae_of_ae_prod`,
  `AEStronglyMeasurable.prodMk_left`, `integrable_norm_rpow_iff`.

## What would change the recommendation

A complete small Sobolev consumer is the next discriminating test: full-cell weak integration
by parts, a useful density/regularization argument, and a time trace estimate for an MFG energy
space. Prefer the periodic carrier instead if those proofs need pervasive conversions or
representative choices under a group-native `Lp` interface, while a cell-native interface keeps
the same contracts materially simpler. Direct Mathlib manifold/distribution support making
quotient derivatives equally simple would strengthen the group preference. Conversely, proof
length saved in foundational bridge construction alone is not decisive; the downstream API is.

Before a production choice, prove full-cell integration by parts and representative-independent
weak derivatives, then test the smoothing compatibility and a trace theorem. Reuse the compiled
measure/translation/Young/Fourier bridge whichever carrier the person selects. Do not start a
large Sobolev port by assuming that a cube `Lp` space already supplies periodic derivatives or
boundary traces.

## Validation and scope

- `lake build AnalysisBase.Domains.TorusTrial AnalysisBase.Domains.CylinderTrial`: PASS.
- `lake exe check_axioms AnalysisBase.Domains.TorusTrial`: PASS, 62 declarations checked.
- `lake exe check_axioms AnalysisBase.Domains.CylinderTrial`: PASS, 29 declarations checked.
- The only build warnings are the existing-style imports of Mathlib without its newer module
  declaration. No proof holes or prohibited features were introduced.
- Both Lean files meet the 100-column limit and are well below 1,000 lines.

| Allowed file | Lines |
|---|---:|
| `lean/AnalysisBase/Domains/TorusTrial.lean` | 349 |
| `lean/AnalysisBase/Domains/CylinderTrial.lean` | 186 |
| `docs/TORUS_TRIAL.md` | 170 |
| `delegated/TORUS-TRIAL/REPORT.md` | 31 |

Only the four task-authorized files are changed. No challenge, spec, bibliography, dependency,
review record or generated ledger/book file is edited; no push is performed.
