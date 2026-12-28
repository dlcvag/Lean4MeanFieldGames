# Fidelity comparison — codex

## Source reconstruction (written before opening the note or Lean)

Source read directly: `literature/books/Tran2021/chapter1-HJ.tex`.
The ambient space is finite-dimensional real Euclidean space R^n. In the general
static equation (label `Viscosity_equation_general`, lines 470–487), Ω is open,
F: Ω × R × R^n → R is continuous, and u: Ω → R is continuous.
Subsolutions require F(x,u(x),p) ≤ 0 for every x in Ω and every p in D⁺u(x);
supersolutions require ≥ 0 for every p in D⁻u(x). A solution is both.
D⁺ and D⁻ are the upper/lower first-order Fréchet differentials (lines 389–398),
with a punctured limit at x. Gradients and covectors are identified by the Euclidean
inner product. Test functions may be translated by a constant to match u(x).

At `con:H-coercive` (lines 1505–1517), H: R^n × R^n → R is
bounded and uniformly continuous on every momentum strip R^n × B(0,R), for
every R>0. Uniform coercivity means: for every real level M there is a radius
R such that for every x and p with |p| sufficiently large, H(x,p) ≥ M.
The radius may depend on M and H, never on x or p. This is a conjunction of
strip regularity/boundedness and coercivity, not merely pointwise coercivity.
C₀ = sup_x |H(x,0)| is then finite. No differentiability, convexity, or
monotonicity of H is assumed.

## Comparison after source reconstruction

Verdict: PASS

The note's three conditions and the structure body express exactly `con:H-coercive`.
The constructor `.mk` takes precisely those three proofs and no further hypothesis.
The source's BUC condition is split into boundedness and uniform continuity, without loss.
`Bornology.cobounded` in ℝⁿ means leaving every bounded set, hence ‖p‖→∞. A cobounded
exceptional set is contained in a ball, so the filter limit gives a radius for each level;
conversely a radius for each level gives the filter limit. The radius is uniform in x.
The source uses open momentum balls; using all positive radii makes open and closed
balls equivalent. The product sup metric is uniformly equivalent to the Euclidean product
metric. The note and `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean` agree.
There is no challenge for this definition.

Definition body: PASS. Carrier/type: PASS (a proposition about an arbitrary real-valued
Hamiltonian on ℝⁿ×ℝⁿ). Independence of representatives: PASS (pointwise functions, no
quotient). Characterization of the source notion: PASS in both directions as above.
Independence of arbitrary choices: PASS; no `Classical.choose` occurs in the definition.

For each fixed p, choose R=‖p‖+1. The slab image is bounded and includes H(x,p) for every
x. This proves a lower bound on the nonempty x-range, so `⨅ x, H x p` is the genuine
real infimum, never the unbounded-set fallback. The radius-1 slab likewise makes
sup_x abs(H(x,0)) finite. No differentiation, integral, or division is present.

Nonvacuity: H(x,p)=‖p‖² works in every dimension; in positive dimension H=0 fails
coercivity. At n=0 the space has one point and the cobounded filter is bottom, exactly
the harmless empty large-momentum condition acknowledged by the note. Its later phrase
that H=0 fails coercivity should be understood for n>0; this minor example caveat does
not alter its correctly stated definition. No weak target or unrecorded premise occurs.

Audited declarations:

- `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian`
- `PDEBase.HamiltonJacobi.IsCoerciveStaticHamiltonian.mk`

## Binder and hypothesis classification

Rows shared by variants apply separately to every occurrence in the listed declarations;
variant-specific rows identify their scope. Conclusion witnesses and test premises are included.
No row is classified as excess.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension | standing |
| `IsCoerciveStaticHamiltonian`: parameter `H` | source |
| Field / constructor argument `bdd_ball` | source |
| `bdd_ball`: radius `R : ℝ` | source |
| `bdd_ball`: premise `0 < R` | source |
| `bdd_ball`: bounded image of all `(x,p) ∈ univ ×ˢ ball 0 R` | source |
| Field / constructor argument `uc_ball` | source |
| `uc_ball`: radius `R : ℝ` | source |
| `uc_ball`: premise `0 < R` | source |
| `uc_ball`: uniform continuity on that whole strip | source |
| Field / constructor argument `coercive`: Tendsto of the infimum to atTop along cobounded | source |
| `coercive`: momentum `p` of the map tending to infinity | source |
| `coercive`: infimum index `x : ℝⁿ` (all spatial points) | source |

The source citation was verified against lines 1506–1511 and the registered bibliography
key `tranHamiltonJacobiEquationsTheory2021`; the file is the author's local TeX source.
The constructor is not an independent theorem smuggling in coercivity: it merely packages
the three source assumptions. No existential choice of rate or radius is fixed in the bundle.

## Mechanical warnings and scope of verification

I ran the exact `coherence.disguised_theorems` warning function used by `mfg.py coherence`
on the current production export and these requested notes only. All 39 requested declarations
were present, and the export input hash matched the current Lean inputs. It returned no warnings
for any of these declarations. I inspected the local statement closures: there is no extra
argument-free `Prop` or assumed theorem hiding in them. I did not invoke the full coherence
command, which can rebuild exports and loads other audit records. No other system's comparison
was read. This is a source/statement audit, not a new build or kernel replay.

Known traps were checked: no L∞ dual representation, weak compactness from L¹ boundedness,
or abstract vector target is asserted. The geometry is finite-dimensional Euclidean and the
functions are real-valued. No compact-support-on-a-restricted-measure assumption is substituted
for support inside an open domain. The statements have standard mathematical readings.
