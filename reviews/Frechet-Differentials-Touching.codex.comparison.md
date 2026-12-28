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

Theorem `thm:subdifferential-equiv` (lines 402–407) assumes Ω open
in R^n, f:Ω→R continuous, x in Ω, and p in R^n. It says p∈D⁺f(x) iff
there exists φ∈C¹(Ω,R) with Dφ(x)=p and f-φ having a local maximum at x;
replace D⁺/maximum by D⁻/minimum for the second assertion. No equality of
values is required, since a constant translation supplies it. A global C¹
test can be obtained by a cutoff near x without changing the derivative or
local contact. The witness may depend on f,x,p and Ω; no uniform bound or
canonical choice of φ is asserted. No C² touching function is claimed here.

## Comparison after source reconstruction

Verdict: PASS

Source versus note: Theorem 1.8 is exactly the C¹(Ω) characterization, with the
subdifferential/minimum case expressly included by the source. The note distinguishes
its additional global C¹ witnesses, and keeps f continuous on Ω and x∈Ω. Defining f
on all ℝⁿ is a representation choice: its values outside Ω do not affect its germ at x.
No normalization φ(x)=f(x) is in either statement; adding a constant supplies it if desired.

Note versus Lean: the four production signatures in `FrechetTouching.lean` match their
challenge signatures and the note's four clauses. They assert genuine iff statements
with gradient equality and local max/min, not just compatibility with some test or a
one-way lemma. Each witness is C¹ globally or on Ω, as advertised, and the derivative
is an ambient gradient at the interior point x.

Independent proof sketch for global witnesses (plan.md section 14): translate x to 0
and subtract the affine function with slope p. The positive part of the remainder is
o(‖h‖) when p is a supergradient. On a small closed ball inside Ω the continuous
remainder, extended by a smooth cutoff supported strictly inside Ω, has a nonnegative
radial majorant σ(r) tending to 0. One may take the running supremum of the positive
quotient; its continuity follows from continuity away from 0, the o(‖h‖) control at 0,
and radial rescaling of compact balls. Set ρ(r)=∫_r^{2r}σ(s)ds. Then
rσ(r)≤ρ(r)≤rσ(2r), ρ'(r)=2σ(2r)−σ(r)→0, and the radial correction is C¹ at 0
with gradient 0. Add it to the affine function to obtain a local C¹ upper test. Multiply
the test by a cutoff equal to 1 near x and supported in its construction neighborhood,
and extend by zero to obtain a global C¹ test. Its germ and gradient do not change.
A lower test follows by negating f and p. Conversely the first-order expansion of any
C¹ upper/lower touching function immediately yields the relevant differential inequality.
This construction proves the asserted strengthening without assuming differentiability of f.

The witness φ may depend on Ω,f,x,p and is neither unique nor canonical. No bound on
its norm, support, or derivative away from x is promised. Nonvacuity: f=0, p=0, φ=0,
any open Ω containing x. At n=0 the only vector p is 0 and a constant witness works.
An empty Ω gives no admissible hx. `gradient φ x` is protected by C¹ and, for domain
smoothness, by openness and hx; no default derivative establishes the equality.
No integral, supremum or division occurs in the four targets. The proof's positive
quotient at 0 can be assigned 0 because its continuous extension has limit 0; this
is not a junk value being used as a mathematical differential.

Rows 22 and 23 of `paper_registry/misprints/Tran2021.md` match the inspected source:
the proof switches f/u and the modulus quotient needs the puncture at y=x. The theorem
itself has neither defect. A compactly supported cutoff here really has support inside
the open neighborhood, not merely compact support for a restricted measure.

Audited declarations:

- `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`
- `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax`
- `PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`
- `PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin`

## Binder and hypothesis classification

Rows shared by variants apply separately to every occurrence in the listed declarations;
variant-specific rows identify their scope. Conclusion witnesses and test premises are included.
No row is classified as excess.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension | standing |
| `Ω : Set ℝⁿ` | source |
| `hΩ : IsOpen Ω` | source |
| `f : ℝⁿ → ℝ`, ambient extension | typing |
| `hf : ContinuousOn f Ω` | source |
| `x : ℝⁿ` | source |
| `hx : x ∈ Ω` | source |
| `p : ℝⁿ` | source |
| Forward-direction premise `p ∈ D⁺f(x)` / `p ∈ D⁻f(x)` | source |
| Conclusion witness `φ : ℝⁿ → ℝ` | source |
| Global variants: `ContDiff ℝ 1 φ` | ruled (plan.md section 14; proof sketch below) |
| Domain variants: `ContDiffOn ℝ 1 φ Ω` | source |
| Witness condition `gradient φ x = p` | source |
| Superdifferential witness condition `IsLocalMax (f−φ) x` | source |
| Subdifferential witness condition `IsLocalMin (f−φ) x` | source |
| Contact function argument `y` | source |

### Expanded differential definitions

| Binder or hypothesis | Classification |
|---|---|
| Differential definitions: carrier `E`, instantiated as `EuclideanSpace ℝ (Fin n)` | typing |
| Differential definitions: `[NormedAddCommGroup E]` | typing |
| Differential definitions: `[InnerProductSpace ℝ E]` | typing |
| `frechetSuperdiff` / `frechetSubdiff` and gradient predicates: function `u` | source |
| Differential definitions: base point `x` | source |
| Differential membership: vector `p` | source |
| `IsSupergradient` / `IsSubgradient`: arbitrary error `ε : ℝ` | source |
| Error premise `0 < ε` | source |
| Increment `h` eventually in `𝓝 0` | source |
| Upper inequality `u(x+h) ≤ u(x)+⟪p,h⟫+ε‖h‖` / lower inequality `u(x)+⟪p,h⟫−ε‖h‖ ≤ u(x+h)` | source |

The inspected specification is `lean/AnalysisBase/Spec/Convex/FrechetDifferentials.lean`.
Its ε-neighborhood inequalities are precisely the punctured limsup/liminf definition:
the h=0 inequality is equality, so including it introduces no zero-division convention.
The Euclidean inner product identifies derivatives with vectors. There are no structure
fields beyond the displayed predicates, no representatives, and no arbitrary chosen vector.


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
