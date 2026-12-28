# BV implementation plan for the time-dependent papers

Date: 3 November 2026. Agent: Codex. Task: `BV-PLAN`.
Baseline: `9e496eb98f9b44cf4ef76965d85c127a58fd153e`, branch `work/BV-PLAN`.
Lean `v4.35.0`; Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

This is a proposal for review, not an approved specification or a proof contribution.
The complete Lean candidates below were elaborated with `sorry` **outside the repository**.
Their supporting definitions have actual bodies, with no admitted definitions, opaque
placeholders, assumed compactness packages, or new typeclass instances. Elaboration checks
syntax and types, not mathematical truth. No production, challenge, review, or ledger was changed.

## 1. Recommendation and scope

Build the finite distributional BV foundation first: the test-field supremum, its unique
finite vector-measure representation, a.e. invariance, and lower semicontinuity. Immediately
use it for the anisotropic cylinder interface: an L1 value, an L1 spatial gradient, and a
finite signed time derivative. Develop temporal slicing and traces as the first substantial
consumer. Delay general jump-set geometry and the full Volpert theorem until an application
needs them. Retain the full vector maximum statement as a separate contract, since the
paper states it in that generality.

This keeps a common definition for both papers without making all of multidimensional
geometric measure theory a prerequisite for their first BV uses. The anisotropic class is a
subclass of ordinary space-time BV; it is not a replacement definition of BV. Its spatial
absolute continuity is additional mathematical information, and is not preserved by a bare
BV bound. Conversely, the Sobolev cylinder already in this checkout assumes an Lp time
**density**, so it excludes time jumps and cannot supply the required BV space unchanged.

Use the provisionally adopted hybrid of `plan.md` §14 and
[`TORUS_TRIAL.md`](TORUS_TRIAL.md): normalized Haar measure on `UnitAddTorus (Fin d)`,
periodic Euclidean lifts for calculus, and the half-open cell only as an integration bridge.
The later `Cylinder*.lean` files already prove much more than the trial: derivative
uniqueness, Sobolev representatives, traces and Green identities. Reuse those proofs and
prove agreement on their absolutely continuous subclass; do not infer BV traces from
ordinary evaluation of an L1 representative.

Gomes-Ricciardi also needs bounded Euclidean cylinders and **lateral** traces. The torus has
no lateral boundary. The general Euclidean definition below covers that setting; Lipschitz
trace, reflection/gluing and lateral Sobolev trace estimates remain explicit work. A scalar
BV trace is distinct from the normal trace of a rough population flux.

## 2. Definitions to submit for owner approval

All names in the code blocks are experimental. Reproduced carrier/test definitions exist
only to make the scratch files self-contained; implementation should reuse project names,
with reviewed definitions exposed through `Spec/` and proved interfaces through `Interface/`.
This task does not move or approve existing definitions.

### 2.1 Open Euclidean sets

Let `E d = EuclideanSpace ℝ (Fin d)`, let Ω be open, and let λΩ be restricted Lebesgue
measure. For a C1 vector field φ with compact support **contained in Ω**, set

\[
 V_\Omega(u)=\sup_{\|\varphi(x)\|_2\leq1}
   \int_\Omega u\,\operatorname{div}\varphi\,dx\quad\in[0,\infty].
\]

The supremum uses `ENNReal.ofReal` of each real integral. Symmetry under φ↦−φ makes
this the usual nonnegative supremum. The zero field is admissible. `MemBV Ω u` means
`Integrable u λΩ ∧ VΩ(u) < ∞`. Tests are C1, exactly as in Evans-Gariepy p166; C∞ tests
would define the same object only after a density theorem. This avoids postponing an
unmentioned equivalence. The genuine C1 hypothesis prevents default-zero `fderiv` from
creating fake weak derivatives. Compact support inside Ω, together with L1 or local L1
membership, gives genuine integrability of the test products.

`HasBVGradient Ω u D` means: u is L1, D is a finite-variation `VectorMeasure (E d) (E d)`,
`D.variation Ωᶜ = 0`, and for each scalar compactly supported C1 test φ and coordinate i,

\[
 \int_\Omega u\,\partial_i\varphi\,dx=-\left(\int\varphi\,dD\right)_i.
\]

The exact definition below includes integrability of every displayed test product and
measure pairing. D is extended by zero off Ω; this makes uniqueness on the ambient space
meaningful and forbids arbitrary boundary atoms. The representation and mass-equality
statements are the finite global version of EG §5.1 Theorem 1, not a claim that a general
local Radon derivative has finite mass on all of Ω. Use the Euclidean norm on the vector
measure. A sum of coordinate variations is an equivalent bound, not the isotropic
variation in the book.

For nonperiodic space-time use `E (d+1)`, coordinate 0 for time and `i.succ` for space.
`HasSpatialDensity Ω D g` means g∈L1(λΩ;E d) and
`(D A) i.succ = ∫_A g_i dλΩ` for every measurable A.
`AnisotropicBV Ω u` means that such D and g exist. Its time derivative is the signed
coordinate measure `μ(A) = (D A) 0`. In a spatial cylinder use
Ω = {z | 0 < z₀ < T and (z₁,…,z_d) ∈ Ωx}, with Ωx open. The existing paper's stronger
`g ∈ L^r` belongs to the paper's admissibility condition, not the BV definition.

The geometric `LipschitzBoundary` predicate in the scratch file uses actual local
orthogonal graph charts with Lipschitz functions; it assumes no trace, extension or
compactness theorem. It is an additional definition needing review. `MemBVLoc` on the whole space requires local L1 and finite variation on every relatively
compact open set. `essentialVariation f a b` is the infimum of `eVariationOn g (Ioo a b)`
over representatives g equal to f a.e. on that interval. The equality of this infimum with
the book's approximate-continuity-partition definition is a required one-dimensional bridge
in B2. `linePoint i y t` inserts t as coordinate i and y as the remaining coordinates.
These are auxiliary definitions, not substitutions for global `MemBV`.

### 2.2 Hybrid anisotropic cylinder

Write X=𝕋ᵈ, m its normalized Haar measure, Q=(0,T)×X and λ=dt|_(0,T)⊗m, with **T>0**.
`HasAnisotropicBV T u g μ` is a relation on representatives asserting:

1. u∈L1(λ), g∈L1(λ;E d), and μ is a `SignedMeasure (ℝ × X)` zero outside Q.
2. For every C1 globally periodic Euclidean test φ vanishing on both time faces,
   `∫ φ dμ = −∫_Q u ∂tφ dλ`.
3. For every such periodic C1 test, without a time-face condition, and every i,
   `∫_Q g_i φ dλ = −∫_Q u ∂iφ dλ`.

The code includes the integrability clauses. These test and derivative definitions match
`AnalysisBase.Sobolev.Cylinder`; the time-zero-face condition matches its `InteriorTime`.
Equivalence with the conventional compact-interior-time test formulation is a theorem to
prove, not a trace assumption embedded in the definition. The spatial equation has no
boundary term because of periodicity. Tests descend via the same cell section as the existing
code; periodicity makes the derivative independent of the seam choice.

Signed measures have finite total variation in Mathlib. No new measure object is needed.
Use `μ.rnDeriv λ` for the ac time density and `μ.singularPart λ` for the singular part,
with the existing Lebesgue-decomposition theorem. Use `VectorMeasure.variation` for a
common API and `SignedMeasure.totalVariation_eq_variation` when calling signed APIs.
On the locally compact second-countable carriers here the finite Borel measures have the
needed Radon regularity; do not impose a separate, unidentified “Radon” structure.

First prove representative invariance, uniqueness of g λ-a.e. and uniqueness of μ. Only
then package native L1 classes, if a bundled space is useful. A graph norm may use
`∥u∥₁ + ∥g∥₁ + |μ|(Q)`; call this an anisotropic BV norm. For an isotropic cylinder norm,
assemble the vector `(μ,gλ)` with an explicitly Euclidean value norm. The native norm of
`ℝ × E d` is a maximum norm and must not silently replace the Euclidean space-time norm.

### 2.3 Traces and slicing

`HasTimeTraces T u a b` includes T>0, L1 membership of u,a,b and the two limits

\[
 \lim_{\epsilon\downarrow0}\frac1\epsilon
 \int_0^\epsilon\!\int_X|u(t,x)-a(x)|\,dm\,dt=0,\qquad
 \lim_{\epsilon\downarrow0}\frac1\epsilon
 \int_{T-\epsilon}^T\!\int_X|u(t,x)-b(x)|\,dm\,dt=0.
\]

This defines traces by the interior a.e. class, not by stored face values. Uniqueness is up
to spatial a.e. equality; the eventual operators take values in native spatial L1. Existence,
linearity, bounds, agreement with continuous/Sobolev representatives, order, and compatibility
with max are proof obligations. Strong one-sided slice limits belong to a suitably chosen
BV representative, not every original representative.

`HasIntervalDerivative T f ν` is the one-dimensional distributional equation on (0,T),
with an L1 function, a signed measure zero off (0,T), and compactly supported C1 tests.
The cylinder slicing target produces a **jointly Borel** representative and measurable
signed slice derivatives, reconstructs μ on rectangles, and identifies total variation with
the integral of slice variations. It does not assume that disintegration as a hypothesis.
It permits constant extension of the representative outside [0,T], so its slices can have
`BoundedVariationOn … univ` without adding endpoint atoms to ν.

### 2.4 Behaviour checks required before approval

These are mathematical checks of the proposed meanings; they are not claimed as proved Lean
examples. Each should become small formal behaviour evidence when definitions are proposed.

| Check | Expected behaviour and defect it would catch |
|---|---|
| u=0; Ω empty | Zero variation and zero derivative; legitimate nonvacuous base witnesses. |
| Smooth u on a bounded domain with integrable gradient | D=(∇u)λΩ and VΩ(u)=∫Ω‖∇u‖₂. No boundary derivative is added for an interior BV definition. |
| u≡1 on a bounded interval | Variation is zero. Compactly supported approximants generally add boundary variation, so strict approximation cannot require zero boundary trace. |
| u≡1 on ℝᵈ, d>0 | Local BV and zero local derivative, but not global `MemBV`, because u is not L1. |
| Change u on a λ-null set | BV, derivatives and traces are unchanged. Pointwise variation of a chosen representative may change. |
| u(t,x)=t on the torus cylinder | g=0, μ=λ, traces 0 and T, and λ(Q)=T, with no time normalization. |
| u=1_{t>c}, 0<c<T | g=0 and μ=δ_c⊗m; traces 0,1. A Sobolev L1 time density cannot represent this example. |
| Change u only at t=0,T, or one interior time | Same interior class and traces; raw evaluation is not the trace operation. |
| Add a measure on ∂Q or Ωᶜ | Rejected by zero-outside variation; otherwise derivative uniqueness would fail. |
| A periodic spatial constant, or a smooth periodic function crossing a cell seam | No spatial boundary/seam measure. |
| Smooth approximations to a spatial step | Uniform BV and L1-gradient bounds can converge to a spatially singular derivative. Anisotropic closure needs extra gradient compactness. |
| Terminal-strip ramps with trace 1, shrinking support | Bulk L1 convergence to 0 and interior weak-* derivative convergence do not imply terminal-trace convergence. |
| u jumps 0→2 and v≡1 | max(u,v) jumps 1→2; its derivative coefficient is 1/2 at the atom. A {0,1} coefficient is valid only Lebesgue-a.e., not derivative-measure-a.e. |
| T≤0 | The cylinder measure degenerates; `HasAnisotropicBV` and `HasTimeTraces` explicitly exclude this case. |
| General bounded open Ω with tiny disconnected components | A full BV bound need not give global L1 compactness without appropriate boundary geometry; constants can concentrate on components. |

## 3. Statement register and source correspondence

All targets listed as compiled appear with their complete definitions in §7. “Adapted”
means a proposed consequence or strengthening requiring its own proof and fidelity review;
it is not advertised as an exact restatement of a book theorem.

| Lean target | Readable statement | Reference and scope |
|---|---|---|
| `BVPlan.memBV_iff_gradient` | Global BV iff a finite distributional vector derivative exists. | EG §5.1 Thm 1, p167, finite global specialization of the local polar-measure theorem. |
| `BVPlan.gradient_unique_mass` | The ambient zero-extended derivative is unique and its total mass equals the supremum. | EG §5.1, pp167–171; representation API. |
| `BVPlan.variation_lowerSemicontinuous` | If BV functions converge locally in L1 to a locally integrable function, its variation is at most the liminf. | EG §5.2 Thm 1, p172. No global L1 or finite-liminf conclusion is silently assumed. |
| `BVPlan.smooth_strict_approximation` | Every BV function has smooth-on-Ω BV approximants converging in L1 and in total variation mass. | EG §5.2 Thm 2, p172. Not convergence of the variation norm of the difference. |
| `BVPlan.compactness` | On bounded open Lipschitz Ω, a uniform full BV bound has an L1-convergent subsequence with BV limit. | EG §5.2 Thm 4, p176. No trace convergence. |
| `CylinderPlan.time_trace` | Both time traces exist in L1, with sum of norms ≤(2/T)∥u∥₁+2|μ|(Q). | Adapted from EG §5.3 Thms 1–2, pp177,181, using flat time faces; GU `gap:bv-trace-green`. The explicit bound is a derived convenient bound. |
| `CylinderPlan.time_trace_unique` | Two pairs of averaged traces agree spatially a.e. | Companion to the preceding characterization. |
| `CylinderPlan.time_green` | `∫u φ_t dλ + ∫φ dμ = ∫b φ(T) dm − ∫a φ(0) dm`. | Time-face adaptation of EG §5.3 Thm 1, p177; GU `green-limit-argument`. Full signed μ, with the indicated signs. |
| `BVPlan.bvLoc_iff_integrated_slices` | Local BV on the whole space iff every coordinate section has finite integrated essential variation on every compact transverse set and bounded interval. | EG §5.10 Thm 2, p220, with the equivalent infimum-over-representatives definition and a.e. measurability explicit; the definition bridge is in B2. |
| `CylinderPlan.time_slicing` | A Borel representative has a.e. scalar BV time sections whose signed derivatives reconstruct μ and its total variation. | Proof route inspired by EG §5.10 Thms 1–2, pp217,220. Reconstruction and variation identity are additional adapted targets, not the literal statement on p220. |
| `BVPlan.maximum_chain` | The full derivative of max is h Du+(1−h)Dv with one Borel h∈[0,1], binary Lebesgue-a.e. | GU `cor:bv-chain`, with explicitly marked additional bulk selector clauses; paper cites `AFP2000` §3. |
| `CylinderPlan.max_chain` | The same coefficient simultaneously selects the spatial gradient and weights the signed time derivative. | Anisotropic adaptation of GU `cor:bv-chain`; required by `max-of-subsolutions`. At equality the a.e. selector is fixed to 0, using locality. |
| `CylinderPlan.max_time_traces` | The maximum has the maximum of the two initial and terminal traces. | GU trace-order uses at `max-of-subsolutions`; follows from the L1 trace characterization and Lipschitz continuity of max. |

The trace theorem in the book concerns the **whole Lipschitz boundary**, with Hausdorff
surface measure and its outer normal. The time-face theorem here is a concrete consumer,
not a substitute for the lateral trace theorem needed by GR. Likewise the generic maximum
contract remains separate from the cheaper anisotropic proof route.

## 4. Work order in batches of two to six results

These are proposed result batches, not newly created tasks or authorization to start proofs.
Each definition needs an agent audit and the owner's approval before proofs use it, as in
`plan.md` §7. Foundation statements then follow the normal challenge/audit process. Keep
all public definitions and results in the mirrored `AnalysisBase/BoundedVariation` chapter;
measure adapters can use `GeometricMeasure`, and existing cylinder bridges remain in their
current modules. Paper-specific admissibility, defects and terminal corrections belong in
the relevant paper layer.

| Batch | Results (each semicolon separates one result) | Dependencies | First consumers |
|---|---|---|---|
| B0: finite derivative interface (4) | Supremum/measure equivalence; uniqueness and mass equality; a.e. invariance; ac/singular time decomposition adapters. | Approved definitions; Mathlib vector measure/Radon–Nikodym. | Both papers' BV notation and admissibility. |
| B1: variation and density (3) | Lower semicontinuity; smooth strict approximation; variation equals integrated gradient for smooth functions. | B0. | General limit/recovery infrastructure; EG coverage ranks 4–5. |
| B2: sectional bridge (4) | One-dimensional distributional BV equals an a.e. class with a normalized BV representative; a.e. spatial W1,1 sections; jointly measurable temporal slicing with derivative reconstruction; equality of integrated sectional variation and time variation. | B0; Fubini, scalar BV/Stieltjes APIs. | Time traces and the cheaper anisotropic route. |
| B3: time boundary (5) | Existence and bound for traces; uniqueness and linearity; temporal Green formula; order and max compatibility; agreement with current Sobolev traces. | B2. | GU `weak.exists`, `weak.is.strong`; GR initial/terminal boundary actions. |
| B4: cylinder compactness (5) | Spatial translation estimate from g; time translation estimate from |μ|; L1 subsequence compactness on the finite periodic cylinder; identification of weak-* derivative limits; anisotropic closure under a separately weak Lp (p>1) or uniformly integrable weak-L1 gradient limit. | B0, B2; translation compactness theorem. | GU `step:compactness` → `weak.exists`; periodic infrastructure. |
| B5: Euclidean boundary foundation (4) | Lipschitz scalar BV trace and Green formula; extension/gluing with the boundary jump measure; bounded-Lipschitz global BV compactness; temporal-face identification with sectional traces. | B0–B3; explicit charts/surface geometry. | GR bounded-domain compactness and recovery; EG coverage ranks 6,8. |
| B6: adapted recovery (5) | Convolution commutes with distributional derivatives; terminal extension adds the exact jump atom; one-sided anisotropic approximation with strong spatial-gradient convergence in the required exponent; initial-trace L1 convergence; terminal correction preserving the needed estimates. | B1, B3; B5 for nonperiodic spatial extension. | GU `lem:trace-approx` → `weak.is.strong`; GR `lem:regularization` → `thm:duality`. |
| B7: maximum calculus (4) | Scalar absolute-value chain rule; common-coefficient full-vector maximum rule; locality of ac derivatives; smooth multiplier product rule. | B0, B2; general jump/chain theory only for the full general contract. | GU `maximal-u-exists` I; GR `u:max-subsolution`, `uniq_var3`. |
| B8: GR lateral recovery (4) | C2-collar reflection/gluing; coordinate reflection for rectangles; strong L1 lateral trace convergence from strong L1_t W1,1_x convergence; weak continuity of the weighted lateral functional in the paper's stated Sobolev space. | B5–B6; Sobolev trace theory and admissible boundary weight estimates. | GR `thm:duality`, `pro:ex_relax`, rectangular alternatives. |

B1 and B2 can proceed in parallel after B0. B4 and B5 are independent after their stated
prerequisites. B7 is not a prerequisite of weak existence or weak/strong equivalence.
A useful early proof milestone is B0+B2+B3 on the hybrid cylinder, before attempting all
of B5. Do not postpone the Euclidean/lateral branch indefinitely: it is essential for GR.

Paper milestones, with the limits of these dependencies made explicit:

- **GU `prop:regularized-solutions`, then `lem:strong-epsi`:** no BV needed; retain the
  graph's earlier monotone/Sobolev work order.
- **GU `weak.exists`:** B0, B3, B4 plus the paper's separate gradient weak compactness,
  convex lower semicontinuity and endpoint-defect argument. Bounded BV supplies no exact
  endpoint passage by itself.
- **GU `weak.is.strong`:** B0, B3, B6 and its measure/PDE arguments; neither BV compactness
  nor the maximum rule is needed for this implication from an arbitrary VI solution.
- **GU `maximal-u-exists`, item I:** B3, B7 plus increasing-limit stability, a finite
  essential envelope and the paper's fixed-density estimates. `strong.exists` also uses
  the prior existence/equivalence assumptions; the BV batches alone do not prove it.
- **GR `duality`:** precedes multidimensional BV recovery. **`thm:duality`** needs B5,
  B6, B8 and the paper's convex duality assumptions. **`pro:ex_relax`** needs B3, B5,
  gradient weak compactness and weak continuity of lateral action. **`teo:ex_mfg`** still
  needs the terminal-trace issue below resolved and rough flux normal-trace theory.
- **GR `uniq_var3` and the main theorems:** add B7 and localized slice/product compactness;
  a common source majorant for two regularizations is a distinct paper obligation.

## 5. Slicing route and recommendation

The pinned Mathlib is more helpful than “one-dimensional `BoundedVariationOn`” alone
suggests. It also has its Stieltjes vector measure, finite variation and one-sided
integration-by-parts formulas. Use that machinery, but first bridge from distributional
classes to representatives. EG §5.10 Thm 1 identifies distributional variation with
**essential** variation; arbitrary changes at individual times can increase pointwise
variation or destroy pointwise BV without changing the distributional class.

To use slicing as the main anisotropic proof route, one must prove all of the following:

1. Fubini-compatible spatial W1,1 sections and scalar time BV sections, starting from the
   distributional equations. A countable determining family of tests is needed to obtain
   one exceptional null set, not a different null set for every uncountable test.
2. Joint measurable representatives and signed derivative kernels. Pointwise existence
   of a slice representative does not supply a measurable choice. Prove both signed
   rectangle reconstruction and the variation identity, not just an upper bound.
3. Interior one-sided limits, their integrated L1 trace bounds and uniqueness, and
   integration by parts after spatial integration. These steps give trace order as well.
4. Spatial and temporal translation estimates followed by L1 compactness. This requires
   a real compactness theorem; scalar Helly selection at each x gives no common subsequence
   by itself. Boundary extension/tightness is required where the geometry demands it.
5. One-dimensional max calculus with a measurable jump coefficient, plus spatial Sobolev
   max/locality. The same coefficient must work for the full ac pair and the signed time
   measure. Prove the singular time measure lives over a space-time null set before
   modifying the coefficient there without affecting the spatial density.
6. For GR, lateral Sobolev traces, reflection/gluing and the trace continuity used in its
   action. Temporal slicing does not remove the spatial boundary problem.

Recommend this route for B2–B4 and for an early anisotropic maximum theorem. It avoids
building general multidimensional jump-set rectifiability solely for the time-dependent
applications. It does **not** justify asserting GU's full arbitrary-domain maximum
corollary from scalar time slicing alone; that separate contract is kept in §7. If joint
measurable reconstruction becomes more costly than the finite-dimensional distributional
representation proof, use the latter to obtain slicing as a theorem and retain the same
public definitions. This is a proof-engineering decision, not a choice between incompatible
mathematical meanings of BV.

## 6. Source qualifications and reuse evidence

The source observations below describe the scope of individual statements or inferences,
not a refutation of a paper theorem. No refutation record is warranted by this planning task.

- **Notation:** GU explicitly changes `D` to the full space-time derivative in its chain
  section (`main.tex:1370–1371`). Elsewhere `Du` denotes the ac spatial derivative. Keep
  these as different typed objects in Lean.
- **Maximum:** GU itself notes that the fractional coefficient set can be charged by
  derivative measures (`1403–1439`). The compiler cannot catch replacing this by an
  indicator everywhere. The generic candidate adds the valid bulk selector clauses;
  label this strengthening during fidelity review instead of calling it a literal copy.
- **Traces in limits:** GU explicitly tracks both initial and terminal defects
  (`2063–2097`). GR `cor:strong_grad` (`2028–2036`) uses interior derivative convergence
  with a boundary-touching test to claim an exact terminal value. The terminal-strip
  example shows that inference alone is insufficient. An additional optimality or
  no-concentration argument may repair it; this is not a counterexample under all the
  minimizing hypotheses.
- **Spatial absolute continuity:** GU `2047–2059` and GR `1935–1993` also extract weak
  gradient limits. Omitting that part of a “BV compactness” interface would lose an
  essential hypothesis.
- **Recovery:** EG strict smooth approximation neither preserves a prescribed terminal
  value nor provides the strong gradient-exponent and trace estimates in GU
  `lem:trace-approx` (`2291–2364`) or GR `lem:regularization` (`1352–1415`). The extension
  derivative is `μ + (uT−Tr_T u) m⊗δ_T`, with the product ordered according to the carrier;
  on `(t,x)` this is `μ + δ_T⊗((uT−Tr_T u)m)`. Its sign is fixed by that formula.
- **Lateral passage:** GR `eq:convJ` (`1776–1783`) uses strong `L1_t W1,1_x` convergence,
  not bare bulk L1. Its weak lateral-functional passage has its own exponent/weight
  hypotheses. Neither follows from the time trace theorem alone.
- **Book slicing:** EG p220 is a local whole-space characterization by integrated
  essential sectional variation, for every coordinate and compact transverse set. The
  cylinder disintegration target adds conclusions. EG p176 explicitly uses a bounded
  Lipschitz domain for global compactness.
- **Further GU envelope work:** `lub-lemma` needs a finite-valued-envelope qualification
  if stated for arbitrary families (constants n have no finite real supremum). The
  application has additional finiteness bounds; keep that issue with its paper task.

No inspected source text asked this agent to act outside the delegated task. Existing
instructions for other tasks and source mathematical arguments were treated as data.

### Verified local APIs

Paths below are relative to `.lake/packages/mathlib/Mathlib/`, at the pin stated above.

| Existing API | Location and intended reuse |
|---|---|
| `VectorMeasure`, `SignedMeasure` | `MeasureTheory/VectorMeasure/Defs.lean:50,63`; native derivative carriers. |
| `VectorMeasure.variation` | `MeasureTheory/VectorMeasure/Variation/Defs.lean:51`; Euclidean norm variation. |
| `VectorMeasure.Integrable`, `integral`, `∫ᵛ … ∂•μ` | `MeasureTheory/VectorMeasure/Integral.lean:229,250`; real test against vector/signed derivative. |
| `SignedMeasure.totalVariation_eq_variation` | `MeasureTheory/VectorMeasure/Variation/SignedMeasure.lean:64`; bridge signed and vector APIs. |
| `SignedMeasure.rnDeriv`, `singularPart` | `MeasureTheory/VectorMeasure/Decomposition/Lebesgue.lean`; ac/singular split with integrability and mutual singularity. |
| `SignedMeasure.withDensityᵥ_rnDeriv_eq` | `MeasureTheory/VectorMeasure/Decomposition/RadonNikodym.lean:29`; when absolute continuity is known. |
| `VectorMeasure.withDensity` | `MeasureTheory/VectorMeasure/WithDensityVec.lean:42`; bounded coefficient times derivative measure. |
| `Measure.variation_withDensityᵥ` | Same file, line 366; identify variation of ac derivatives. |
| `BoundedVariationOn.vectorMeasure` | `MeasureTheory/VectorMeasure/BoundedVariation.lean:118`; representative-to-Stieltjes bridge. |
| BV vector-measure interval variation / finite variation | Same file, lines 343–382. |
| BV one-sided integration by parts | `MeasureTheory/VectorMeasure/IntegrationByParts.lean:290–353`; scalar sectional proof engine. |
| Lipschitz composition of pointwise BV | `Topology/EMetricSpace/BoundedVariation.lean:1196`; membership only, not the measure chain identity. |
| Smooth Lp density | `Analysis/Normed/Lp/SmoothApprox.lean:102`; useful input, not strict BV density. |

`IsFiniteMeasure μ.totalVariation` is synthesized automatically (`Decomposition/Jordan.lean:463`).
At this pin `IsFiniteMeasure μ.variation` does not synthesize directly; rewrite with
`totalVariation_eq_variation` to install a local instance. This is a typeclass issue, not an
extra finiteness assumption on signed measures.

Project reuse, verified against the current checkout:

- `Cylinder.lean`: measure/Fubini (30–56), C1 tests and weak equations (64–162), test
  separation and derivative uniqueness (574–771).
- `CylinderRepresentative.lean`: Lp time-density representatives and temporal Green
  formula (336–477). These proofs do not cover singular time derivatives unchanged.
- `CylinderTraceTheorem.lean`: bounded Sobolev traces (145–203), agreement with C1 data
  (266–310), and Sobolev Green formula (501–582).
- `Domains/TorusSmoothing.lean` and the graph's read-only sibling mollifier references:
  reuse periodic approximate identities and one-sided convolution where their actual
  integrability assumptions match. Their existence does not prove BV trace recovery.

### Source provenance

Read the two dependency graphs, `docs/BOOK_COVERAGE.md` ranks 3–8, `docs/TORUS_TRIAL.md`,
the current cylinder modules, and the following local sources:

- Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (1992), existing
  bibliography key `evansgariepy`: scanned
  `literature/books/foundations/EvansGariepy1992.pdf`.
  Pages were rendered and visually inspected. Book p166/167/172/176/177/181/217/220 are
  PDF pages 171/172/177/181/182/186/222/225 (one-based).
- Gomes–Üçer, local `literature/papers/GomesUcer2026/main.tex` under the same source root;
  references above use source labels and line numbers, not an assumed published numbering.
- Gomes–Ricciardi, local `literature/papers/GomesRicciardi2026/final_version.tex` under the
  same root; source labels and line numbers as above.
- The GU paper cites the existing key `AFP2000` for BV chain theory. The AFP book itself
  was not independently inspected in this task; the maximum target is sourced to the
  supplied paper and explicitly awaits fidelity review. No bibliography keys were added.

## 7. Complete compiled Lean candidates

The two blocks are **separate files**: each begins with `import Mathlib`. They use only
Mathlib and the definitions shown; no unbuilt project modules or hidden hypotheses are
needed. Every theorem body is deliberately `sorry`, solely for the requested planning test.
Do not copy those bodies into production. The smooth order is explicitly
`(↑(⊤ : ℕ∞) : WithTop ℕ∞)`; bare `⊤` would denote the stronger analytic order at this pin.

### 7.1 General Euclidean BV, maximum and local slicing

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! Experimental BV planning statements; theorem bodies are intentionally admitted. -/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace BVPlan

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def coordDeriv {d : ℕ} (f : E d → ℝ) (i : Fin d) (x : E d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

noncomputable def div {d : ℕ} (φ : E d → E d) (x : E d) : ℝ :=
  ∑ i, coordDeriv (fun y => φ y i) i x

structure ScalarTest (d : ℕ) (Ω : Set (E d)) where
  val : E d → ℝ
  regular : ContDiff ℝ 1 val
  compact : HasCompactSupport val
  inside : tsupport val ⊆ Ω

structure UnitField (d : ℕ) (Ω : Set (E d)) where
  val : E d → E d
  regular : ContDiff ℝ 1 val
  compact : HasCompactSupport val
  inside : tsupport val ⊆ Ω
  bound : ∀ x, ‖val x‖ ≤ 1

noncomputable def variation {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : ℝ≥0∞ :=
  ⨆ φ : UnitField d Ω, ENNReal.ofReal (∫ x in Ω, u x * div φ.val x)

def MemBV {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ) : Prop :=
  Integrable u (volume.restrict Ω) ∧ variation Ω u < ⊤

def HasBVGradient {d : ℕ} (Ω : Set (E d)) (u : E d → ℝ)
    (D : VectorMeasure (E d) (E d)) : Prop :=
  Integrable u (volume.restrict Ω) ∧ D.variation univ < ⊤ ∧
    D.variation Ωᶜ = 0 ∧ ∀ φ : ScalarTest d Ω,
      D.Integrable φ.val ∧ ∀ i : Fin d,
        Integrable (fun x => u x * coordDeriv φ.val i x) (volume.restrict Ω) ∧
        (∫ x in Ω, u x * coordDeriv φ.val i x) = -(∫ᵛ x, φ.val x ∂•D) i

def L1LocConverges {d : ℕ} (Ω : Set (E d))
    (u : ℕ → E d → ℝ) (v : E d → ℝ) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
    Tendsto (fun n => eLpNorm (u n - v) 1 (volume.restrict K)) atTop (𝓝 0)

-- A geometric chart definition, not a compactness or extension axiom.
def LipschitzBoundary {d : ℕ} (Ω : Set (E d)) : Prop :=
  ∀ x ∈ frontier Ω,
    ∃ (r : ℝ) (i : Fin d) (R : E d ≃ₗᵢ[ℝ] E d)
      (g : E d → ℝ) (L : ℝ≥0),
      0 < r ∧ LipschitzWith L g ∧ g 0 = 0 ∧
      (∀ (y : E d) (s : ℝ), g (y + s • EuclideanSpace.single i 1) = g y) ∧
      ∀ y ∈ Metric.ball x r, (y ∈ Ω ↔ g (R (y - x)) < R (y - x) i)

/-- Coordinate zero is time; the remaining coordinates have an L1 density. -/
def HasSpatialDensity {d : ℕ} (Ω : Set (E (d + 1)))
    (D : VectorMeasure (E (d + 1)) (E (d + 1))) (g : E (d + 1) → E d) : Prop :=
  Integrable g (volume.restrict Ω) ∧
    ∀ A : Set (E (d + 1)), MeasurableSet A → ∀ i : Fin d,
      D A i.succ = ∫ x in A, g x i ∂volume.restrict Ω

def AnisotropicBV {d : ℕ} (Ω : Set (E (d + 1))) (u : E (d + 1) → ℝ) : Prop :=
  ∃ (D : VectorMeasure (E (d + 1)) (E (d + 1))) (g : E (d + 1) → E d),
    HasBVGradient Ω u D ∧ HasSpatialDensity Ω D g

/-- The finite, global version of EG 5.1 Theorem 1. -/
theorem memBV_iff_gradient {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (u : E d → ℝ) :
    MemBV Ω u ↔ ∃ D : VectorMeasure (E d) (E d), HasBVGradient Ω u D := by
  sorry

/-- The representing measure is unique and its mass is the variational supremum. -/
theorem gradient_unique_mass {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} {D D' : VectorMeasure (E d) (E d)}
    (hD : HasBVGradient Ω u D) (hD' : HasBVGradient Ω u D') :
    D = D' ∧ D.variation univ = variation Ω u := by
  sorry

/-- EG 5.2 Theorem 1, with its L1-local convergence hypothesis. -/
theorem variation_lowerSemicontinuous {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : ℕ → E d → ℝ} {v : E d → ℝ}
    (hu : ∀ n, MemBV Ω (u n)) (hv : LocallyIntegrableOn v Ω)
    (hconv : L1LocConverges Ω u v) :
    variation Ω v ≤ Filter.liminf (fun n => variation Ω (u n)) atTop := by
  sorry

/-- EG 5.2 Theorem 2: strict approximation, with no boundary condition. -/
theorem smooth_strict_approximation {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : MemBV Ω u) :
    ∃ v : ℕ → E d → ℝ,
      (∀ n, MemBV Ω (v n) ∧ ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (v n) Ω) ∧
      Tendsto (fun n => eLpNorm (v n - u) 1 (volume.restrict Ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => variation Ω (v n)) atTop (𝓝 (variation Ω u)) := by
  sorry

/-- EG 5.2 Theorem 4: a uniform full BV bound gives global L1 compactness. -/
theorem compactness {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (hbounded : Bornology.IsBounded Ω) (hboundary : LipschitzBoundary Ω)
    {u : ℕ → E d → ℝ} (hu : ∀ n, MemBV Ω (u n))
    (hbound : ∃ C : ℝ≥0, ∀ n,
      eLpNorm (u n) 1 (volume.restrict Ω) + variation Ω (u n) ≤ (C : ℝ≥0∞)) :
    ∃ (v : E d → ℝ) (s : ℕ → ℕ), StrictMono s ∧ MemBV Ω v ∧
      Tendsto (fun n => eLpNorm (u (s n) - v) 1 (volume.restrict Ω)) atTop (𝓝 0) := by
  sorry


/-- GU `cor:bv-chain`: a single Borel weight for the full vector derivative.
The coefficient may be fractional on a derivative-charged Lebesgue null jump set. -/
theorem maximum_chain {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u v : E d → ℝ} {Du Dv : VectorMeasure (E d) (E d)}
    (hu : HasBVGradient Ω u Du) (hv : HasBVGradient Ω v Dv) :
    ∃ (Dw : VectorMeasure (E d) (E d)) (h : E d → ℝ),
      HasBVGradient Ω (fun x => max (u x) (v x)) Dw ∧
      Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict Ω, h x = 0 ∨ h x = 1) ∧
      (∀ᵐ x ∂volume.restrict Ω,
        (v x < u x → h x = 1) ∧ (u x < v x → h x = 0)) ∧
      Du.Integrable h ∧ Dv.Integrable (fun x => 1 - h x) ∧
      ∀ A : Set (E d), MeasurableSet A →
        Dw A = (∫ᵛ x in A, h x ∂•Du) + (∫ᵛ x in A, (1 - h x) ∂•Dv) := by
  sorry

/-- Representative-independent one-dimensional variation on an open interval. -/
noncomputable def essentialVariation (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨅ g : ℝ → ℝ, ⨅ (_ : g =ᵐ[volume.restrict (Ioo a b)] f),
    eVariationOn g (Ioo a b)

/-- Insert the line parameter at coordinate i; all other coordinates form y. -/
def linePoint {d : ℕ} (i : Fin (d + 1)) (y : E d) (t : ℝ) : E (d + 1) :=
  WithLp.toLp 2 (Fin.insertNth i t (fun j => y j))

/-- Local BV on the whole Euclidean space, without a finite global mass demand. -/
def MemBVLoc {d : ℕ} (u : E d → ℝ) : Prop :=
  LocallyIntegrableOn u univ ∧
    ∀ V : Set (E d), IsOpen V → IsCompact (closure V) → variation V u < ⊤

/-- EG 5.10 Theorem 2, with essential variation and its measurability explicit. -/
theorem bvLoc_iff_integrated_slices {d : ℕ} {u : E (d + 1) → ℝ}
    (hu : LocallyIntegrableOn u univ) :
    MemBVLoc u ↔
      ∀ (i : Fin (d + 1)) (a b : ℝ), a < b →
        AEMeasurable
          (fun y : E d => essentialVariation (fun t => u (linePoint i y t)) a b)
          volume ∧
        ∀ K : Set (E d), IsCompact K →
          (∫⁻ y in K, essentialVariation (fun t => u (linePoint i y t)) a b) < ⊤ := by
  sorry

end BVPlan
```

### 7.2 Hybrid anisotropic cylinder, time traces and sectional reconstruction

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib

/-! Experimental BV planning statements; theorem bodies are intentionally admitted. -/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace CylinderPlan
noncomputable section

abbrev Space (d : ℕ) := UnitAddTorus (Fin d)
abbrev Euclid (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Cylinder (d : ℕ) := ℝ × Space d

abbrev torusMeasure (d : ℕ) : Measure (Space d) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

def cylinderMeasure (d : ℕ) (T : ℝ) : Measure (Cylinder d) :=
  (volume.restrict (Ioo 0 T)).prod (torusMeasure d)

def openCylinder (d : ℕ) (T : ℝ) : Set (Cylinder d) :=
  Ioo 0 T ×ˢ univ

def torusSection (d : ℕ) (x : Space d) : Euclid d :=
  WithLp.toLp 2 (UnitAddTorus.measurableEquivPiIoc (0 : Fin d → ℝ) x).val

def IsPeriodic {d : ℕ} (f : Euclid d → ℝ) : Prop :=
  ∀ (k : Fin d → ℤ) x, f (x + WithLp.toLp 2 (fun i => (k i : ℝ))) = f x

structure C1PeriodicTest (d : ℕ) where
  toFun : ℝ × Euclid d → ℝ
  contDiff : ContDiff ℝ 1 toFun
  periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))

def testValue {d : ℕ} (φ : C1PeriodicTest d) (z : Cylinder d) : ℝ :=
  φ.toFun (z.1, torusSection d z.2)

def timeDeriv {d : ℕ} (φ : C1PeriodicTest d) (z : Cylinder d) : ℝ :=
  fderiv ℝ φ.toFun (z.1, torusSection d z.2) (1, 0)

def spaceDeriv {d : ℕ} (φ : C1PeriodicTest d) (i : Fin d) (z : Cylinder d) : ℝ :=
  fderiv ℝ φ.toFun (z.1, torusSection d z.2) (0, EuclideanSpace.single i 1)

def InteriorTime {d : ℕ} (T : ℝ) (φ : C1PeriodicTest d) : Prop :=
  (∀ x, φ.toFun (0, x) = 0) ∧ (∀ x, φ.toFun (T, x) = 0)

/-- A relation on representatives, with the derivative zero off the open cylinder. -/
def HasAnisotropicBV {d : ℕ} (T : ℝ) (u : Cylinder d → ℝ)
    (g : Cylinder d → Euclid d) (μ : SignedMeasure (Cylinder d)) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable g (cylinderMeasure d T) ∧
    μ.variation (openCylinder d T)ᶜ = 0 ∧
    (∀ φ : C1PeriodicTest d, InteriorTime T φ →
      μ.Integrable (testValue φ) ∧
      Integrable (fun z => u z * timeDeriv φ z) (cylinderMeasure d T) ∧
      (∫ᵛ z, testValue φ z ∂•μ) =
        -(∫ z, u z * timeDeriv φ z ∂cylinderMeasure d T)) ∧
    (∀ (i : Fin d) (φ : C1PeriodicTest d),
      Integrable (fun z => g z i * testValue φ z) (cylinderMeasure d T) ∧
      Integrable (fun z => u z * spaceDeriv φ i z) (cylinderMeasure d T) ∧
      (∫ z, g z i * testValue φ z ∂cylinderMeasure d T) =
        -(∫ z, u z * spaceDeriv φ i z ∂cylinderMeasure d T))

/-- Boundary values are averaged interior L1 limits, independent of all raw face values. -/
def HasTimeTraces {d : ℕ} (T : ℝ) (u : Cylinder d → ℝ) (a b : Space d → ℝ) : Prop :=
  0 < T ∧ Integrable u (cylinderMeasure d T) ∧
    Integrable a (torusMeasure d) ∧ Integrable b (torusMeasure d) ∧
    Tendsto (fun ε : ℝ => ε⁻¹ *
      ∫ t in Ioo 0 ε, ∫ x, |u (t, x) - a x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε : ℝ => ε⁻¹ *
      ∫ t in Ioo (T - ε) T, ∫ x, |u (t, x) - b x| ∂torusMeasure d)
      (𝓝[>] 0) (𝓝 0)

/-- Time traces exist with the standard BV norm bound. -/
theorem time_trace {d : ℕ} {T : ℝ} {u : Cylinder d → ℝ}
    {g : Cylinder d → Euclid d} {μ : SignedMeasure (Cylinder d)}
    (hu : HasAnisotropicBV T u g μ) :
    ∃ a b : Space d → ℝ, HasTimeTraces T u a b ∧
      (∫ x, |a x| ∂torusMeasure d) + (∫ x, |b x| ∂torusMeasure d) ≤
        (2 / T) * (∫ z, |u z| ∂cylinderMeasure d T) +
          2 * (μ.variation univ).toReal := by
  sorry

/-- Averaged interior traces are unique up to spatial almost-everywhere equality. -/
theorem time_trace_unique {d : ℕ} {T : ℝ} {u : Cylinder d → ℝ}
    {a b a' b' : Space d → ℝ} (hab : HasTimeTraces T u a b)
    (hab' : HasTimeTraces T u a' b') :
    a =ᵐ[torusMeasure d] a' ∧ b =ᵐ[torusMeasure d] b' := by
  sorry

/-- Taking the maximum commutes with both interior traces. -/
theorem max_time_traces {d : ℕ} {T : ℝ} {u v : Cylinder d → ℝ}
    {a b c e : Space d → ℝ} (hu : HasTimeTraces T u a b)
    (hv : HasTimeTraces T v c e) :
    HasTimeTraces T (fun z => max (u z) (v z))
      (fun x => max (a x) (c x)) (fun x => max (b x) (e x)) := by
  sorry

/-- Green formula with interior traces, terminal minus initial, and the full signed measure. -/
theorem time_green {d : ℕ} {T : ℝ} {u : Cylinder d → ℝ}
    {g : Cylinder d → Euclid d} {μ : SignedMeasure (Cylinder d)}
    (hu : HasAnisotropicBV T u g μ) {a b : Space d → ℝ}
    (hab : HasTimeTraces T u a b) (φ : C1PeriodicTest d) :
    μ.Integrable (testValue φ) ∧
      Integrable (fun z => u z * timeDeriv φ z) (cylinderMeasure d T) ∧
      (∫ z, u z * timeDeriv φ z ∂cylinderMeasure d T) +
          (∫ᵛ z, testValue φ z ∂•μ) =
        (∫ x, b x * testValue φ (T, x) ∂torusMeasure d) -
          (∫ x, a x * testValue φ (0, x) ∂torusMeasure d) := by
  sorry

/-- The one-dimensional distributional relation, with no endpoint atoms. -/
def HasIntervalDerivative (T : ℝ) (f : ℝ → ℝ) (ν : SignedMeasure ℝ) : Prop :=
  Integrable f (volume.restrict (Ioo 0 T)) ∧ ν.variation (Ioo 0 T)ᶜ = 0 ∧
    ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 T →
      ν.Integrable ψ ∧
      (∫ᵛ t, ψ t ∂•ν) = -(∫ t in Ioo 0 T, f t * deriv ψ t)

/-- Scalar BV slices reconstruct the signed time derivative and its total variation. -/
theorem time_slicing {d : ℕ} {T : ℝ} {u : Cylinder d → ℝ}
    {g : Cylinder d → Euclid d} {μ : SignedMeasure (Cylinder d)}
    (hu : HasAnisotropicBV T u g μ) :
    ∃ (v : Cylinder d → ℝ) (ν : Space d → SignedMeasure ℝ),
      Measurable v ∧ v =ᵐ[cylinderMeasure d T] u ∧
      (∀ᵐ x ∂torusMeasure d,
        BoundedVariationOn (fun t => v (t, x)) univ ∧
        HasIntervalDerivative T (fun t => v (t, x)) (ν x)) ∧
      (∀ A : Set ℝ, MeasurableSet A →
        Measurable (fun x => ν x A) ∧
        Integrable (fun x => ν x A) (torusMeasure d) ∧
        Measurable (fun x => (ν x).variation A)) ∧
      (∀ (A : Set ℝ) (B : Set (Space d)), MeasurableSet A → MeasurableSet B →
        μ (A ×ˢ B) = ∫ x in B, ν x A ∂torusMeasure d) ∧
      (∫⁻ x, (ν x).variation univ ∂torusMeasure d) = μ.variation univ := by
  sorry

/-- The same Borel selector acts on spatial densities and signed time measures.
At jumps it may lie strictly between zero and one. -/
theorem max_chain {d : ℕ} {T : ℝ} {u v : Cylinder d → ℝ}
    {gu gv : Cylinder d → Euclid d} {μu μv : SignedMeasure (Cylinder d)}
    (hu : HasAnisotropicBV T u gu μu) (hv : HasAnisotropicBV T v gv μv) :
    ∃ h : Cylinder d → ℝ, Measurable h ∧
      (∀ z, 0 ≤ h z ∧ h z ≤ 1) ∧
      (∀ᵐ z ∂cylinderMeasure d T, h z = if v z < u z then 1 else 0) ∧
      μu.Integrable h ∧ μv.Integrable (fun z => 1 - h z) ∧
      HasAnisotropicBV T (fun z => max (u z) (v z))
        (fun z => h z • gu z + (1 - h z) • gv z)
        (μu.withDensity h (ContinuousLinearMap.mul ℝ ℝ) +
          μv.withDensity (fun z => 1 - h z) (ContinuousLinearMap.mul ℝ ℝ)) := by
  sorry

end
end CylinderPlan
```

## 8. Compilation record and limits

Both exact `lean` blocks above were extracted from this document and compiled separately
from the repository working directory, against its existing pinned environment:

```text
lake env lean /private/tmp/bv-plan-root/BVPlan.lean
lake env lean /private/tmp/bv-plan-root/CylinderPlan.lean
```

Both commands exited **0**. The first emitted seven expected `sorry` warnings and the
second six: **all 13 named theorem statements compiled**. There were no other warnings or
errors. Both files used `set_option autoImplicit false`; all code lines are at most 100
columns. `import Mathlib` was the sole import. No Lean proof, axiom, custom elaborator or
instance implementation was introduced. Native Mathlib instances elaborate the statements.

| Extracted file | Lines | SHA-256 of exact code block, including its final newline |
|---|---:|---|
| `BVPlan.lean` | 159 | `ad64849737007ccecf03ff8e3365bb8ac4e150b8b10179aaf2eeff78d2b7d272` |
| `CylinderPlan.lean` | 162 | `77d2018a19ffc89dfe4b128cbf34fac138c33ba89818823cbfde8d0079998416` |

The document is self-contained even after scratch files are removed. To reproduce, extract
only its two `lean` fenced blocks, preserving their text, into two `.lean` files in a fresh
directory outside the repository, then run `lake env lean` on each absolute path from this
checkout. The log files used here are adjacent to the scratch files with suffix `.log`.

Definition equivalences, all 13 theorem proofs, and the behaviour examples remain unproved
in this task. In particular, general lateral trace/Green, anisotropic compactness with weak
gradient identification, convolution recovery, normal traces and paper capstones are not
claimed compiled here. The full generic compactness contract is compiled; the cylinder and
lateral adaptations are the work items stated above. No full project build or tool-generated
review/ledger refresh was run for this documentation-only task.
