# Sobolev spaces on the hybrid torus

Date: 3 November 2026. Branch: `work/TORUS-SOBOLEV`. Agent: Codex.
Baseline: `fef11f7`. Lean v4.35.0; Mathlib v4.35.0,
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

This is a provisional implementation, not a promoted public specification or an
approved book result. It continues the uncommitted work recovered after the earlier
machine restart. The task's existing weak-derivative and smoothing modules are unchanged.

## Space and weak limits

`AnalysisBase.Sobolev.Torus` realizes the space as the closed weak-gradient graph
inside

```lean
Lp ℝ p (torusMeasure d) × (Fin d → Lp ℝ p (torusMeasure d))
```

Here the function and every coordinate derivative are native Haar `Lp` classes.
Membership is proved equivalent to `∀ i, HasWeakDeriv i f (g i)`. In particular,
the equation is an actual integrable weak equation, not an unconstrained choice
of derivative components. The graph is the intersection of kernels of continuous
linear test functionals. Mathlib supplies its normed vector-space structure, and
closedness supplies completeness. These constructions also work at `p = ∞`.

The exact inherited norm is

\[
\|u\|=\max\{\|f\|_p,\max_i\|D_i f\|_p\}.
\]

The coordinate maximum is zero for the empty coordinate family when `d = 0`.

This differs from the sibling's function norm plus sum of coordinate norms. It is
mathematically equivalent to the usual Sobolev norm, but no equivalence of normed
spaces to the sibling is asserted. `gradientField` assembles the coordinates in
`EuclideanSpace ℝ (Fin d)`; `memLp_gradientField` and `gradientLp` provide the
native vector-valued `Lp` gradient. Each coordinate norm is bounded by its norm.

Compiled results include injectivity of the value projection, constants with zero
gradient and norm `‖c‖`, zero mean of every coordinate derivative, reflexivity and
separable strong dual for `1 < p < ∞`, separability for `1 ≤ p < ∞`, and weak
subsequence compactness for bounded sequences when `1 < p < ∞`. Reflexivity uses
the project's existing product, finite-product, closed-subspace and `Lp` results.
Dual separability uses a finite-coordinate dual decomposition and Hahn–Banach
restriction to the graph.

`hasWeakDeriv_of_weak_limit` passes the test equations to weak limits of the
function and each derivative in native `Lp`. It allows any nontrivial filter;
boundedness and reflexivity are not needed for this preservation statement.
Translations and finite-exponent Bochner averages preserve weak derivatives.

## Density and the earlier smoothing gap

`AnalysisBase.Sobolev.TorusDensity` proves full graph-norm density of smooth
globally periodic functions for every `1 ≤ p < ∞`, including `p = 1` and `d = 0`.

The proof has four substantive pieces:

1. A continuous kernel times the translated `Lp` representative is integrable on
   the product torus. Fubini and continuous indicator-test pairings identify the
   native Bochner average with the pointwise convolution almost everywhere.
2. A continuous kernel has an everywhere existing continuous convolution with
   the `Lp` input. A smooth periodic kernel gives a globally smooth Euclidean
   lift. A fixed compact smooth cutoff, equal to one on the reflected cell,
   permits Mathlib's parameterized-convolution theorem to apply to cell-restricted
   integrable data. No whole-space integrability of a periodic lift is assumed.
3. The smooth positive peak
   `exp (∑ i, (cos (2 * π * x i) - 1))` has its unique torus maximum at zero.
   Its normalized powers have strictly positive normalization integrals and form
   a smooth approximate identity. Mathlib's peak-function convergence theorem
   gives convergence of the averages in native `Lp`.
4. Preservation of weak derivatives under averages and uniqueness of weak
   derivatives identify the classical derivatives of the smooth convolutions.
   The function and all derivative components therefore converge together.

This resolves the `Lp`-average/pointwise-convolution gap recorded in
`TORUS_MODEL.md`. It does not require the prospective `young_periodic_L1` result,
a shrinking compactly supported kernel, or a general lattice-sum periodization
theorem. No smooth-density assertion at `p = ∞` is made.

## Poincaré–Wirtinger

The smooth argument uses the fundamental theorem of calculus along coordinate
lines, a coordinate telescope, Jensen/Hölder and translation invariance of
normalized Haar measure. The power-integral estimate is

\[
\int |f-\bar f|^q\le d^{q-1}\sum_i\int |D_i f|^q\quad(q\ge1).
\]

For the ordinary norm statement the chosen constants are deliberately coarse:
`d` times the sum of coordinate `Lp` norms, hence `d²` times the vector-gradient
`Lp` norm. The dense smooth embedding extends the estimate to all finite-exponent
Sobolev elements. `mean` and `centeredValue` are continuous linear maps, and
their representative lemmas identify them with the actual integral mean and
its subtraction. Dimension zero is included. The separate one-dimensional
smooth estimate has constant one and also permits `p = ∞`.

## Lattice operations and chain rule

`TorusLattice` constructs the positive part, absolute value and minimum as elements
of `W1p` for every finite exponent `p ≥ 1`. Their representative and gradient
formulas hold almost everywhere:

\[
D_i(u^+)=1_{\{u>0\}}D_i u,\qquad
D_i|u|=\begin{cases}D_i u&u>0,\\-D_i u&u<0,\\0&u=0,\end{cases}
\]

and `D_i(min(u,v))` equals `D_i v` on `{v < u}`, and `D_i u` elsewhere.
The zero-level locality theorem proves `D_i u = 0` almost everywhere on `{u=0}`.
These are operations with proved formulas, not a registered order/lattice
typeclass structure on the Sobolev type.

The chain rule is proved for a globally smooth scalar function with globally
bounded derivative, without a normalization condition at zero. Smooth density,
an a.e.-convergent subsequence and bounded-multiplier convergence pass the rule
through the closed graph. For positive part the smooth approximants are
`t * Real.smoothTransition ((n + 1) * t)`. Their derivatives converge to
`1_{t>0}`, including value zero at `t=0`. Uniform derivative bounds and dominated
Lp convergence justify the passage to the limit, including `p = 1`.

The optional general chain rule for arbitrary nonsmooth Lipschitz scalar functions
remains unproved. It would require a further scalar approximation and an argument
handling nondifferentiability sets; a classical derivative cannot simply be used
at such points because Lean totalizes it to zero. The special nonsmooth lattice
functions above have their own proved approximation arguments.

## Public interface proposed for later review

Keep the test-pairing kernels, cutoff and peak-kernel construction internal.
Promote the graph space, value and derivative maps, smooth embedding, vector
gradient, and the main completeness/reflexivity/density/Poincaré results only
after their notes and challenges have been reviewed. The existing `SmoothPeriodic`
and integrable `HasWeakDeriv` relation remain the semantic foundation.

The following are exact definitions and signatures from `Torus.lean`, in namespace
`AnalysisBase.Sobolev.Torus`, with `MeasureTheory`, `AnalysisBase.Domains`,
`Filter`, `Set`, and `Topology` open:

```lean
abbrev Ambient (d : ℕ) (p : ℝ≥0∞) :=
  Lp ℝ p (torusMeasure d) × (Fin d → Lp ℝ p (torusMeasure d))

def weakGradientGraph (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Ambient d p) :=
  ⨅ (i : Fin d) (φ : SmoothPeriodic d), (weakTest (p := p) i φ).ker

abbrev W1p (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := weakGradientGraph d p

theorem mem_weakGradientGraph_iff {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Ambient d p) :
    u ∈ weakGradientGraph d p ↔ ∀ i, HasWeakDeriv i u.1 (u.2 i)

def value {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    W1p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (weakGradientGraph d p).subtypeL

def gradient {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (i : Fin d) :
    W1p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (weakGradientGraph d p).subtypeL)

def ofSmooth {d : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ : SmoothPeriodic d) : W1p d p :=
  ofWeakGradient φ.toTorus φ.derivToTorus (φ.toTorus_memLp_top.mono_exponent le_top)
    (fun i => (φ.derivToTorus_memLp_top i).mono_exponent le_top) φ.hasWeakDeriv

def gradientField {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun x => WithLp.toLp 2 (fun i => gradient i u x)

def gradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p d p) :
    Lp (EuclideanSpace ℝ (Fin d)) p (torusMeasure d) :=
  (memLp_gradientField u).toLp (gradientField u)

theorem reflexive {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p d p))

theorem separableSpace_dual {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (StrongDual ℝ (W1p d p))
```

The density interface, in namespace `AnalysisBase.Sobolev.TorusDensity`, is:

```lean
theorem denseRange_ofSmooth (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (Torus.ofSmooth (d := d) p)

theorem exists_smooth_norm_sub_lt {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : SmoothPeriodic d, ‖Torus.ofSmooth p φ - u‖ < ε
```

The Poincaré interface, in namespace `AnalysisBase.Sobolev.TorusPoincare`, is:

```lean
def mean {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] : Torus.W1p d p →L[ℝ] ℝ :=
  (Torus.testPairing (memLp_const (1 : ℝ))).comp Torus.value

def centeredValue {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Torus.W1p d p →L[ℝ] Lp ℝ p (torusMeasure d) :=
  Torus.value - mean.smulRight (Torus.value (Torus.const d p 1))

theorem poincare {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    ‖centeredValue u‖ ≤ (d : ℝ) * ∑ i : Fin d, ‖Torus.gradient i u‖

theorem poincare_gradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    ‖centeredValue u‖ ≤ (d : ℝ) ^ 2 * ‖Torus.gradientLp u‖

theorem poincare_eLpNorm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : Torus.W1p d p) :
    eLpNorm (fun x => Torus.value u x - ∫ y, Torus.value u y ∂torusMeasure d)
      p (torusMeasure d) ≤
        (d : ℝ≥0∞) ^ 2 * eLpNorm (Torus.gradientField u) p (torusMeasure d)
```

The lattice interface is in `AnalysisBase.Sobolev.TorusLattice`, opening
`AnalysisBase.Sobolev.Torus` in addition to the earlier namespaces:

```lean
def posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : W1p d p) :
    W1p d p :=
  ofWeakGradient (fun x => max (value u x) 0)
    (fun i x => if 0 < value u x then Torus.gradient i u x else 0)
    ((Lp.memLp (value u)).sup MemLp.zero)
    (fun i => (Lp.memLp (Torus.gradient i u)).indicator
      ((measurableSet_lt measurable_const
        (Lp.stronglyMeasurable (value u)).measurable).nullMeasurableSet))
    (hasWeakDeriv_posPart hp u)

def abs {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : W1p d p) : W1p d p :=
  posPart hp u + posPart hp (-u)

def inf {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u v : W1p d p) : W1p d p :=
  u - posPart hp (u - v)

theorem gradient_posPart {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : W1p d p) (i : Fin d) :
    Torus.gradient i (posPart hp u) =ᵐ[torusMeasure d]
      fun x => if 0 < value u x then Torus.gradient i u x else 0

theorem hasWeakDeriv_comp_smooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) (i : Fin d) :
    HasWeakDeriv i (fun x => F (value u x))
      (fun x => deriv F (value u x) * Torus.gradient i u x)

def compSmooth {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : W1p d p) {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {C : ℝ≥0} (hC : ∀ t, ‖deriv F t‖₊ ≤ C) : W1p d p :=
  ofWeakGradient (fun x => F (value u x))
    (fun i x => deriv F (value u x) * Torus.gradient i u x)
    (memLp_comp_smooth u hF hC) (memLp_comp_smooth_gradient u hF hC)
    (hasWeakDeriv_comp_smooth hp u hF hC)
```

## Source comparison and conversion cost

The read-only source is
`<sibling folders>/stationary MFG/StationaryMFG/Periodic`.
The source is attributed to Diogo Gomes under Apache 2.0. The source notes and
task comments are treated as historical data, not instructions for this task.

The sibling's `MemSobolevPer` (`Sobolev.lean:40–42`) only requires derivative
membership in L¹ through `HasWeakDerivPer`; it does not itself require derivative
membership in the requested Lp. `SobolevPerLp` (741–746) is an unconstrained
product, and `toLpSobolev` (770–777) does not require its supplied components to
witness the weak derivative relation. The present graph repairs these omissions.
No equivalence to those named sibling definitions is claimed.

| Step | New implementation | Sibling comparison |
|---|---|---|
| 1. Space, completeness, reflexivity, dual separability | `Torus.lean`, 431 lines including step 2 and translation/averaging | `Sobolev.lean`, 1,323 lines, and `Separability.lean`, 313 lines. Its product at 741–745 has no graph constraint; its two-line completeness example is therefore not a proof of completeness of the actual Sobolev graph. |
| 2. Weak-limit preservation | Declaration and proof: 19 lines, `Torus.lean:244–262` | 68 lines, `Sobolev.lean:202–269`. The sibling uses sequences converging against smooth tests; the new result uses actual dual weak convergence and arbitrary nontrivial filters. |
| 3. Smooth density and convolution identification | `TorusDensity.lean`, 392 lines | Main density/corollary block: 318 lines; supporting mollifier files: 3,307 lines. See the scope details below. |
| 4. Poincaré–Wirtinger | `TorusPoincare.lean`, 498 lines | `Poincare.lean`, 1,684 lines, and `SobolevPoincare.lean`, 3,351 lines, containing additional results. Comparable main proof blocks are listed below. |
| 5. Lattice and smooth chain rule | `TorusLattice.lean`, 545 lines | No sibling source. New proofs use Mathlib's native Lp composition, convergence in measure, uniform integrability and smooth transition function. |

The four new modules total 1,866 lines. For step 5, smooth composition and
bounded-multiplier infrastructure occupy lines 24–259; positive-part
approximants 261–344; the positive-part weak relation and API 346–442; and
absolute value, minimum and zero-level locality 444–541. These counts include
supporting declarations and documentation, not just the final operations.

For step 4, keyword-to-last-proof-line counts in `SobolevPoincare.lean` versus
the new module are: probability Jensen 36 versus 12; power-integral estimate
292 versus 95; smooth finite-p norm estimate 92 versus 40; general Sobolev
estimate 378 versus 29. The new mean/centering/extension block is 61 lines with
documentation and whitespace. The sibling separately spends 92 lines on the
real-valued norm conversion, included in the new 29-line density extension.
These counts exclude preceding theorem docstrings but include internal proof
comments. The full new module also supplies one-dimensional and Euclidean-gradient
corollaries, and the earlier local and measure-theoretic helper proofs.
The sibling's `axisMix` definition-through-integral-identity block spans 362
lines (451–812); the new translation/Fubini identity takes 20 lines (316–335),
after the measurable offset has been constructed. Again these compare roles,
not equal dependency closures.

For density, the sibling's main proof is lines 375–576 (202 lines), or 222 with
its docstring; the full density/corollary block 355–672 is 318 lines. The new
final graph-density block is 30 lines, inside a 392-line module which also proves
the convolution bridge and constructs smooth kernels. Supporting sibling files
`Mollifier1D`, `Mollifier`, and `BumpKernelPeriodization` have 370, 1,828 and 1,109
lines respectively. `DensityApprox.lean` has 572 lines and is mainly a downstream
transport-functional closure result, rather than the primary density proof.

Conversions that require work are concentrated at explicit boundaries:

- Pairing/weak-relation equivalence uses the cell integral bridge and descended
  tests. The functional-analytic graph and dual arguments stay in native `Lp`.
- Density uses an open quotient-map proof for continuous descent, one cell lift
  in the cutoff argument, and a.e. equalities when constructing native classes.
- Poincaré uses the measurable cell section for coordinate paths; Haar translation
  invariance then removes the mixed-coordinate measures in the sibling argument.
- Euclidean gradients require `WithLp.toLp 2` assembly, but coordinate derivatives
  retain their ordinary native scalar `Lp` classes.

Line counts compare stated blocks/files, not equal dependency closures. Existing
torus measure, weak-derivative, smoothing and functional-analysis infrastructure
is reused. The central `NOTICE.md` update is outside the six-file allowlist and
is an integration follow-up; provenance remains recorded here and in module docstrings.

## Verification and remaining work

All four modules compile and pass the environment axiom checker. The full project
gate also passes: 676 declarations checked, 55 notes with no coherence problems,
and both books built. All 266 tooling tests pass. The commands and temporary-copy
validation scope are recorded in `delegated/TORUS-SOBOLEV/REPORT.md`.
All Lean lines are at most 100 columns, and each file is below 1,000 lines.
A second agent read the definitions, endpoint cases and proofs for semantic
consistency; this was an internal review, not a recorded cross-family audit.

The requested finite-exponent space, weak-limit, density, Poincaré and lattice
steps are implemented. The optional arbitrary Lipschitz chain rule, sharp
Poincaré constants, vector-valued Sobolev functions, higher derivatives,
general Sobolev infinity-endpoint estimates, and cylinder traces are not claimed.
Only the first of these was an optional target of this task; the others record
the scope of the present interface, rather than additional unfinished requirements.
