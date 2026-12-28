# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`. Chapter standing
assumptions (lines 17–23): positive finite dimension, unit flat torus,
H in C²(Tⁿ × Rⁿ), and a positive θ with θI ≤ H_pp ≤ θ⁻¹I everywhere.
All space points and momentum vectors are universally quantified.

Lines 1154–1212 fix a periodic Lipschitz viscosity solution u of H(x,Du)=0 after normalization of the effective constant. For every ε>0, w solves εw_t+H(x,Dw)=ε⁴Δw on Tⁿ×(0,1), with w(x,0)=ρ_{ε⁴}*u. The solution is classical, continuous to the initial time, and periodic. The equation does not impose a terminal condition.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension, including n = 0 | ruled (plan.md, section 14, explicit Euclidean settings; zero-dimensional check below) |
| H : ℝⁿ → ℝⁿ → ℝ | source |
| ε : ℝ (source interpretation is for ε > 0) | source |
| g : ℝⁿ → ℝ, initial datum parameter | source |
| w : ℝⁿ × ℝ → ℝ, candidate solution | source |
| IsRegularizedCauchySolution.classical component: IsViscousHJSolutionL ε³ 0 (ε⁻¹H) 1 w | source |
| classical.x_smooth: every t in (0,1], spatial slice is C² | standing |
| classical.t_smooth: every x, time slice is C¹ within (0,1] | standing |
| classical.cont: continuity on ℝⁿ × [0,1] | standing |
| classical.bdd: exists B, every space-time point in the closed strip has absolute value at most B | standing |
| classical.grad_bdd: exists G, every space-time point in the positive-time strip has gradient norm at most G | standing |
| classical.eq: every space-time point in the positive-time strip satisfies the divided PDE | source |
| Every t in [0,1]: spatial periodicity | standing |
| IsPeriodic: every integer vector k and every x, f(x+k)=f(x) | standing |
| Every x: w(x,0)=g(x) | source |


Verdict: PASS

The body at `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:99`
expands through `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:132` to exactly
the conditions in the note. Multiplication of its equation by ε≠0 gives
εw_t + H(x,Dw)=ε⁴Δw. In particular the viscosity after division is ε³,
not ε⁴. The regularity is slice regularity; this structure does not additionally
require joint continuity of all derivatives. The note does not claim those
extra fields. The left derivative at 1 is correctly `derivWithin` on (0,1].
Values beyond the time strip are immaterial.

Separate definition verdicts:

- Body: PASS for the explicit, divided-equation definition in the Statement.
- Carrier/type: PASS; periodic lifts with arbitrary extensions outside the strip.
- Representative independence: PASS; all conditions use the strip, and within derivatives at 1 ignore the extension to its right.
- Characterization: PASS on the declared source domain ε>0, for the bounded classical class specified by the note. Smooth source solutions lie in this class; for Lipschitz initial data of C2, bounded gradient is the qualitative classical class, not an ε-uniform estimate.
- Arbitrary choice/junk: PASS on that domain. Spatial C² and time C¹ prevent derivative defaults. No `Classical.choose` occurs.

There is an essential domain caveat, expressly and correctly stated in the
note: at ε=0, H(x,p)=|p|²/2+1 and g=w=0 satisfy this predicate although
H(x,Dw)≠0. Thus this is not an unconditional definition of the undivided
PDE for all real ε. The Statement explicitly says so, and both audited
estimates assume ε∈(0,1); this caveat does not invalidate their use.
Likewise arbitrary g is a parameter of a solution predicate, not an assertion
that every g admits a bounded classical solution.

For H=|p|²/2, g=w=0 gives a nonvacuous example. In dimension zero the
PDE is the scalar ODE εw_t+H(0,0)=0, with its usual affine solution;
this proves compatibility of the dimension extension. Bounds B and G in
the structure may depend on the particular ε and solution, unlike the
uniform bound in Lemma 7.25. The definition therefore does not assume the
estimate it is meant to support. The t=1 extension follows by continuation
of the source classical solution, and is disclosed in the note. No weak
target substitution or compact-support issue occurs.

## Checks shared by this comparison

The cited bibliography key is present in `bibliography/mfgv10_nn.bib:16365` and
identifies Tran's book. I checked the supplied LaTeX, not an inventory's paraphrase.
Some line numbers in the note are slightly displaced from this source copy; the
labels and displayed equations identify the intended passages unambiguously.
No other auditor's comparison was read. This is a statement audit, not a proof
certification or a fresh Lean build.

`mfg.py coherence` ran without `--write`. It reported stale generated book text
for Standard-Mollifier, Regularized-Cauchy-Solution, Backward-Adjoint-Kernel and
Stationary-Adjoint-Density, and a stale ledger. It printed no nullary-Prop warning
for these statements. Inspection of the definitions used here also found no
argument-free proposition assumed as a theorem. The generated-file failures are
reported, not repaired: only the requested comparisons may change.

The known traps concerning L∞ duality, vector-valued integration and L¹ weak
subsequence compactness do not occur in these statements. Spatial derivatives
are on finite-dimensional real Euclidean space. Periodic lifts and the cell
(0,1]ⁿ implement the torus convention of `pending_decisions.md`, D1, and
`plan.md` section 14; translation by an integer changes neither a periodic
function nor its derivatives, and cell-boundary changes have measure zero.
No quotient representative is chosen in these predicates.
