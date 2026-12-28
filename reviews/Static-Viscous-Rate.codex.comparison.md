# Independent fidelity comparison (codex)

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex`, from the shared
literature directory, bibliography key `tranHamiltonJacobiEquationsTheory2021`
(Tran, *Hamilton--Jacobi Equations: Theory and Applications*, AMS, 2021).
The worktree has no literature directory; the source was read in the main
checkout. No other system's comparison was read.

Theorem 1.42, source label `Rate of convergence for static problem`, lines
2066–2134: H is C² on R^n × R^n; H and D_p H are bounded uniformly
continuous on every bounded momentum strip; (1/2)H² + D_x H·p is coercive
uniformly in x. In addition H is Lipschitz on R^n × B(0,R) for every R>0,
with a Lipschitz constant allowed to depend on R. For every 0<epsilon<1,
u^epsilon is the unique bounded smooth solution of
u^epsilon+H(x,Du^epsilon)=epsilon Δu^epsilon. u is the unique bounded
Lipschitz viscosity solution of u+H(x,Du)=0. There exists C>0 independent
of epsilon such that sup_x |u^epsilon(x)-u(x)| <= C sqrt(epsilon).
C may depend on H and n, including the previously derived uniform bounds
and strip Lipschitz constants. The preceding existence and Bernstein
estimates are consequences of the Hamiltonian hypotheses, not additional
analytic assumptions. The estimate covers the whole space and all epsilon
in (0,1), not just a subsequence or a compact set.

## Source against note; note against Lean

Verdict: PASS

This is a disclosed restricted version of Theorem 1.42, with solutions
constructed rather than assumed and an explicit constant. Both the
Statement and Fidelity section identify C³/bounded derivatives and
epsilon*n≤1. The section-14 decisions in `docs/TRAN2021_PLAN.md` support
the stronger Hamiltonian and constructed existence. The static viscosity
range is accepted under plan.md section 7's restricted-statement rule;
section 16's literal owner decision is about Theorem 1.25, and row 30 of
`paper_registry/misprints/Tran2021.md` records the static counterpart.
This does not certify the excluded (1/n,1) range when n≥2.

The four items match
`lean/PDEBase/HamiltonJacobi/StaticViscousFinal.lean:336` and its plain form
at line 418, and the challenge at lines 100 and 164. The source's extra
Lipschitz-on-strips assumption is a consequence of the stronger derivative
bounds, and the conclusion explicitly asserts existence of the L needed.
The estimate covers every bounded C² viscous solution with bounded
gradient and every bounded continuous first-order solution. It does
not assume that these arbitrary competitors already have the common
gradient bound R; uniqueness supplies that fact.

The source calls its constant C; the note writes exactly
(n+L(R+1))*sqrt(epsilon). The independent calculation below verifies the
explicit coefficient, the enlarged competitor class, and absence of
epsilon-dependence in R or the chosen L. Misprint row 31 correctly replaces
the source's Δμ≤1 inference by Δμ≤n under an operator-norm Hessian bound.
That correction multiplies a term vanishing with the localization parameter;
the surviving n comes from Δ(norm(x−y)²/(2α))=n/α, not from a spurious
nonvanishing correction.

## Binder and hypothesis inventory (both forms)

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (implicit in bundled form, explicit in plain form) | source |
| `H : Eucl n → Eucl n → ℝ` | source |
| `hn : 0 < n` | standing |
| `hH : IsBoundedHamiltonian 3 H` in bundled form | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| `IsBoundedHamiltonian.contDiff` / plain `hcont`: C³ of the uncurried Hamiltonian | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| `IsBoundedHamiltonian.bounded` / plain `hbd`: strip bounds through order 3 | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Boundedness radius `R : ℝ`, universally quantified | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Boundedness constant `C : ℝ`, existential after the radius | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Boundedness position `x : Eucl n`, all positions | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Boundedness momentum `p : Eucl n` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Boundedness test `norm p ≤ R` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Derivative order `j : ℕ` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| Derivative-order test `j ≤ 3` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 30 November 2026) |
| `hΦ : IsCoercivePhi H` / plain `hcoer` | source |
| Coercivity threshold `N : ℝ`, universally quantified | source |
| Coercivity radius `R : ℝ`, existential after N | source |
| Coercivity `0 ≤ R` | typing |
| Coercivity position `x : Eucl n`, all positions | source |
| Coercivity momentum `p : Eucl n` | source |
| Coercivity test `R ≤ norm p` and lower bound N≤H²/2+D_xH·p | source |
| Output gradient/Lipschitz radius `R : ℝ`, chosen before epsilon | source |
| Output `0 ≤ R` | source |
| Existential inviscid witness `u : Eucl n → ℝ` | source |
| Existential witness `Continuous u` | standing |
| Existential bound witness `C : ℝ`, every x, abs(u x)≤C | standing |
| Existential witness static viscosity solution predicate | source |
| Existence parameter `ε : ℝ` | source |
| Existence condition `0 < ε` | source |
| Existence condition `ε*n ≤ 1` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Existential viscous witness `w : Eucl n → ℝ` | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| Existential witness `ContDiff ℝ 2 w` | standing |
| Existential bound witness `C : ℝ`, every x, abs(w x)≤C | standing |
| Every x, constructed gradient norm≤R | source |
| Every x, constructed classical equation w+H(x,Dw)−εΔw=0 | source |
| Existential strip Lipschitz constant `L : ℝ` | source |
| Existential `0 ≤ L` | source |
| Existential spatial Lipschitz hypothesis on H | source |
| Existential momentum Lipschitz hypothesis on H | source |
| Universal strip Lipschitz constant `L : ℝ` in estimate | source |
| Universal `0 ≤ L` | source |
| Universal spatial Lipschitz hypothesis on H | source |
| Universal momentum Lipschitz hypothesis on H | source |
| Spatial-Lipschitz position `x` (both occurrences) | source |
| Spatial-Lipschitz position `y` (both occurrences) | source |
| Spatial-Lipschitz momentum `p` (both occurrences) | source |
| Spatial-Lipschitz restriction `norm p ≤ R+1` | source |
| Momentum-Lipschitz position `x` (both occurrences) | source |
| Momentum-Lipschitz momentum `p` (both occurrences) | source |
| Momentum-Lipschitz momentum `q` (both occurrences) | source |
| Momentum-Lipschitz restriction `norm p ≤ R+1` | source |
| Momentum-Lipschitz restriction `norm q ≤ R+1` | source |
| Estimate viscosity `ε : ℝ` | source |
| Estimate condition `0 < ε` | source |
| Estimate condition `ε*n ≤ 1` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Arbitrary classical solution `w : Eucl n → ℝ` | source |
| Arbitrary inviscid solution `u : Eucl n → ℝ` | source |
| Classical hypothesis `ContDiff ℝ 2 w` | standing |
| Classical bound witness `C : ℝ`, every x | standing |
| Classical gradient bound witness `G : ℝ`, every x | standing |
| Classical equation hypothesis, every x | source |
| Inviscid hypothesis `Continuous u` | ruled (plan.md, section 14; independent proof sketch below) |
| Inviscid bound witness `C : ℝ`, every x | standing |
| Inviscid static viscosity solution hypothesis | source |
| Estimate point `x : Eucl n`, all space | source |
| `IsStaticViscositySolution`: subsolution conjunct | source |
| `IsStaticViscositySolution`: supersolution conjunct | source |
| `IsStaticViscositySubsolution`: position `x` | source |
| Subsolution domain test `x ∈ univ` | typing |
| Subsolution momentum `p` | source |
| Subsolution test `p ∈ frechetSuperdiffWithin univ u x` | source |
| Subsolution inequality u(x)+H(x,p)≤0 | source |
| `IsStaticViscositySupersolution`: position `x` | source |
| Supersolution domain test `x ∈ univ` | typing |
| Supersolution momentum `p` | source |
| Supersolution test `p ∈ frechetSubdiffWithin univ u x` | source |
| Supersolution inequality 0≤u(x)+H(x,p) | source |
| `frechetSuperdiffWithin`: tolerance `η : ℝ` (named ε in definition) | source |
| Superdifferential test `0 < η` | source |
| Superdifferential nearby variable `y`, eventually along nhdsWithin univ x | source |
| Superdifferential upper affine approximation with error η*norm(y−x) | source |
| `frechetSubdiffWithin`: tolerance `η : ℝ` | source |
| Subdifferential test `0 < η` | source |
| Subdifferential nearby variable `y`, eventually along nhdsWithin univ x | source |
| Subdifferential lower affine approximation with error η*norm(y−x) | source |
| Differential carrier E and its norm/inner-product instances, instantiated as Eucl n | typing |
| Definition parameters Ω,u,x and differential-vector p, instantiated as above | typing |
| Residual lambda variables x,r,p: F(x,r,p)=r+H(x,p) | typing |
| Product lambda z for hamF and plain hcont/hbd/hcoer | typing |
| Finite index `i : Fin n` in every Laplacian trace | typing |
| Dummy `y` in the supremum, dummy slice and linear-map arguments | typing |


## Definition verdicts and junk-value checks

The relevant definitions were read in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:38` and
`lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49`.

- **Bodies: PASS.** `hamF H` uncurries H; `hjPhi` is H²/2 plus its derivative
  in direction (p,0), hence D_xH·p. The Hamiltonian bundle has exactly two
  fields, both expanded in the plain form. Coercivity is uniform in x.
  `IsStaticViscositySolution` is the conjunction of the correctly signed
  superdifferential/subdifferential tests for F(x,r,p)=r+H(x,p).
- **Carriers/types: PASS.** All spaces here are real finite-dimensional
  Euclidean spaces. `Eucl` is a transparent abbreviation, not an abstract
  space with missing geometric assumptions. The derivative of a scalar
  function is converted to its gradient by Riesz, and the Laplacian is
  the trace of its Hessian in the standard orthonormal basis.
- **Representative independence: PASS.** Functions are pointwise, not
  almost-everywhere classes. Relative differentials use Ω=univ, so there
  is neither a boundary-extension dependence nor a choice of representative.
- **Characterization: PASS in the disclosed scope.** The eventual affine
  inequalities for all positive tolerances are equivalent to the source's
  limsup/liminf differential inequalities (the condition at y=x is equality).
  Tran's local touching characterization, lines 403–407, then identifies
  them with viscosity tests. The predicates omit continuity, but the
  theorem supplies it explicitly or by its Lipschitz conclusion. The
  bundle of Hamiltonian assumptions is a stronger, disclosed subclass of
  the source, not an equivalent definition of its C²/BUC condition.
- **Choice independence: PASS.** No definition returns a selected solution
  or an arbitrary fallback. The theorem existentially constructs solutions;
  uniqueness identifies all choices. Suprema below are actual finite
  real suprema, not choices of arbitrary constants.

All fderiv/gradient occurrences on solution functions are protected by C²,
and derivatives of H by C³. The nonsmooth first-order solution is tested
by differentials, not by evaluating its junk classical derivative. In the
plain form the same regularity protection remains explicit. Boundedness of
H at momentum zero follows from the j=0 bound with radius zero; Eucl n is
nonempty. Thus `⨆ y, |H y 0|`, wherever used, is a genuine nonnegative finite
supremum. At negative radii the strip is empty, which is harmless because
all positive radii and radius zero are also required. There is no integral.
Square roots in the rate are of positive epsilon, and no division by zero
is used in the statement.

The plain and bundled forms have identical mathematical content: package
hcont/hbd as the two fields and unfold hcoer. Their actual proofs perform
exactly this packaging; no hidden proposition appears in the plain version.

## Independent check of the strengthened conclusions

The spatial derivative bound for H implies a uniform strip Lipschitz
constant by integrating along the straight segment in (x,p); the strip
with a closed momentum ball is convex. Bounds on the next derivative
also give the source's uniform continuity of D_pH. Smoothness on larger
balls removes any open-ball/closed-ball discrepancy.

For uniqueness against a merely bounded continuous competitor, double
variables against the constructed R-Lipschitz solution and add a small
coercive spatial penalty. Boundedness gives attainment. Comparing with
the diagonal using the Lipschitz solution bounds the touching momenta
uniformly, while the two points and momenta approach each other. Uniform
continuity of H on that fixed momentum strip makes its difference tend
to zero. The positive zeroth-order coefficient then contradicts a positive
supremum of their difference. Swap the sub- and supersolution roles to
obtain equality. No uniform continuity of the competitor is needed. This
justifies the disclosed enlargement from the source's Lipschitz/BUC class
to bounded continuous solutions, within plan.md section 14's generality rule.

For the quantitative bound let w be the constructed viscous solution with
gradient ≤R and v any bounded continuous viscosity solution. Maximize
w(x)−v(y)−norm(x−y)²/(2α)−δ(μ(x)+μ(y)), with μ coercive and its gradient
and Hessian bounded. Classical differentiation in x gives
(x−y)/α=Dw(x)−δDμ(x), hence norm(x−y)≤α(R+δ); this is Tran's
Remark 1.43, and uses no Lipschitz assumption on v. For small δ the two
test momenta lie in the ball R+1. The equation and viscosity test give
w(x)−v(y)≤epsilon*n/α+L*α(R+1)+terms tending to zero with δ.
The penalized maximum dominates the value on each diagonal point; sending
δ to zero yields this bound for every spatial point. Choose α=sqrt(epsilon).
Apply the same argument to −w,−v and −H(x,−p) for the other sign. The
result is exactly (n+L(R+1))*sqrt(epsilon). This proof explains why
L may be any qualifying strip Lipschitz constant, and why the absolute
error is uniform on the whole space.

Any bounded C² solution with bounded gradient equals the constructed one
by classical whole-space comparison. Hence its initially unspecified
gradient bound G improves to the common R. Existence of solutions and
existence of L are asserted before the universal estimate, preventing
vacuity. For qualitative uniform convergence set K=n+L(R+1) and
epsilon₀=(δ/(K+1))²; then K*sqrt(epsilon)<δ for epsilon≤epsilon₀.

## Witness dependence and non-vacuity

R is chosen from n,H before epsilon or competing solutions. L is first
shown to exist and then universally quantified; fixing any qualifying L
gives the data-only coefficient n+L(R+1), independent of epsilon,x,w,u
and the competitors' individual boundedness witnesses. Output w may
depend on epsilon. The existence of a bounded continuous u is part of
the conclusion, not an assumed fixed proposition.

For n=1 and H(x,p)=p² choose R=0, L=2, u=w=0. On the momentum ball of
radius 1, abs(p²−q²)≤2*abs(p−q), while the spatial difference is zero.
The function is C³ with bounded derivatives on each bounded momentum
strip, and Φ=p⁴/2 is coercive. Every admissible epsilon has a solution,
and the displayed estimate is 0≤3*sqrt(epsilon). This supplies explicit
witnesses for both existence clauses and the L clause, ruling out an
empty universal implication. No newly compiled witness is claimed.

## Mechanical checks, readability, and scope

Both signatures match their respective challenge signatures after whitespace
normalization. The challenge imports only Mathlib and Spec, and the relevant
project definition closure was read field by field. I invoked the exact
`coherence.disguised_theorems` function on the existing exports and the four
notes: **zero target warnings**, including both forms of this note. There
is no argument-free assumed Prop. There is no task field for an unclosed-task
warning. The full `mfg.py coherence` wrapper was not run because it calls
`ensure_current` and may rewrite/rebuild exports; no build or replay is
claimed here. The comparison form is checked with `mfg.py audit-form`.

The bundles describe ordinary scalar PDE data and each is expanded above;
the plain forms help readers inspect the assumptions. No compact support
relative to a restricted measure, L-infinity duality, unspecified vector
target, or weak-L¹ compactness argument occurs. Compactness used in
existence is equicontinuity on finite-dimensional compact sets. These
are actual existence/convergence/rate statements, not weak auxiliary
lemmas substituted for them.
