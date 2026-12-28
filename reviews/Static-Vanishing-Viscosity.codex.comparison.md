# Independent fidelity comparison (codex)

## Source reconstruction, written before reading the note or Lean

Source: `literature/books/Tran2021/chapter1-HJ.tex`, from the shared
literature directory, bibliography key `tranHamiltonJacobiEquationsTheory2021`
(Tran, *Hamilton--Jacobi Equations: Theory and Applications*, AMS, 2021).
The worktree has no literature directory; the source was read in the main
checkout. No other system's comparison was read.

Corollary 1.28, source label `Lipschitz of u_varepsilon and u in Bernstein
method`, lines 1421–1445: fix H on R^n × R^n, C², with H and D_p H bounded
uniformly continuous on each bounded momentum strip, and with
(1/2)H² + D_x H·p coercive uniformly in x. The preceding exercise considers
the unique bounded smooth u^epsilon solving u^epsilon+H(x,Du^epsilon)
=epsilon Δu^epsilon and obtains an epsilon-independent gradient bound.
The corollary itself assumes only the Hamiltonian conditions and concludes
existence of a Lipschitz viscosity solution u of u+H(x,Du)=0 on R^n.
The standing bounded solution class and preceding compactness construction
also give a bounded solution. Neither a supplied viscous family nor an
assumed uniform estimate is a premise of the corollary. u and its bounds
may depend on H and n. The preceding discussion motivates subsequential
locally uniform convergence; the displayed corollary only asserts existence.

## Source against note; note against Lean

Verdict: PASS

The note accurately states a disclosed C³ bounded-derivative version with
additional existence, uniqueness and uniform-convergence conclusions.
Its Statement gives the actual small-viscosity range epsilon*n≤1; its
Fidelity section distinguishes it from the printed (0,1) and from the
printed corollary's existence-only conclusion. Section 14 of
`docs/TRAN2021_PLAN.md` records the stronger-Hamiltonian construction
and the decision to prove viscous existence. For the static range I use
the explicit restricted-statement rule in plan.md section 7, not a claim
that the owner's section-16 decision literally mentions the static
endpoint: that decision names Theorem 1.25. Row 30 of
`paper_registry/misprints/Tran2021.md` records the static restriction.
At epsilon*n=1 the required Bernstein inequality is non-strict and valid.

The five items match
`lean/PDEBase/HamiltonJacobi/StaticViscousFinal.lean:241` and its plain form
at line 381, with challenge targets at lines 51 and 127. R and the limit
u precede all viscosities and all families. The convergence quantifies
over all x and all sufficiently small admissible epsilon; it is not
merely local or sequential convergence disguised by prose.

The source paragraph at lines 2085–2098 supplies local convergence and
uniqueness, not uniform convergence on Rⁿ. The note explicitly says its
conclusion is stronger and explains the rate argument. The independent
sketch below verifies this additional conclusion under the stronger
Hamiltonian assumptions. These differences do not establish coverage of
the full printed C²/BUC theorem.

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
| Output `u : Eucl n → ℝ`, first-order solution | source |
| Value-bound point `x` and bound abs(u x)≤sup_y abs(H y 0) | source |
| Lipschitz point `x` | source |
| Lipschitz point `y` | source |
| Lipschitz inequality abs(u x−u y)≤R*norm(x−y) | source |
| Uniqueness competitor `w : Eucl n → ℝ` | source |
| Uniqueness competitor `Continuous w` | ruled (plan.md, section 14; independent proof sketch below) |
| Uniqueness bound witness `C : ℝ`, every x, abs(w x)≤C | standing |
| Uniqueness hypothesis: w is a static viscosity solution | source |
| Viscous parameter `ε : ℝ` in existence | source |
| Existence condition `0 < ε` | source |
| Existence condition `ε*n ≤ 1` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Output `w : Eucl n → ℝ`, classical solution | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) |
| Output `ContDiff ℝ 2 w` | standing |
| Every x, abs(w x)≤sup_y abs(H y 0) | source |
| Every x, norm(gradient w x)≤R | source |
| Every x, classical residual w+H(x,Dw)−εΔw=0 | source |
| Classical uniqueness competitor `v : Eucl n → ℝ` | source |
| Classical competitor `ContDiff ℝ 2 v` | standing |
| Classical competitor bound witness `C : ℝ`, all x | standing |
| Classical competitor gradient bound witness `G : ℝ`, all x | standing |
| Classical competitor residual equation, every x | source |
| Classical uniqueness conclusion point `x` | source |
| Arbitrary family `v : ℝ → Eucl n → ℝ` | source |
| Family-assumption `ε : ℝ` | source |
| Family-assumption `0 < ε` | source |
| Family-assumption `ε*n ≤ 1` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Family-assumption `ContDiff ℝ 2 (v ε)` | standing |
| Family-assumption bound witness `C : ℝ`, all x, allowed to depend on ε | standing |
| Family-assumption gradient bound witness `G : ℝ`, all x, allowed to depend on ε | standing |
| Family-assumption residual equation, every x | source |
| Convergence tolerance `δ : ℝ` | source |
| Convergence `0 < δ` | source |
| Convergence witness `ε₀ : ℝ` | source |
| Convergence `0 < ε₀` | source |
| Convergence test `ε : ℝ` | source |
| Convergence test `0 < ε` | source |
| Convergence test `ε ≤ ε₀` | source |
| Convergence test `ε*n ≤ 1` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| Convergence point `x`, all space, before no further tolerance choice | ruled (plan.md, section 14; independent proof sketch below) |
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

R,u depend on n,H; the supremum M is fixed by H alone. The viscous witness
w may depend on epsilon, but R and M may not. A competitor's qualitative
C,G may depend on that competitor and its epsilon, since comparison removes
this dependence. The convergence quantifiers permit epsilon₀ to depend on
the family and δ, but not on x or the tested epsilon. The rate sketch even
provides a choice independent of the family, so no uniformity is missing.

For n=1 and H(x,p)=p² all hypotheses hold, Φ=p⁴/2 is coercive, and M=0.
Take R=0 and u=w=0. For this H, the value bound forces every constructed
solution to be zero; comparison also forces every admissible competing
family to be zero. Thus the existence and convergence claims have a
concrete witness, and the family premise is satisfiable for all admissible
epsilon. The shifted example H(x,p)=1+p² instead has M=1 and u=w=−1,
checking the sign of the zeroth-order term and a nonzero supremum.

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
