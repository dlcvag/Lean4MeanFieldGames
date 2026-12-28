# Independent fidelity comparison (codex)

## Source premises recorded before inspecting Lean

I read `literature/books/Tran2021/chapter-weakkam.tex` before opening the target
notes in full, their Lean, or their challenges. The bibliography key
`tranHamiltonJacobiEquationsTheory2021` identifies Tran, *Hamilton–Jacobi
Equations: Theory and Applications*, GSM 213 (2021). Chapter 7, lines 17–29,
assumes a positive finite dimension, the unit flat torus, a periodic C²
Hamiltonian, and one positive constant θ bounding its momentum Hessian
between θI and θ⁻¹I at every position and momentum. Its Legendre dual L has
the corresponding C² and two-sided velocity Hessian bounds. All spatial
functions below are functions on this torus (equivalently periodic lifts).
The critical constant is H̄(0), and cell solutions are viscosity solutions
unless sufficient classical regularity is asserted.

Source: Theorem 7.22, lines 939–1035. For every ε>0 there is exactly one
real constant cε admitting a cell solution H(x,Duε)=εΔuε+cε; the solution
is smooth and unique modulo an arbitrary additive constant. As ε tends to
zero through positive values, cε tends to H̄(0). There is a sequence tending
to zero along which uε−min uε converges uniformly to a viscosity solution
of H(x,Du)=H̄(0). The proof additionally supplies a gradient bound independent
of small ε. cε depends on H and ε; the uniform bound depends on H and n,
not on ε or the additive normalization. The limiting solution and extracted
sequence may depend on the selected family.

Source-stage observation: Chapter 1, `chapter1-HJ.tex:1289–1296`,
explicitly assumes uniform coercivity of ½H²+DxH·p. Chapter 7 does not.
The recorded correction in `docs/SPEC_CHANGES.md`, 15 December 2026,
adds this premise to these eight statements. Its classification must be
`ruled`, not an unprinted Chapter 7 standing assumption.

## Binder and hypothesis table

Rows for a predicate expand every mathematical clause and every project
structure field; they apply at each occurrence of that predicate in this
statement. Bound variables in definitions and conclusion witnesses are
listed too, without treating conclusions as assumptions.

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, including n = 0 | ruled (plan.md section 14, explicit finite-dimensional setting; zero-dimensional proof below) |
| θ : ℝ | standing |
| L : ℝⁿ → ℝⁿ → ℝ | standing |
| hL : IsPeriodicTonelli L θ | standing |
| hL.theta_pos : 0 < θ | standing |
| hL.periodic : for every velocity v, L(·,v) is integer-periodic | standing |
| hL.contDiff : jointly C² L | standing |
| hL.hess_lower : for all y,v,w, θ‖w‖² ≤ D²vvL(y,v)[w,w] | standing |
| hL.hess_upper : for all y,v,w, D²vvL(y,v)[w,w] ≤ θ⁻¹‖w‖² | standing |
| hΦ : IsCoercivePhi (hamOfTonelli L) | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.N : every real lower threshold | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.R : an existential radius, with 0 ≤ R | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.x : every position, independently of R | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| hΦ.p : every momentum with R ≤ ‖p‖, requiring N ≤ Φ(x,p) | ruled (docs/SPEC_CHANGES.md, 15 December 2026, TRAN-BERNSTEIN-PHI-COERCIVE) |
| c₀ : ℝ | source |
| hc₀ : IsCellConstant H 0 c₀ | source |
| hc₀ witness v : ℝⁿ → ℝ | source |
| hc₀ witness Continuous v | source |
| hc₀ witness IsPeriodic v | standing |
| hc₀ witness IsCellSolution H 0 c₀ v | source |
| Part 1: every ε : ℝ | source |
| Part 1 hypothesis: 0 < ε | source |
| Part 1 witness: unique c : ℝ (including comparison with every competing c) | source |
| Part 1 witness: u : ℝⁿ → ℝ with IsViscousCellSolution | source |
| Part 2: every ε : ℝ | source |
| Part 2: every c : ℝ | source |
| Part 2: every u₁ : ℝⁿ → ℝ | source |
| Part 2: every u₂ : ℝⁿ → ℝ | source |
| Part 2 hypothesis: 0 < ε | source |
| Part 2 hypothesis: IsViscousCellSolution H ε c u₁ | source |
| Part 2 hypothesis: IsViscousCellSolution H ε c u₂ | source |
| Part 2 witness a : ℝ and equality u₁(x)=u₂(x)+a for every x | source |
| Part 3: every cε : ℝ → ℝ | source |
| Part 3 premise: for every ε>0 there exists u solving at cε(ε) | source |
| Part 3 limit: cε tends to c₀ along positive ε→0 | source |
| Part 4: every sequence ε : ℕ → ℝ | ruled (plan.md section 14; sequential compactness argument below) |
| Part 4: every cε : ℕ → ℝ | source |
| Part 4: every uε : ℕ → ℝⁿ → ℝ | source |
| Part 4 premise: every k has ε(k)>0 | source |
| Part 4 premise: ε tends to 0 atTop | source |
| Part 4 premise: every k solves the cell equation at ε(k),cε(k) | source |
| Part 4 witness φ : ℕ → ℕ, StrictMono φ | source |
| Part 4 witness u : ℝⁿ → ℝ | source |
| Part 4 witness Continuous u | source |
| Part 4 witness IsPeriodic u | standing |
| Part 4 witness IsCellSolution H 0 c₀ u | source |
| Part 4 limit: uniform in all x of normalized uε(φ(j)); infimum variable y∈ℝⁿ | source |
| IsViscousCellSolution: ContDiff ℝ 2 u | ruled (docs/proposals/TRAN-CH7-STATEMENTS.md, owner decisions of 13 December 2026, decision 7) |
| IsViscousCellSolution: IsPeriodic u | standing |
| IsViscousCellSolution: every x, H(x,Du)=εΔu+c | source |
| IsCellSolution.subsolution: every x and every p in the Fréchet superdifferential, H(x,p) ≤ c | source |
| IsCellSolution.supersolution: every x and every p in the Fréchet subdifferential, c ≤ H(x,p) | source |
| Each Fréchet differential: every η > 0, the defining affine error inequality eventually as y → x | standing |
| IsPeriodic: every lattice vector k : Fin n → ℤ | standing |
| IsPeriodic: every x, f(x+k)=f(x) | standing |

## Definitions, assumptions and warning checks

The actual declarations are open challenge targets, with `sorry` proofs, not
implemented theorems in `lean/`. This is a statement audit, not a kernel
verification or a proof-status approval. I read no other system's comparison.

`IsPeriodicTonelli` in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:46`
has exactly the five fields listed above. There is no unnamed extra growth
condition or bundled existence theorem. Its lower Hessian bound makes
v ↦ L(x,v)−p·v strongly convex and coercive, so it has a unique minimizer
with DvL=p. Consequently `velOfMom`'s zero fallback is unreachable and its
`Classical.choose` is unique. The inverse function theorem gives a C¹ inverse
velocity map; differentiating p·v−L gives Hp=v and Hx=−Lx, hence H is C².
The inverse velocity Hessian has the same two-sided θ bounds. This proves
that starting with L rather than H preserves the book's class, and that the
Fréchet derivative in `hjPhi` is genuine. See also the explicit derivative
proof in `lean/PDEBase/Control/MinimizerRegularity.lean:371`.

`hjPhi` and `IsCoercivePhi` in
`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:62` evaluate the joint derivative
in direction (p,0), exactly DxH·p. The radius is chosen before x,p. This is
uniform coercivity, not pointwise coercivity or an infimum with a junk value.
The new premise is an expressly authorized correction, not a claim that
Chapter 7 prints it.

For these definitions, the body and carrier agree with their mathematical
meaning under the stated hypotheses; the derivative and Legendre choices
are well defined. Integer periodicity makes the lifted functions independent
of the representative of the torus point. The unit cell is (0,1]ⁿ, has volume
one, and represents the unit flat torus; its half-open boundary convention
does not impose a PDE boundary condition.

I ran `mfg.py coherence` without `--write`. It reported an out-of-date
`docs/ledger.csv` and a global informational count of 368 upstream
declarations without notes. It printed no argument-free-Prop warning for
any of these eight declarations. The export is stale: each note's generated
Lean listing omits hΦ, whereas its handwritten Statement and the current
challenge include it. My verdict is on that current challenge and handwritten
mathematical statement; the generated listing is not an accurate rendering
of this version and must be regenerated by the record workflow. I did not
change it. I also inspected the relevant definitions as text: the predicates
have mathematical arguments, not hidden fixed claims disguised as hypotheses.

The setting is explicit finite-dimensional real Euclidean calculus and the
unit periodic cell, as `plan.md` section 14 requests. All the hypotheses can
be stated in ordinary mathematical language. No Banach target assumptions
are silently missing; no identification of (L∞)* with L¹ is used. No L¹
weak sequential compactness is presumed.

`IsCellSolution` is the conjunction of viscosity sub- and supersolution
tests, not an equality using `fderiv u` where u may be nonsmooth. The domain
is all of ℝⁿ, so relative and ordinary Fréchet differentials agree. Continuity
and periodicity are supplied separately wherever used. Quadratic coercivity
of H bounds admissible upper-test slopes, giving the usual Lipschitz bound
for continuous periodic subsolutions. Thus replacing the book's Lipschitz
cell solutions by continuous periodic cell solutions loses no condition.
These definitions' bodies, carriers, representative independence and
characterization all pass; they contain no arbitrary choice.

## Source → note → current Lean

Current target: `Challenges/PDEBase/HamiltonJacobi/ViscousAdjoint.lean:64`.
All four conjuncts of the handwritten Statement have their exact counterparts:
existence and uniqueness of c for every positive ε, additive uniqueness at
the same c, the positive-side limit of every admissible cε, and uniform
subsequential convergence after subtracting the spatial minimum.

The note explicitly discloses the classical C² solution restriction, and
decision 7 in `docs/proposals/TRAN-CH7-STATEMENTS.md:889` authorizes it.
The result does not assert C∞ regularity under merely C² H and does not
claim uniqueness among all continuous second-order viscosity solutions.
That is a recorded difference, not a proof of the full solution-notion
claim in the source. The additional hΦ restriction is also disclosed and
authorized. Choosing c₀ by `IsCellConstant` encodes H̄(0) without choosing
a number from an empty set; its witness is a continuous periodic viscosity
solution. Critical-level uniqueness identifies it with the source's H̄(0).

The stronger sequence formulation is valid: the uniform small-viscosity
gradient bound bounds the oscillation on the compact torus. Subtracting
the minimum gives a uniformly bounded equicontinuous family. For any
positive εk→0, Arzelà–Ascoli extracts a strictly increasing subsequence;
viscosity stability identifies the limiting equation and critical level.
Every subsequential constant limit equals c₀, which gives the full cε
limit. This justifies the harmless strengthened sequential quantifier.
A lower bound ε>0 is present in every relevant clause; values of cε at
ε≤0 do not enter the one-sided filter.

## Constants, vacuity and junk values

cε is unique for the fixed H,ε. The additive witness a may depend on the
two compared solutions. The extraction φ and limiting u may depend on
the full given sequence. No uniform subsequence or canonical cell solution
is asserted. The uniform-convergence conclusion is on all of ℝⁿ, which
is equivalent to convergence on the torus because all functions are periodic.

The infimum is not a junk zero: each uε is continuous and periodic, hence
bounded below and attains its minimum on a compact fundamental domain.
The indexing space is nonempty, including dimension zero. C² regularity
ensures both nested Fréchet derivatives in the Laplacian are true
derivatives. There is no integral whose convergence is left unguarded.

A concrete nonvacuous model is L(x,v)=‖v‖²/2, θ=1, H(x,p)=‖p‖²/2,
c₀=0 and constant solutions. Φ=‖p‖⁴/8 is uniformly coercive. Existence
is part of the target, rather than being assumed by a dummy global Prop.
For n=0 the space is a singleton: L has one value ℓ, H=−ℓ, every
spatial function is constant, c=c₀=−ℓ, and every minimum-normalized
solution is zero. All four conclusions follow directly, proving the
zero-dimensional extension allowed by section 14.

The source proof's wrong sign for the limiting constant is already row 86
of `paper_registry/misprints/Tran2021.md`; the target has the correct sign.
The body of `IsViscousCellSolution` characterizes the ruled classical
problem rather than encoding the theorem being sought. Readability and
weak-target checks pass: all four substantial claims are present, with
the disclosed solution-class limitation.

Verdict: PASS
The current statement matches the handwritten note and the source with
the expressly recorded coercivity and classical-solution rulings. The
generated listing remains stale as documented above; this verdict does
not certify it or the unimplemented proof.
