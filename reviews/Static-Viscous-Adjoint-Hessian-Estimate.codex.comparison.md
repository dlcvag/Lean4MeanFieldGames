# Fidelity comparison: Static-Viscous-Adjoint-Hessian-Estimate

Source reconstruction (written before opening the note, Lean or challenge).
Tran (2021), key `tranHamiltonJacobiEquationsTheory2021`,
`literature/books/Tran2021/chapter1-HJ.tex:2243-2505`, section 1.12.
H is smooth, BUC on each momentum strip, |D_x H|<=C(1+|p|) for a
single C>0, and uniformly superlinear. In the convex subsection also
D^2_pp H>=theta I for one theta>0, and all second derivative blocks
are BUC on momentum strips. For every epsilon in (0,1), u^epsilon is
the unique bounded smooth solution u^epsilon+H(x,Du^epsilon)=epsilon Delta
u^epsilon. The limiting u is the unique bounded Lipschitz viscosity solution
u+H(x,Du)=0. Fix any smooth compactly supported nonnegative r of integral 1.
For every translate y the adjoint density solves
sigma-div(D_p H(x,Du^epsilon)sigma)-epsilon Delta sigma=r(x+y), is smooth
positive and has total mass 1. Lemma 1.48 (label `lem: new estimate in convex
setting`, lines 2440-2472) bounds integral |D^2 u^epsilon|^2 sigma by
C(1+||Dr||_1), with C independent of epsilon; its proof is uniform in y
and separates the dependence on r. This is not the earlier Dirac-source
estimate with epsilon multiplying the integral.

Verdict: PASS — The conditional adjoint estimate has the source energy, genuine integrability, and the correct parameter-independent constant.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite Euclidean dimension. |
| H : Eucl n → Eucl n → ℝ | source | Given real Hamiltonian. |
| hn : 0 < n | standing | Positive dimension in the elliptic estimates. |
| hH_smooth : ContDiff ℝ infinity (hamF H) | source | Smoothness in position and momentum. |
| hH : IsBoundedHamiltonian 3 H | ruled (docs/TRAN2021_PLAN.md section 14, owner decided 30 November; plan.md section 7) | Disclosed bounded-third-derivative strengthening; both fields are expanded below. |
| hH.contDiff : ContDiff ℝ 3 (hamF H) | source | Follows from source smoothness. |
| hH.bounded : ∀ R, ∃ C, ∀ x,p with ‖p‖≤R, ∀ j≤3, ‖DʲH(x,p)‖≤C | ruled (docs/TRAN2021_PLAN.md section 14, owner decided 30 November; plan.md section 7) | Uniform derivative bounds through order 3, genuinely stronger than the printed second-derivative BUC assumptions. |
| hH_dx : ∃ C₁, ∀ x,p, ‖D_xH(x,p)‖≤C₁(1+‖p‖) | source | Single global spatial derivative-growth bound; a nonnegative witness can always be enlarged to a positive one. |
| hH_sup : ∀ k, ∃ R, ∀ x,p, R≤‖p‖ → k‖p‖≤H(x,p) | source | Uniform superlinearity in momentum. |
| θ : ℝ | source | Convexity modulus. |
| hθ : 0 < θ | source | Strict positive modulus. |
| hH_conv : ∀ x,p,ξ, θ‖ξ‖²≤D²_ppH(x,p)[ξ,ξ] | source | Uniform convexity, no missing square or factor. |
| Conclusion C : ℝ | source | Exists before r, ε and solutions; allowed dependence analyzed below. |
| 0 ≤ C | typing | A nonnegative constant is equivalent to a positive one after enlargement. |
| r : Eucl n → ℝ | source | Every averaging kernel. |
| ContDiff ℝ infinity r | source | Smooth kernel. |
| HasCompactSupport r | source | Compact support in the whole Euclidean space. |
| ∀ x, 0 ≤ r(x) | source | Nonnegative kernel. |
| integral r = 1 | source | Probability normalization; this is a genuine integral. |
| ε : ℝ | source | Viscosity parameter. |
| 0 < ε | source | Strict ellipticity. |
| ε * n ≤ 1 | ruled (plan.md section 7, disclosed restricted statements) | Explicit small-viscosity range; misprint row 30 records the static Bernstein bound. The n=1 endpoint is addressed below. |
| w : Eucl n → ℝ | source | Any bounded classical viscous solution. |
| ContDiff ℝ 2 w | ruled (plan.md section 14, proof sketch below) | C² suffices: smoothness for the source calculation follows locally by elliptic bootstrap. |
| ∃ B, ∀ x, abs(w(x))≤B | standing | Bounded solution class on the whole space. |
| ∃ G, ∀ x, ‖gradient w(x)‖≤G | standing | Source Bernstein solution has bounded gradient; this bound is not the conclusion constant. |
| ∀ x, w(x)+H(x,Dw(x))−ε sum_i D²w(x)[e_i,e_i]=0 | source | Classical viscous equation with exactly the source Laplacian. |
| y : Eucl n | source | Every spatial translation, chosen after C. |
| σ : Eucl n → ℝ | source | Any classical adjoint density for the given ε,w,r,y. |
| ContDiff ℝ 2 σ | ruled (plan.md section 14, uniqueness/regularity sketch below) | C² is enough to express the classical adjoint equation; the source density is smooth. |
| ∀ x, 0≤σ(x) | source | Nonnegative adjoint density; strict positivity is not required for the estimate. |
| Integrable σ | standing | Finite mass class containing the source probability density. |
| Adjoint equation at every x | source | σ−div(σ D_pH(x,Dw))−εΔσ=r(x+y). |
| Divergence index i : Fin n | typing | Coordinate trace of the first derivative of the flux. |
| Hessian indices i,j : Fin n | typing | All second partial derivatives, each squared. |
| Conclusion: Integrable (‖D²w‖_F² σ) | source | Finite Hessian energy; explicitly asserted, not assumed. |
| Conclusion: integral ‖D²w‖_F² σ ≤ C(1+integral ‖Dr‖) | source | The convex adjoint estimate; no extraneous ε prefactor. |

Source versus note. The references to Theorem 1.47, Lemma 1.48 and the
convex adjoint equation are correct. The note openly strengthens the source
Hamiltonian assumptions to `IsBoundedHamiltonian 3` and uses 0<ε with εn≤1.
These are reviewed as a disclosed restricted result under plan.md section 7,
not as a theorem covering all the printed assumptions. The owner decision
in docs/TRAN2021_PLAN.md section 14 (30 November) records the common stronger
Hamiltonian assumption. Misprint row 30 in paper_registry/misprints/Tran2021.md
records the static Bernstein computation's range. That computation explains
the implementation's restriction; it is not a counterexample to the wider
range printed in the book. For n>1 this note covers less than all ε∈(0,1).
For n=1 it includes ε=1, which is sound: the static computation uses a
nonstrict ε/n≥ε² and the elliptic equation remains uniformly elliptic there.
There is no singular endpoint argument or division by 1−εn in the estimate.

Hidden-field check. `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:38,41,47`
contains Eucl (the Euclidean abbreviation), hamF (uncurrying), and the two
IsBoundedHamiltonian fields contDiff and bounded. All are in the table.
Other structures in that imported file (InitialDatum, IsHeatRegular and
solution bundles) are NOT used by these statements. The order-3 bound
really is an extra analytic assumption, not a typing convenience.
Smoothness plus the bound on first derivatives gives BUC of H on each
strip by the mean value inequality, and the bound on third derivatives
gives uniform continuity of the second derivative blocks; their boundedness
is included at order 2. Thus the source strip hypotheses follow.

Own check of the C²-solution generalization. For fixed ε>0, the equation
εΔw=w+H(x,Dw) and bounded w,Dw give interior elliptic regularity with
bounds uniform over translates of a fixed ball. First use the bounded
right side for W^{2,p} bounds, then C^{1,α}, then Schauder bootstrap through
C^{2,α}, C^{3,α} and C^{4,α}; higher smoothness is local from smooth H.
This justifies differentiating twice for the source calculation even though
the statement requires only C². Bounded solutions with bounded gradients
are unique by the whole-space discounted comparison principle, so they
coincide with the source solution. The source's a priori gradient bound
on εn≤1 depends on H and n, not on the arbitrary witness G supplied for w.
Consequently the final constant need not depend on w's presented bounds.
This is a Euclidean regularity generalization serving the actual solution
class used in the library, as permitted by plan.md section 14.

Derivative/integral checks. Smooth H makes all its fderiv and iterated
fderiv terms genuine. C² w gives the actual Hessian, the double basis sum
is its Frobenius norm squared, and the diagonal sum is its Laplacian.
The norm of fderiv r is the Euclidean norm of Dr by Riesz, so the L1 factor
is correctly encoded. A smooth compactly supported r and its derivative
are integrable; derivatives vanish outside its support. This is support
in all of ℝⁿ, not the erroneous use of HasCompactSupport relative to a
restricted domain. No L-infinity duality or weak L1 compactness claim is
used. There is no unexplained project proposition with no parameters.

Note against Lean. The full target is
`Challenges/PDEBase/HamiltonJacobi/StaticViscousAdjoint.lean:86`.
There is no production proof of this declaration yet. The note matches the
quantifier order and, crucially, the integrability conjunct. The flux in the
divergence is z ↦ σ(z) (gradient (H z) (gradient w z))_i. Here the inner
gradient is in momentum, then evaluated at Dw; differentiating this entire
flux in position gives exactly div(σ D_pH(x,Dw)). It is not D_xH or a
coefficient held fixed during the spatial derivative. Smooth H and C² w,σ
make the flux C¹, so fderiv has no junk branch.

Own estimate and adjoint-class check. Let b(x)=D_pH(x,Dw(x)); bounded Dw and
the slab bounds make b bounded. Testing the classical adjoint equation with
cutoffs χ_R tending to 1 gives integral σ=integral r=1: the errors are at
most (‖b‖∞/R+ε C/R²)‖σ‖_1 and vanish. This needs no assumed decay of
Dσ, because the derivatives are moved to the compactly supported cutoff.
Nonnegative integrable classical solutions are unique, by pairing their
difference with the bounded discounted resolvent for compactly supported
forcing and using the same cutoff estimates. Thus quantifying over all such
σ retains the source density rather than introducing arbitrary weights.
Local elliptic regularity supplies the smoothness needed in the pairing.

Differentiate the primal equation twice in direction e_i. The convex term
is at least θ‖D∂_i w‖², and the mixed term is absorbed by half of it using
the bounded mixed derivative of H. Consequently
L^ε(∂_ii w)+(θ/2)‖D∂_i w‖²≤C_H. Pair with σ and the adjoint equation;
integral ∂_ii w r(·+y)=−integral ∂_i w ∂_i r(·+y), bounded by the uniform
Bernstein gradient bound times ‖Dr‖_1. Sum in i. Using cutoffs first and
nonnegativity of the energy establishes its integrability as well as the
bound, rather than presuming finite energy while proving it. Fixed-ε
translated elliptic estimates justify the intermediate integrations; their
constants disappear from the final Bernstein/convexity bound. The resulting
C depends only on n,H and its quantitative bounds and θ, never on ε,r,y,w
or σ. This proves the strengthened order of quantifiers claimed in the note.

Vacuity and witness. For n=1, H=p²/2, w=0, a normalized nonnegative smooth
compactly supported r, and any allowed ε, take
σ=G_ε * r(·+y), G_ε(z)=exp(−abs(z)/sqrt(ε))/(2 sqrt(ε)).
It is smooth, nonnegative, integrable with mass 1 and satisfies
σ−εσ''=r(·+y); the Hessian energy is zero. This is an actual nonzero
adjoint witness, not σ=0 satisfying an impossible normalization. ε>0
makes every displayed denominator genuine. General adjoint existence is
not concluded by this target: the note explicitly says it is an estimate
for any given adjoint solution. That is the source lemma's conditional
mathematical assertion. It does not fulfill the separate project objective
in docs/TRAN2021_PLAN.md section 14 to construct adjoint solutions; that
objective requires an existence theorem in addition to this estimate.

Junk/weak-target assessment. The weighted energy integrability is a
conclusion, so a divergent positive energy cannot satisfy the target by a
zero-valued Bochner integral. Kernel normalization and its derivative norm
are genuine integrals by smooth compact support. The full convex Hessian
estimate appears with no multiplying ε (the earlier nonconvex Dirac-source
lemma would have that factor). It is a substantive estimate under a
classical PDE hypothesis, with no assumed Hessian bound, no disguised
argument-free proposition and no hidden solution bundle. The target is
readable coordinate calculus on the specified Euclidean space.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
There was no argument-free `Prop` warning for this statement; the only notice
was the project-wide count of 346 upstream declarations without notes. This
is a fidelity audit of a stated challenge, not a claim of a compiled proof.
The comparison's final form is checked with `mfg.py audit-form`.
