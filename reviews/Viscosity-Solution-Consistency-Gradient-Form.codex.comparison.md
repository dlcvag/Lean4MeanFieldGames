# Fidelity comparison: Viscosity-Solution-Consistency-Gradient-Form

Source reconstruction (written before opening the note, Lean or challenge).
Tran (2021), key `tranHamiltonJacobiEquationsTheory2021`,
`literature/books/Tran2021/chapter1-HJ.tex:720-771`, Theorem 1.16.
For the Cauchy PDE u_t+H(x,D_x u)=0 on R^n times (0,infinity), u(x,0)=u_0(x),
u is a continuous Lipschitz viscosity solution obtained by vanishing
viscosity. At any interior point (x_0,t_0) where u is differentiable,
u_t(x_0,t_0)+H(x_0,D_x u(x_0,t_0))=0. The proof uses only differentiability
at that point and the viscosity solution property: C^1 upper/lower tests
with matching derivative give opposite inequalities. The printed H(x,...)
has a free x; the correct reading is x_0. No constant or global C^1
regularity is asserted; t_0>0 is essential. H is a given continuous
Hamiltonian in the surrounding viscosity framework.

Verdict: PASS — The differentiated Cauchy equation follows from the two touching tests, with all partial derivatives genuine.

| Binder or hypothesis | Classification | Meaning and comparison |
|---|---|---|
| n : ℕ | standing | Finite-dimensional Euclidean setting, including the harmless singleton n=0 case where applicable. |
| H : ℝⁿ → ℝⁿ → ℝ | ruled (plan.md section 14, generalization justified below) | Dropping H regularity is valid because the proof never passes H through a limit. |
| u : ℝ×ℝⁿ → ℝ | typing | Time-first whole-space extension of the interior function. |
| hu_cont: ContinuousOn u ((0,infinity)×univ) | source | Interior continuity. |
| hu: IsViscositySolution (Ioi 0) (Riesz-converted H) u | ruled (plan.md section 14, generalization justified below) | Any continuous solution, not only the vanishing-viscosity construction; source proof applies verbatim. |
| t₀ : ℝ | source | Chosen time. |
| ht₀: 0<t₀ | source | Interior time; no t=0 claim. |
| x₀ : ℝⁿ | source | Chosen position. |
| hdu: DifferentiableAt ℝ u (t₀,x₀) | source | Full space-time differentiability at the point. |
| Subsolution test φ | source | Every C¹ upper touching test. |
| ContDiff ℝ 1 φ | typing | A globally C¹ extension; cutoff extension preserves any local interior test. |
| Subsolution test t : ℝ | source | Every time. |
| t∈Ioi 0 in the subsolution test | source | Interior domain. |
| Subsolution test x : ℝⁿ | source | Every spatial point. |
| IsLocalMaxOn (u−φ) (Ioi 0×univ) (t,x) | source | Upper touching; strict/non-strict equivalence follows by a quadratic perturbation. |
| Subsolution test inequality | source | Time derivative plus H of spatial derivative ≤0. |
| Supersolution test ψ | source | Every C¹ lower touching test. |
| ContDiff ℝ 1 ψ | typing | Same harmless global extension convention. |
| Supersolution test t : ℝ | source | Every time. |
| t∈Ioi 0 in the supersolution test | source | Interior domain. |
| Supersolution test x : ℝⁿ | source | Every spatial point. |
| IsLocalMinOn (u−ψ) (Ioi 0×univ) (t,x) | source | Lower touching. |
| Supersolution test inequality | source | Time derivative plus H of spatial derivative ≥0. |

Source against note. The statement correctly records two generalizations:
no construction by vanishing viscosity is required and no regularity of H
is required. The source's proof only uses differentiability, continuity and
the solution tests. The free x in its display is repaired to x₀, already
recorded in `paper_registry/misprints/Tran2021.md`, row 3. The citation to
Theorem 1.16 and its proof is correct.

Note against Lean. Both `lean/PDEBase/HamiltonJacobi/CauchyConsistency.lean:33`
and `Challenges/PDEBase/HamiltonJacobi/CauchyConsistency.lean:33` have the
same signature. The production proof applies
viscositySolution_pde_eq_zero_of_differentiableAt to isOpen_Ioi and the
hypotheses. There is no strengthening in the solution file. The predicates
are the two explicit test families at
`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56,75,92`; they do not hide
initial conditions, regularity or an argument-free claim.

Own proof sketch of the permitted generalization. At an interior point,
full differentiability and continuity give local C¹ upper and lower touching
functions with exactly the derivative of u (the source's preceding touching
lemma). Extend them by a smooth cutoff outside a small ball inside the
domain. The viscosity tests give opposite inequalities for the same actual
derivative; hence equality. No evaluation of H at varying arguments or
limiting process occurs, so continuity of H is unnecessary. No global
Lipschitz, boundedness, initial data or vanishing-viscosity ancestry enters.
This generality serves the identified use of recovering the equation a.e.
from any Lipschitz viscosity solution; it stays within the Euclidean setting
of plan.md section 14. When n=0 it is exactly the scalar-time argument.

Derivatives and representations. Differentiability of u gives differentiability
of both the time and space slices by composition with the two linear
inclusions. Thus deriv and gradient in the conclusion are not zero defaults.
The inverse Riesz map converts the spatial covector in the PDE predicate to
the Euclidean gradient, and fderiv φ(1,0) is the time derivative. Time-first
ordering is consistently used; x₀, not the time coordinate, is passed to H.
Changing u outside the interior time domain has no effect near t₀>0.

Vacuity, dependence and traps. H=0 and u=0 is a nonempty genuine example;
more generally constant H=c and u(t,x)=−ct works. The conclusion is a
pointwise equality with no free constant or chosen witness, so dependence
matches the source. It includes every differentiability point and excludes
only the actual temporal boundary. The target is the full consistency
identity, not a weaker implication restricted to C¹ solutions. No integral,
division, L-infinity duality, compact-support or weak L1 compactness issue
occurs; finite-dimensional Euclidean/Riesz structure handles the target type.


Mechanical checks: `mfg.py coherence` completed with 1400 notes and 0 problems.
No argument-free `Prop` warning was printed for this declaration or its closure;
the only notice was 346 upstream declarations without notes across the project.
This audit checks statements and definitions, not a new build. The final
comparison form is checked with `mfg.py audit-form`.
