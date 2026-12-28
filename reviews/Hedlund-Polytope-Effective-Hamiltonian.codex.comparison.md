# Fidelity comparison: Hedlund-Polytope-Effective-Hamiltonian

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter-furtherconvex.tex:504–535`, theorem `thm:polytope`. For every n≥3 and every full-dimensional centrally symmetric polytope P⊂Rⁿ with rational vertices, there exists a smooth positive periodic a with H(y,p)=|p|/a(y) whose effective Hamiltonian equals max_{q∈P} p·q for every p. The proof writes the vertices ±q_i, so symmetry is about the origin, not an arbitrary center. The single a may depend on the whole P and n but must work simultaneously for all p. No pre-existing realization or corrector is assumed.

## Comparison and verdict

Verdict: PASS

The source’s theorem, the note’s Statement and `Challenges/PDEBase/HamiltonJacobi/HedlundPolytope.lean:36` agree. Replacing a polytope with rational vertices by the convex hull of a finite rational set S is equivalent: take S to be the vertices in one direction, and use that every extreme point of a finite hull belongs to S in the other. `hP_symm` is written as q∈P⇒−q∈P; applying it again to −q supplies the reverse inclusion. This is symmetry about the origin, as the source’s proof explicitly requires when it writes the vertices ±qᵢ. Nonempty ambient interior is included; mere relative interior would be an incorrect weaker condition. The dimension condition n≥3 is preserved.

The witness order is important and correct: there is one smooth periodic strictly positive a, then a proof hH for H(y,p)=‖p‖/a(y), then the equality for every momentum p. The same a must work for all p. It may depend on P and dimension. Different finite sets giving the same P express the same existence property; the theorem does not claim a canonical construction. It does not assume a corrector, realization, minimizing orbit, or effective Hamiltonian formula in advance. Existential hH is part of the conclusion, not a premise that could make the problem vacuous. The statement is the full realization theorem, though a noncomputable existential does not by itself supply the explicit algorithm mentioned in the source’s prose.

Definition checks: body PASS, carrier PASS, representative independence PASS, characterization PASS, choice independence PASS. `AnalysisBase.Domains.IsPeriodic` at `lean/AnalysisBase/Spec/Domains/Torus.lean:27` is invariance under every integer vector. Hence a descends to a genuine smooth positive function on the torus. `IsPeriodicCoerciveHamiltonian` at `lean/PDEBase/Spec/HamiltonJacobi/CellProblem.lean:43` has precisely continuity, periodicity and uniform coercivity. These follow for the constructed H because a is positive and bounded above and below on a compact period cell. The effective Hamiltonian at line 74 selects the unique constant admitting a continuous periodic viscosity solution; existence, uniqueness and the identifying equation are at `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485–504`. It is therefore the source’s cell constant and cannot be an arbitrary epsilon fallback. The change to the choice body is recorded in `docs/SPEC_CHANGES.md` under 11 December 2026.

Junk-value checks: every denominator a(y) is strictly positive. A finite convex hull in Euclidean space is compact; nonempty interior implies it is nonempty. Its image under q↦p·q is therefore nonempty compact in ℝ. The real `sSup` is its attained maximum, including p=0, where its value is genuinely zero. No differentiability of ‖p‖ at p=0 is required; the PDE definition is viscosity-based. No integral appears.

Nonvacuity: in n=3 take S to be the eight rational vertices of [−1,1]³. All input hypotheses hold. The source’s construction uses disjoint rational closed lines on the torus (possible for n≥3), smooth coefficients small on these lines, and upper test functions plus the linewise lower bound. Those bounds hold simultaneously for unit momenta; positive homogeneity extends them to all momenta. Rescaling a gives the exact support function. This explains both the dimensional restriction and why neither arbitrary irrational directions nor empty interior were silently admitted.

Two prose qualifications do not change the target statement. The source’s Step 2 incorrectly prints `a_A(y)|p|`, while its subsequent equations and theorem use `|p|/a_A(y)`; this is already recorded as row 89 in `paper_registry/misprints/Tran2021.md`, and the note uses the latter. Also the note’s “Why it matters” calls H itself smooth: for any positive a and any y, p↦‖p‖/a(y) is not differentiable at p=0. Along a line its two directional slopes have opposite signs. Only the coefficient a is asserted smooth in the actual Statement and Lean target, as in the source; that explanatory phrase should say “smooth positive coefficient.” The informal C¹-corrector step in the proof idea needs the mollification qualification supplied by the source at `chapter-furtherconvex.tex:615–616` and should not be read as an additional existence claim for C¹ correctors.

The scalar and finite-dimensional setting is readable and source-specific. No compact-support density, L∞ duality, vector-target or L¹ weak-compactness trap enters this statement.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` | source |
| `hn : 3 ≤ n` | source |
| `S : Set ℝⁿ` | source |
| `hS_fin : S.Finite` | source |
| `hS_rat`: every s∈S and coordinate i, some r∈ℚ with sᵢ=r | source |
| `hP_symm`: every q∈convexHull S, −q also in that hull | source |
| `hP_int`: nonempty ambient interior of convexHull S | source |
| Conclusion witness `a : ℝⁿ → ℝ` | source |
| Conclusion `ContDiff ℝ ∞ a` | source |
| Conclusion `IsPeriodic a`: every integer vector k and point y | source |
| Conclusion positivity: every y, 0<a(y) | source |
| Conclusion witness `hH : IsPeriodicCoerciveHamiltonian H` | typing |
| `hH.continuous`: joint continuity of H=‖p‖/a(y) | standing |
| `hH.periodic`: every integer translate in y, all momenta p | standing |
| `hH.coercive`: every M, some R, all y,p beyond R | standing |
| Conclusion every momentum p, equality to the support function | source |
| Support-function variable q∈convexHull S | source |
| Cell-constant predicate: witness continuous v | source |
| Cell-constant predicate: periodic v under every integer translate | standing |
| Cell-constant predicate: subsolution and supersolution inequalities for H(y,p+Dv)−c | source |
| Viscosity tests: all points and super/subgradients, with local positive-error tests | source |

## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
