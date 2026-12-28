# Fidelity comparison: Linear-Correctors-Nonuniqueness

## Source premises and quantifiers

Tran, literature/books/Tran2021/chapter-almostperiodic.tex:308–319, Example 5.9: the Hamiltonian is independent of y and coercive in momentum; continuity is a standing convention of the chapter (lines 28–35). Set the cell-problem momentum p=0. For every q in R^n, v^q(y)=q·y solves H(Dv)=H(q) for every y. Without sublinearity c is not unique. Only q=0 gives a sublinear member of this family. Sublinearity is the vanishing of v(y)/|y| at spatial infinity. Nonuniqueness requires positive dimension and nonconstant H, supplied here by coercivity. There is no uniform bound on all v^q, no boundedness assertion for nonzero q, and no assertion that arbitrary sublinear correctors are classified by this example.

Process disclosure: the initial citation lookup opened the note, including its generated signature, before this source reconstruction was written. This does not satisfy the requested premises-first reading order. The source reconstruction above was written before opening the corresponding project Lean implementation and challenge. No other comparison of this note was read.

## Source against note; note against Lean

The exact formal statement at `lean/PDEBase/HamiltonJacobi/CorrectorExamples/OneDimUniqueness.lean:447` matches the target at `Challenges/PDEBase/HamiltonJacobi/CorrectorExamples.lean:208`. The let-bound function is exactly y↦⟪q,y⟫, not an existentially selected corrector. Each of the five conjuncts matches the note: C¹ regularity, gradient q at every point, the classical equation at every point, the static viscosity equation, and bounded range iff q=0.

The source assumes coercivity and discusses nonuniqueness of the level. The note explicitly restricts what its theorem claims: it proves the linear family and boundedness characterization, and treats nonuniqueness as a consequence only when H is nonconstant (in particular coercive in positive dimension). That qualification is essential: H≡0 gives only level 0. This counterexample does not refute the actual target, which never asserts two distinct levels. The source's sublinearity condition is equivalent to q=0 for this family; along y=tq/||q|| for q≠0, v_q(y)/||y||=||q|| for t>0. Boundedness is therefore an equivalent characterization for these linear functions, not for general correctors. The note does not claim a general uniqueness theorem for all sublinear solutions.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, Euclidean dimension including n=0 | ruled (plan.md section 14) |
| H : ℝⁿ → ℝ, spatially independent Hamiltonian | source |
| _hH : Continuous H | standing |
| q : ℝⁿ, arbitrary momentum | source |
| vq := fun y => inner ℝ q y, explicit let-bound function | source |
| y in vq, arbitrary evaluation point | source |
| y in the gradient equality, universally quantified | source |
| y in the classical equation, universally quantified | source |
| IsStaticViscositySolution: subsolution conjunct | standing |
| IsStaticViscositySolution: supersolution conjunct | standing |
| subsolution: x : ℝⁿ | standing |
| subsolution: x ∈ univ | typing |
| subsolution: p : ℝⁿ | standing |
| subsolution: p ∈ frechetSuperdiffWithin univ vq x | standing |
| supersolution: x : ℝⁿ | standing |
| supersolution: x ∈ univ | typing |
| supersolution: p : ℝⁿ | standing |
| supersolution: p ∈ frechetSubdiffWithin univ vq x | standing |
| frechetSuperdiffWithin: ε : ℝ | standing |
| frechetSuperdiffWithin: 0 < ε | standing |
| frechetSuperdiffWithin: y eventually near x in univ | standing |
| frechetSubdiffWithin: ε : ℝ | standing |
| frechetSubdiffWithin: 0 < ε | standing |
| frechetSubdiffWithin: y eventually near x in univ | standing |


There is no project-defined structure or implicit coercivity field. The final range bound is a conclusion, not a hidden hypothesis. The relaxation from coercive H to continuous H has no extra binder; its validity and the n=0 extension are justified below under plan.md section 14, for the identified use of describing corrector examples.

## Independent proof and failure probes

The function is a continuous linear functional with differential innerSL ℝ q, so the Riesz gradient is q. At a differentiable function's Fréchet supergradient or subgradient, testing opposite infinitesimal directions forces the vector to equal q. Hence the viscosity tests reduce to H(q)-H(q)=0; this uses no continuity or coercivity of H. If q≠0, v_q(tq)=t||q||² is unbounded; if q=0 the range is {0}. In dimension zero the only q is zero and every conjunct remains true. This supplies the proof sketch for the admitted Euclidean generality, and shows why removing coercivity from these particular conjuncts is sound.

Body, carrier and characterization checks for the predicates pass: they are local differential inequalities on ℝⁿ with the two correct signs, their conjunction means a viscosity solution, and all continuity needed here is provided by the linear function. They are independent of representative choices and involve no `Classical.choose`. The total `gradient` is not a junk derivative: the first conjunct and the explicit continuous linear map prove differentiability everywhere. There are no integral, division, or unbounded-supremum fallbacks. Take n=1, H(p)=p² and q=1 for a nonconstant, nonzero, satisfiable example; take H≡0 to check the note's restriction on the informal nonuniqueness claim.

The only level in the target is the explicit H(q), depending on H and q; v_q depends only on q. No constant is allowed to depend on the evaluation point y. The source's nonuniqueness follows for positive dimension by choosing q₁,q₂ with H(q₁)≠H(q₂), which coercivity guarantees, and applying the target twice. This is limited formal coverage of the example, transparently stated in the note, rather than a false formal nonuniqueness claim. The known compact-support, scalar-duality, vector-space and weak-L¹ traps do not arise. No applicable source misprint is recorded for Example 5.9.

Verdict: PASS — the precisely scoped linear-corrector statement is correct and matches the note; nonuniqueness is not itself a conclusion of this Lean theorem.

## Mechanical checks and scope of verification

`mfg.py coherence` was run against an export whose input hash matches this tree. It reported no mechanical warning for this note, including no argument-free project `Prop` in the statement closure. Its sole global failure was the stale `docs/ledger.csv`; no ledger was rewritten. This is a source-and-statement audit with selected proof inspection, not a new build or kernel replay. No other comparison of this note or seeded-test answer was read. The premises-first process deviation disclosed above remains a limitation; a fresh independent reading is needed to satisfy that procedural requirement fully.

Form validation: `mfg.py audit-form` accepted this comparison. A whitespace-normalized textual comparison also found every audited theorem signature identical to its challenge target. Only the six requested comparison files were modified; no audit record or Git write command was run.
