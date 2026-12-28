# Fidelity comparison: Comparison-With-Static-Lipschitz-Function

## Source premises and quantifiers

Tran, literature/books/Tran2021/chapter-periodic.tex:800–845: H is continuous, spatially periodic and uniformly coercive; fix any p in R^n. The Cauchy solution w has initial value zero. A Lipschitz periodic cell solution v solves H(y,p+Dv)=Hbar(p). With C=||v||∞, comparison gives v-Hbar(p)t-C ≤ w ≤ v-Hbar(p)t+C for every y and t>0. The result printed as Theorem 4.12 is uniform convergence w/t→-Hbar(p), not the auxiliary comparison itself. In chapter1-HJ.tex:999–1017, Remark 1.21(3) compares static solutions with a Lipschitz solution under H in BUC(R^n×B(0,R)) for every R>0. BUC includes boundedness and uniform continuity. Neither passage prints the proposed general time-dependent/static comparison. Its independent justification must therefore be checked as a project lemma; periodicity supplies slab uniform continuity in the cited application.

Process disclosure: the initial citation lookup opened the note, including its generated signature, before this source reconstruction was written. This does not satisfy the requested premises-first reading order. The source reconstruction above was written before opening the corresponding project Lean implementation and challenge. No other comparison of this note was read.

## Source against note; note against Lean

The note accurately labels the claim a project lemma, rather than Theorem 4.12 itself or a literal restatement of Remark 1.21. It records the change from bounded uniformly continuous Hamiltonians on slabs to uniformly continuous Hamiltonians, and from periodic solutions to bounded functions on Euclidean space. The source's separated barriers are recovered with G(y,q)=H(y,p+q), c=Hbar(p), ψ=v and C=||v||∞. Periodicity and continuity imply slab uniform continuity: translate nearby spatial pairs together into a fixed enlarged cell and apply compact uniform continuity there. Coercivity alone would not suffice; G(y,q)=y²+q² shows that distinction.

The signatures at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:81` and `:514` agree with the two targets at `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianLargeTime.lean:41` and `:67`, including the signs of c and C. The time domain of the PDE is (0,T), continuity and boundedness are on [0,T], and the conclusion quantifies over [0,T). There is no condition C≥0 and none is needed. The second statement changes both the time-dependent and static viscosity inequalities, as required. No extra coercivity or periodicity bundle is actually a binder of these statements.

## Binder table

Each of the following two tables lists the binders of that theorem separately. The ruled rows are the explicitly identified Euclidean auxiliary comparison permitted by plan.md section 14, with its independent argument below. They are not claimed to be printed assumptions of Theorem 4.12.

### Comparison with a static supersolution

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (including zero dimension) | ruled (plan.md section 14) |
| L : ℝ≥0, the given Lipschitz constant | source |
| T : ℝ, finite time horizon | ruled (plan.md section 14) |
| c : ℝ, stationary equation level | source |
| C : ℝ, arbitrary initial shift | ruled (plan.md section 14) |
| hT : 0 < T | ruled (plan.md section 14) |
| G : ℝⁿ → ℝⁿ → ℝ, autonomous Hamiltonian | ruled (plan.md section 14) |
| hG_uc : uniform continuity on every positive-radius momentum slab | ruled (plan.md section 14) |
| R : ℝ, universally quantified inside hG_uc | source |
| 0 < R inside hG_uc | source |
| u : ℝ × ℝⁿ → ℝ | ruled (plan.md section 14) |
| ψ : ℝⁿ → ℝ | source |
| hu_cont : ContinuousOn u ([0,T] × ℝⁿ) | ruled (plan.md section 14) |
| hu_bdd : bounded range of u on [0,T] × ℝⁿ | source |
| hψ_bdd : bounded range of ψ | source |
| hψ_lip : LipschitzWith L ψ | source |
| hu_sub : viscosity subsolution on (0,T) | ruled (plan.md section 14) |
| hψ_sup : static viscosity supersolution of G-c=0 | ruled (plan.md section 14) |
| hinit : ∀ x, u(0,x) ≤ ψ(x)+C | source |
| x inside hinit, arbitrary spatial point | source |
| t : ℝ in the conclusion | source |
| t ∈ [0,T) in the conclusion | ruled (plan.md section 14) |
| x : ℝⁿ in the conclusion | source |


### Comparison with a static subsolution

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ (including zero dimension) | ruled (plan.md section 14) |
| L : ℝ≥0, the given Lipschitz constant | source |
| T : ℝ, finite time horizon | ruled (plan.md section 14) |
| c : ℝ, stationary equation level | source |
| C : ℝ, arbitrary initial shift | ruled (plan.md section 14) |
| hT : 0 < T | ruled (plan.md section 14) |
| G : ℝⁿ → ℝⁿ → ℝ, autonomous Hamiltonian | ruled (plan.md section 14) |
| hG_uc : uniform continuity on every positive-radius momentum slab | ruled (plan.md section 14) |
| R : ℝ, universally quantified inside hG_uc | source |
| 0 < R inside hG_uc | source |
| u : ℝ × ℝⁿ → ℝ | ruled (plan.md section 14) |
| ψ : ℝⁿ → ℝ | source |
| hu_cont : ContinuousOn u ([0,T] × ℝⁿ) | ruled (plan.md section 14) |
| hu_bdd : bounded range of u on [0,T] × ℝⁿ | source |
| hψ_bdd : bounded range of ψ | source |
| hψ_lip : LipschitzWith L ψ | source |
| hu_sup : viscosity supersolution on (0,T) | ruled (plan.md section 14) |
| hψ_sub : static viscosity subsolution of G-c=0 | ruled (plan.md section 14) |
| hinit : ∀ x, ψ(x)-C ≤ u(0,x) | source |
| x inside hinit, arbitrary spatial point | source |
| t : ℝ in the conclusion | source |
| t ∈ [0,T) in the conclusion | ruled (plan.md section 14) |
| x : ℝⁿ in the conclusion | source |


### Expanded project predicates

There is no project-defined structure hiding extra fields. These predicates are quantified test inequalities; their internal binders and hypotheses are listed below, for each polarity. In this application Ω=univ and I=(0,T) are open, so relative and ambient tests coincide.

| Binder or hypothesis | Classification |
|---|---|
| IsViscositySubsolution: test φ : ℝ×ℝⁿ → ℝ | standing |
| IsViscositySubsolution: ContDiff ℝ 1 φ | standing |
| IsViscositySubsolution: t₀ : ℝ | standing |
| IsViscositySubsolution: t₀ ∈ (0,T) | standing |
| IsViscositySubsolution: x₀ : ℝⁿ | standing |
| IsViscositySubsolution: local maximum of u-φ | standing |
| IsViscositySupersolution: test φ : ℝ×ℝⁿ → ℝ | standing |
| IsViscositySupersolution: ContDiff ℝ 1 φ | standing |
| IsViscositySupersolution: t₀ : ℝ | standing |
| IsViscositySupersolution: t₀ ∈ (0,T) | standing |
| IsViscositySupersolution: x₀ : ℝⁿ | standing |
| IsViscositySupersolution: local minimum of u-φ | standing |
| IsStaticViscositySupersolution: x : ℝⁿ | standing |
| IsStaticViscositySupersolution: x ∈ univ | typing |
| IsStaticViscositySupersolution: p : ℝⁿ | standing |
| IsStaticViscositySupersolution: p ∈ frechetSubdiffWithin univ ψ x | standing |
| IsStaticViscositySubsolution: x : ℝⁿ | standing |
| IsStaticViscositySubsolution: x ∈ univ | typing |
| IsStaticViscositySubsolution: p : ℝⁿ | standing |
| IsStaticViscositySubsolution: p ∈ frechetSuperdiffWithin univ ψ x | standing |
| frechetSubdiffWithin: ε : ℝ | standing |
| frechetSubdiffWithin: 0 < ε | standing |
| frechetSubdiffWithin: y eventually in 𝓝[univ] x | standing |
| frechetSuperdiffWithin: ε : ℝ | standing |
| frechetSuperdiffWithin: 0 < ε | standing |
| frechetSuperdiffWithin: y eventually in 𝓝[univ] x | standing |


## Independent justification, definitions, and failure probes

For the upper estimate, suppose there is a positive gap at (t₁,x₁), t₁<T. Maximize u(t,x)-ψ(y)+ct-C-|x-y|²/δ²-δ(|x|²+|y|²)-ηt-κ exp(λ(t-T)). Boundedness gives a maximum in space, continuity gives attainment, and κ,λ can keep the value positive at the violating point and exclude t=T. Initial order and Lipschitz continuity of ψ exclude t=0 for small δ. Varying y bounds the shared doubling momentum using L; the localization momenta tend to zero. Thus the two momenta remain in a fixed ball, and (x,p_x)-(y,p_y) tends to zero. The time-dependent subsolution inequality has a strict η contribution, whereas the static supersolution gives G(y,p_y)≥c. Slab uniform continuity contradicts this positive gap. No uniform continuity of u or boundedness of G is used. The lower estimate follows by replacing (u,ψ,c,G) with (-u,-ψ,-c,(y,q)↦-G(y,-q)). This proves the generalization used in the ruled rows, including the one-point spatial space when n=0. Its identified use is the first proof of the effective-Hamiltonian large-time result, which actually calls these lemmas at lines 637 onward.

`lean/PDEBase/Spec/HamiltonJacobi/Viscosity.lean:56` and `:75` differentiate C¹ tests, never an arbitrary u. The spatial linear functional is sent through the inverse Riesz isometry, not evaluated at a fixed vector or discarded. The static predicates at `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:73` and `:86` test the correct Fréchet differential with the correct inequality. Continuity omitted from those predicates is supplied by hu_cont and the Lipschitz property. The epsilon definitions of the differentials have no zero-denominator issue and correctly characterize their source tests on univ; they involve no choice of representatives or arbitrary witness. Neither an integral nor an extremum totalized to zero occurs in the conclusion.

A nontrivial satisfiable instance is G(y,q)=||q||²+k, ψ=0, c=k, u(t,y)=-kt and C=0, for any real k and positive T. It gives equality in both estimates and is bounded on the finite strip. All constants L,T,c,C are inputs, not witnesses chosen after t or x; the bound holds simultaneously for all admissible t,x. Compact support, L∞ duality, vector-target compactness and weak L¹ subsequence traps are inapplicable. The finite-time auxiliary scope is explicit and does not replace the separate large-time theorem.

Verdict: PASS — the mathematical statement and its explicitly declared project-lemma scope agree; the reading-order limitation is recorded above.

## Mechanical checks and scope of verification

`mfg.py coherence` was run against an export whose input hash matches this tree. It reported no mechanical warning for this note, including no argument-free project `Prop` in the statement closure. Its sole global failure was the stale `docs/ledger.csv`; no ledger was rewritten. This is a source-and-statement audit with selected proof inspection, not a new build or kernel replay. No other comparison of this note or seeded-test answer was read. The premises-first process deviation disclosed above remains a limitation; a fresh independent reading is needed to satisfy that procedural requirement fully.

Form validation: `mfg.py audit-form` accepted this comparison. A whitespace-normalized textual comparison also found every audited theorem signature identical to its challenge target. Only the six requested comparison files were modified; no audit record or Git write command was run.
