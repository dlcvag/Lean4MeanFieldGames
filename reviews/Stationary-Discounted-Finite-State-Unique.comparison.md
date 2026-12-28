# Fidelity comparison: Stationary-Discounted-Finite-State-Unique

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

The cited Gomes–Mohr–Souza (2013) source is absent from literature/; its hypotheses and claimed section correspondence cannot be verified. The available Ferreira–Gomes–Üçer manuscript, literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, explicitly says in the introduction that uniqueness requires separate analysis and is not pursued here. It studies existence of continuum torus solutions under monotonicity, growth and coercivity. Consequently no finite-state uniqueness theorem, nor its precise quantifiers, may be attributed to that manuscript. Independently, a finite-state result should require β>0, Markov rates with row sums zero and off-diagonal nonnegativity, compatibility of rates with a concave Hamiltonian convention, and strict monotonicity of coupling; positivity of a distribution cannot be assumed at every state without stating it.

Verdict: FAIL — The uniqueness theorem is mathematically sound, but its purported source match cannot pass: the finite-state source is unavailable and the available FGU source explicitly does not pursue uniqueness.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| ι : Type* | typing | State carrier |
| [Fintype ι] | typing | Finite sums |
| β : ℝ | typing | Discount parameter |
| hβ : 0<β | source | Positive discount convention explicitly explained in available FGU introduction |
| H | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| Q | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| F | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| m₀ | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| u₁ | typing | Vectors being compared |
| m₁ | typing | Vectors being compared |
| u₂ | typing | Vectors being compared |
| m₂ | typing | Vectors being compared |
| hSol1 | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hSol1: ∀ i, 0≤m1_i | standing | Nonnegative distribution |
| hSol1: ∑i m1_i=1 | standing | Mass one |
| hSol1: HJB equation at every i | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hSol1: discounted master equation at every i | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hSol2 | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hSol2: ∀ i, 0≤m2_i | standing | Nonnegative distribution |
| hSol2: ∑i m2_i=1 | standing | Mass one |
| hSol2: HJB equation at every i | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hSol2: discounted master equation at every i | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hMarkov | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hMarkov: ∀ p,j,i, j≠i→0≤Q_j(p)_i | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis; off-diagonal positivity |
| hMarkov: ∀ p,j, ∑i Q_j(p)_i=0 | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis; row sum zero |
| hConvex: ∀ j,p₁,p₂, supporting inequality with −Q_j(p₁) | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hMono : IsStrictlyLasryLionsMonotoneOn (ProbSimplex ι) F | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| hMono: m₁ in simplex | standing | First comparison probability distribution |
| hMono: m₂ in simplex | standing | Second comparison probability distribution |
| hMono: m₁≠m₂ | source | Strict-monotonicity convention requires distinct arguments |
| hMono: positive coupling pairing | excess | No verified matching source/ruling: cited finite-state article absent; continuum source does not state this discrete hypothesis |
| stateDiff: i | typing | Origin index |
| stateDiff: j | typing | Coordinate index; u_j−u_i |

## Source → note → Lean

Read `lean/MFG/Uniqueness/FiniteState.lean:219` and every relevant predicate in `lean/MFG/Spec/FiniteState/Basic.lean`. No challenge is supplied. The note accurately states the signature and the two equalities in the conclusion. In particular hMarkov really supplies each row's off-diagonal nonnegativity and row sum zero even though its syntax quantifies one common p at a time: instantiate p separately for each row as needed. `hConvex` is the subgradient inequality for a convex H with subgradient −Q. This resolves the sign-convention question in the source-first notes: a minimization Hamiltonian convention would have the opposite sign, and must be translated before comparison. The explicitly written inequality is the authoritative mathematical condition.

Neither cited source authenticates this theorem as currently documented. Gomes–Mohr–Souza (2013) is absent locally. Ferreira–Gomes–Üçer explicitly states that uniqueness is not pursued, and its model is a continuum equation, not this discrete system. The statement may be a useful project consequence; section 7 requires the corresponding honest no-printed-source disclosure and `project-lemma` tag, which are absent. The excess classifications are failures of verified provenance/ruling, not claims that those hypotheses are mathematically unreasonable. A proposal file is not a person's recorded ruling.

## Independent proof and distinguishing examples

Set δu=u₁−u₂ and δm=m₁−m₂. Subtract the master equations, test by δu, use row sums zero to replace δu_i by δu_i−δu_j, and subtract the HJB equations tested by δm. The result is
⟨F(m₁)−F(m₂),δm⟩=−∑j m₁_j B_j(p₁,p₂)−∑j m₂_j B_j(p₂,p₁),
where B_j(p,q)=H_j(q)−H_j(p)+Q_j(p)·(q−p)≥0. Nonnegativity of m₁,m₂ makes the pairing nonpositive. Strict monotonicity forces m₁=m₂. At a state maximizing δu, the off-diagonal coordinates of Δu₁−Δu₂ are nonpositive; hConvex at p₂ with Q(p₂)≥0 off diagonal gives H(p₁)−H(p₂)≥0. The HJB difference then gives β max δu≤0. Reverse the roles to get equality. The finite state type is nonempty whenever a simplex solution exists, so a maximum is available without an extra assumption. This proves full u uniqueness, including unpopulated states, without strict convexity or strictly positive density.

A concrete separating example from the only available source's fixed setting is a two-state game with β=2, H=Q=0, F(m)=m, m₀=(1,0), m=(1,0), u=(1/2,0). It satisfies every audited hypothesis; the solution is unique, has a zero-population state, arbitrary finite-state indexing and non-unit discount. It is not the continuum unit-discount/uniform-inflow theorem asserted as the matching source. This is a counterexample to treating the source statement and audited quantifiers as identical, not a refutation of the proved uniqueness implication.

A second stress test checks the genuinely necessary Markov condition. Remove it, take β=1, m=m₀=(1,0), Q₀=(0,0), Q₁=(−1,1), H₀=0, H₁(p)=p₀−p₁ and F(m)=m−(1,0). The supporting inequality is equality, F is strictly monotone, and every u=(0,a) solves both equations. Thus u is not unique at the unpopulated state. The actual hMarkov excludes exactly this example; the theorem has not forgotten that trap.

No constants or witnesses are asserted in the conclusion, only equality for two fixed solutions of the same data. H=Q=0, F=id, β=1 and u=m=m₀ is a genuine non-vacuity example on any nonempty finite type. No junk integrals, derivatives, divisions, nonmeasurable representatives or L¹ compactness arguments occur. The theorem is not weak; the failed verdict concerns the documentary source contract. The note's claimed outside-Spec location is stale and is not used as a mathematical objection.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. The five FGU/GPSM task-status warnings are unrelated to this note; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No warning specific to this statement was printed. I inspected the project predicates and their fields; there is no assumed argument-free Prop in this closure. This audit did not rebuild Lean, run audit/approval commands, or read another comparison.
