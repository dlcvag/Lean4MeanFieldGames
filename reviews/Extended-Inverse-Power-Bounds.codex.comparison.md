# Fidelity comparison: Extended-Inverse-Power-Bounds

## Premises reconstructed before opening implementation or challenge files

All requested notes declare `sources: []` and explicitly claim project-lemma or project-definition status under `plan.md` section 7. There is no printed-source theorem to reconstruct or citation in `literature/` to verify; that directory is absent in this checkout. These are independent mathematical expectations for the declared project result, not a claim to have read a printed source. The note read included its generated signature; the implementation and challenge files had not yet been opened when this premises section was written.

For every β > 0 and continuous strictly increasing g on [0,∞), if there exists C0 > 1 bounding g(m) between C0⁻¹m^β-C0 and C0m^β+C0 for every m ≥ 0, there exists a uniform C > 1 bounding the inverse by shifted positive-part powers for all real z. C may depend on β,C0,g(0), never on z.

## Binder and definition-field inventory

Rows shared by several declarations apply separately to every occurrence. Nested quantifiers and the semantic fields of project bundles are included.

| Binder or hypothesis | Classification |
|---|---|
| g : ℝ → ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| β : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| hβ: 0 < β | ruled (plan.md section 7, project lemmas and definitions) |
| hg_cont: continuity on [0,∞) | ruled (plan.md section 7, project lemmas and definitions) |
| hg_mono: strict monotonicity on [0,∞) | ruled (plan.md section 7, project lemmas and definitions) |
| hg_growth: existential two-sided power bound | ruled (plan.md section 7, project lemmas and definitions) |
| Growth witness C0 : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| Growth condition 1 < C0 | ruled (plan.md section 7, project lemmas and definitions) |
| Growth variable m : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| Growth premise 0 ≤ m | ruled (plan.md section 7, project lemmas and definitions) |
| Growth lower inequality C0⁻¹ m^β − C0 ≤ g(m) | ruled (plan.md section 7, project lemmas and definitions) |
| Growth upper inequality g(m) ≤ C0 m^β + C0 | ruled (plan.md section 7, project lemmas and definitions) |
| Conclusion witness C : ℝ with 1 < C | ruled (plan.md section 7, project lemmas and definitions) |
| Conclusion variable z : ℝ | ruled (plan.md section 7, project lemmas and definitions) |
| extendedInverse selection: m ≥ 0 with g(m)=z, or zero | ruled (plan.md section 7, project lemmas and definitions) |

## Comparison and independent proof

`lean/MFG/Systems/ExtendedInverse.lean:322` and its challenge state precisely the note's bound with `(max (z-g(0)) 0)^(1/β)`. The growth witness is existential in Lean; fixing any such C0 gives the prose formulation. There is no omitted endpoint β=0: inversion of a power and 1/β require β>0.

Let t=max(z−g(0),0). If z≤g(0), the inverse and t vanish and the bounds are immediate. Otherwise m=extendedInverse g z exists by IVT and the lower growth bound's unboundedness. Set K=C0+abs(g(0))+1. The growth inequalities imply t/C0≤m^β+K/C0 and m^β≤C0*t+C0*K. Taking positive 1/β powers and using (a+b)^(1/β)≤2^(1/β)(a^(1/β)+b^(1/β)) yields the two bounds after enlarging one constant.

The inspected proof explicitly sets a2=2^(1/β)*C0^(1/β), c0=2^(1/β)*(C0*K)^(1/β)+(K/C0)^(1/β)+1 and C=max(max(a2,c0)+1,max(a2,2)). Thus its witness depends only on β,C0,g(0), as the note promises, even though the bare existential signature alone would allow dependence on all of g. It is independent of z and m.

Nonvacuity: g(m)=m, β=1, C0=2 works. β>0 and C0,C>1 exclude division by zero; all power bases in the conclusions are nonnegative, including t=0, where the positive exponent gives 0. The choice fallback is excluded above g(0) by the derived unboundedness and continuity. No junk integral or derivative, arbitrary hidden constant, weak replacement target, compact-support, L∞-duality or L1-compactness issue occurs.

## Mechanical checks and audit scope

`mfg.py coherence` was run without `--write`. The book fragment does not match this note. It reported stale ledger/book output elsewhere in this working tree and a global inventory of 476 upstream declarations without notes. It printed no argument-free Prop warning for this statement. The definitions inspected here have genuine parameters and no hidden assumed theorem. Those generated-output findings do not alter the current mathematical contract; no generated file was changed. This is a source-text fidelity audit, not a new build, kernel replay, or recorded approval. No other comparison was read.

Verdict: PASS — the current mathematical Statement agrees with the inspected declaration(s), with the qualifications above.
