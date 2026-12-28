# Fidelity comparison: Convolution-Uniform-Convergence-On-Compacts

Audit by codex, 2026-12-09. Source files were inspected under `literature/` in the shared main checkout;
this worktree has no literature directory. No other system comparison was read.
Citation discovery displayed source references and Fidelity excerpts from the notes
before this reconstruction; complete note reading followed the reconstruction.
This is a procedural limitation relative to the requested source-before-note order.

## Source premises reconstructed before opening implementation or challenge

Brezis (2011), §4.4, Proposition 4.21, printed pp.108–109:
fix arbitrary continuous f:Rᴺ→R and any mollifier sequence ρ_n
(n≥1). Standing definition on p.108: each ρ_n is smooth, compactly
supported in the closed ball of radius 1/n, nonnegative everywhere,
and has integral one. For every compact K and ε>0 there is N,
depending on f,K,ε and the sequence, such that all n≥N satisfy
sup_K |ρ_n*f−f|<ε. Proposition 4.20, p.107, additionally gives smoothness
for a smooth compactly supported kernel and locally integrable f.
Neither boundedness nor compact support of f is assumed.

## Binder and hypothesis classification

Rows cover explicit and implicit parameters, nested hypotheses, and quantified conclusion witnesses. Repeated binders across the named targets have the same classification unless distinguished below. There are no additional project-defined structure fields hidden in these signatures.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| ρ : ℕ → ℝᵈ → ℝ | source |
| hρ_smooth : every ρ n is C∞ | standing |
| hρ_supp : tsupport (ρ n) lies in closed radius-1/(n+1) ball | standing |
| hρ_int : integral of each ρ n equals 1 | standing |
| hρ_nonneg : every ρ n x ≥ 0 | standing |
| n : ℕ in the kernel assumptions and conclusions (source n≥1 reindexed) | typing |
| x : ℝᵈ in nonnegativity and kernel normalization | typing |
| f : ℝᵈ → ℝ | source |
| hf : Continuous f | source |
| K : Set ℝᵈ | source |
| hK : IsCompact K | source |
| ε : ℝ in the final convergence conjunct | source |
| 0 < ε | source |
| n : ℕ eventually in the final convergence conjunct | source |
| x : ℝᵈ in the final convergence conjunct | source |
| x ∈ K | source |

## Source against note; note against Lean

Brezis Proposition 4.21 supplies exactly the arbitrary continuous f and compact-K
uniform convergence; Proposition 4.20 supplies the additional smoothness.
The note correctly attributes them separately. The normalized-kernel assumptions
are the standing mollifier definition on printed p.108 (visually checked: the
ball has an overbar). Indexing n from zero replaces 1/n by 1/(n+1) and changes
nothing. There is no symmetry, scaled-single-kernel requirement, boundedness or
compact support of f. The two uniform-convergence conjuncts are equivalent
formulations, not distinct rates. Every production binder matches the challenge.

Independent check: closed bounded balls in finite-dimensional Euclidean space
are compact, so each smooth kernel has compact support. Smooth convolution with
locally integrable f is smooth. On K plus the unit ball, f is uniformly continuous;
for sufficiently small kernel radius, |f(x−y)−f(x)| is uniformly small for x∈K.
Integrating against the nonnegative mass-one kernel gives the claimed bound.
This also verifies there is no stronger hidden hypothesis on f.

## Definitions, witnesses, vacuity and traps

Body and carrier: PASS, real scalar convolution against Euclidean volume,
C∞ in Mathlib's ℕ∞ convention, ordinary compact sets and uniform convergence.
Representative independence: PASS, f is a genuine continuous function; altering
it on a null set while preserving continuity cannot change it. Kernel integrals
are actual integrals since the kernels are continuous and compactly supported.
For every x the convolution integrand is also continuous with compact support,
so no zero fallback is used. Characterization and arbitrary choice: PASS, the
convolution is canonical and is not an arbitrary chosen approximation.

The eventual threshold may depend on ρ,f,K,ε. There is no uniform rate over all
continuous functions. Standard nonnegative normalized bump kernels witness the
premises, with e.g. f(x)=‖x‖²; K empty is harmless. In dimension zero take the
mass-one function on the one-point space. Every denominator n+1 is positive.
No quotient-support trap, L¹ weak compactness, L∞ duality or vector completeness
issue occurs. This is the full uniform-on-compacts statement, with smoothness
added from its correctly cited companion result. The bibliography key ending
in 2010 resolves to the 2011 Brezis book, so the date in the note is correct.

## Mechanical and scope checks

`python3 tools/mfg.py coherence` returned “1078 notes, 0 problems”. It printed no warning for this note or its statement closure, including no nullary Prop warning. The five unrelated warnings concern open tasks FGU-MAIN-CONGESTION, FGU-MAIN-SIMPLE-POWER, GPSM15-PARAMETER-LEMMA, GPSM15-PARAMETER-REMARK and GPSM16-PARAMETER-LEMMA; none concerns these declarations. The aggregate notice about 426 undocumented upstream declarations is not a statement-specific warning.

The production signatures and corresponding challenge signatures were compared as text and agree exactly. This is a fidelity audit, not a fresh kernel replay or build. No other comparison or seeded-test fixture was consulted.

Verdict: PASS

Reason: the stated mathematical conclusions match the note and challenge, with
source differences disclosed and justified above; no excess assumption, false
quantifier, or junk-value weakening was found. The procedural caveat above
limits the audit process, not this mathematical verdict.

Form validation: `mfg.py audit-form` was run on this comparison; its final result
is recorded with the batch validation.
