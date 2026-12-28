# Fidelity comparison: Mollifier-Tendsto-Lp

Audit by codex, 2026-12-09. Source files were inspected under `literature/` in the shared main checkout;
this worktree has no literature directory. No other system comparison was read.
Citation discovery displayed source references and Fidelity excerpts from the notes
before this reconstruction; complete note reading followed the reconstruction.
This is a procedural limitation relative to the requested source-before-note order.

## Source premises reconstructed before opening implementation or challenge

Brezis (2011), Theorem 4.22, printed p.109: for every real
f∈Lᵖ(Rᴺ), 1≤p<∞, and every mollifier sequence as defined on p.108,
ρ_n*f→f in Lᵖ. Each kernel is C_c^∞, nonnegative, integral one,
and supported in the closed radius-1/n ball, n≥1. Proposition 4.20,
p.107, gives smoothness for locally integrable f; Young's Theorem 4.15,
p.104, gives membership and ||ρ_n*f||_p≤||ρ_n||₁||f||_p=||f||_p.
There is no universal convergence rate. The theorem does not assert
norm convergence at p=∞ (a step function provides a counterexample).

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
| p : ℝ≥0∞ | source |
| hp_one : 1 ≤ p | source |
| hp_top : p ≠ ∞ | source |
| f : ℝᵈ → ℝ | source |
| hf : MemLp f p volume | source |
| x : ℝᵈ in convolution-error function | typing |

## Source against note; note against Lean

The note accurately separates Theorem 4.22's strong convergence from Proposition
4.20's smoothness and Young's Theorem 4.15's membership and norm estimate.
Its Statement lists all four actual conjuncts of the Lean target. The kernel
premises are Brezis's standing definition, with only the index shift n↦n+1.
The upper endpoint is expressly discussed and correctly excluded for the combined
claim: continuous approximants cannot converge in essential supremum norm to
a jump function. p=1 is included, and no extra measurability or symmetry premise
has been added. The mathematical target is the Euclidean case even though its
implementation delegates to a more general Haar-measure theorem; that proof
choice changes neither this statement nor its hypotheses.

Proof check: finite-p MemLp with p≥1 implies local integrability; each kernel
is smooth and compactly supported, yielding smooth convolution at every point.
Young gives membership and a contraction relative to ||f||_p because ||ρ_n||₁=1.
Approximate f by continuous compactly supported g. The preceding uniform-on-compacts
estimate and a common compact support control the middle term for g; two Young
bounds control f−g. This proves the asserted strong convergence without any
weak-compactness assertion for bounded L¹ sequences.

## Definitions, dependence and traps

Body/carrier: PASS, eLpNorm is the extended-real Lᵖ seminorm of scalar functions
on Euclidean volume, finite here by MemLp. The convergence target is 0 in
ENNReal, equivalent to the usual real-norm convergence on these finite values.
Representative independence: PASS, translation preserves null sets, so convolution
with a fixed integrable smooth kernel and the Lᵖ errors are invariant under a.e.
changes of f. Characterization: PASS, the target asserts norm convergence itself,
not an integral identity which could be zero by default. Arbitrary choice: PASS,
no choice-defined approximation replaces the given ρ sequence.

Local integrability makes the convolution integrand integrable for every x:
the kernel is bounded and supported on a compact set, and the translated f is
integrable there. Normalization is therefore genuine. n+1 is strictly positive.
No derivative of a rough f is taken. Standard bump kernels and f=0 (or a nonzero
smooth compactly supported f) satisfy the premises. Dimension zero is harmless.
Thresholds depend on p,f,ρ and the tolerance; no uniform rate is asserted.
The note's step-function endpoint example is correct: any continuous approximant
to 1_[0,∞) has essential uniform error at least 1/2. No assertion identifies
(L∞)* with L¹; no unsupported vector-valued extension is present.

Minor wording caution: the front-matter phrase “nonincreasing Lᵖ norm” should
be read as the displayed contraction ||ρ_n*f||_p≤||f||_p, not monotonicity in n.
The Statement makes only that contraction claim, which is what has been audited;
arbitrary unrelated admissible kernels need not give a monotone norm sequence.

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
