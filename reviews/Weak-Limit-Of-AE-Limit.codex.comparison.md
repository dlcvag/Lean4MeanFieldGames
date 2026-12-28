# Fidelity comparison: Weak-Limit-Of-AE-Limit

Auditor: codex. Date: 2026-12-04.

## Premises reconstructed before reading Lean

Read literature/books/foundations/Brezis2011.pdf, Chapter 4 exercise convention on printed p. 118, Exercise 4.16(1) on p. 123 (PDF p. 138, visually checked), and the solution on p. 398. Omega is sigma-finite, functions are real measurable functions modulo a.e. equality, and 1<p<infinity. For every sequence f_n in L^p with ONE finite uniform L^p bound, and every a.e. pointwise limit f, conclude f is in L^p and f_n converges to f in sigma(L^p,L^{p'}). In particular, for EVERY g in L^{p'}, the integrals of f_n*g tend to the integral of f*g. No finite total measure is assumed. The p=infinity case is not in this exercise; if added, its natural conclusion is the L^1-tested topology (weak-*), not the full Banach weak topology.

The source reconstruction above was written before opening the note Statement, production Lean, or challenge. Only citation and Fidelity metadata was consulted to locate the sources. No other comparison was read.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe `u_1` | typing |
| `α : Type u_1` | source |
| `MeasurableSpace α` implicit instance | standing |
| `μ : Measure α`, no sigma-finiteness hypothesis | ruled (plan.md section 14, general measures; independent proof below) |
| `p : ℝ≥0∞`, allowing infinity | ruled (plan.md section 14, endpoints; docs/SPEC_CHANGES.md, 30 November 2026 AeLimits entry) |
| `q : ℝ≥0∞` | source |
| `ENNReal.HolderConjugate p q` | source |
| Its sole `HolderTriple` field: `p⁻¹ + q⁻¹ = 1` | source |
| `hp : 1 < p` | source |
| `f : ℕ → α → ℝ` | source |
| `f₀ : α → ℝ` | source |
| `hf : ∀ n, MemLp (f n) p μ` | source |
| `n : ℕ` in membership, uniform bound, and convergence | typing |
| `hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) p μ ≤ ofReal C` | source |
| `C : ℝ` existential inside `hbdd`, uniform in n | source |
| `hae`: a.e. pointwise sequential convergence to `f₀` | source |
| `x : α` quantified almost everywhere in `hae` | source |
| `g : α → ℝ` universally quantified in the conclusion | source |
| `MemLp g q μ` restricting the test functions | source |
| `x : α` bound inside each integral | typing |

## Source, note, and Lean comparison

Verdict: PASS

The finite-exponent content is Brezis Exercise 4.16(1). The note discloses removal of sigma-finiteness and addition of p=∞, and its Statement explicitly defines the latter as σ(L∞,L¹) convergence. The title's word “weakly” is thus disambiguated in the mathematical Statement; the note does not assert convergence against the entire dual of L∞. The extension is recorded in `docs/SPEC_CHANGES.md`, 30 November 2026, and permitted by plan.md section 14. The bibliography key's “2010” suffix does not indicate a different edition: its year field is 2011.

`memLp_and_weakly_tendsto_of_ae_tendsto` in `lean/AnalysisBase/Lp/AeLimits.lean` and its independent challenge in `Challenges/AnalysisBase/Lp/AeLimits.lean` match the Statement: a.e. convergence, membership and a uniform finite bound for every sequence term, and BOTH membership of the limit and convergence against every L^q test. Exported statement values agree. Functions are real-valued, as in Brezis Chapter 4. A.e. measurability of the limit follows from the hypothesis, rather than being an omitted extra assumption.

Independent proof for arbitrary μ: a.e. limits of these scalar a.e. measurable functions are a.e. measurable. Fatou gives ||f₀||_p≤C for finite p; the same bound for the essential supremum follows pointwise outside the union of countably many null sets when p=∞. For finite p>1, on every measurable finite-measure set S the L^p bound gives uniform absolute continuity of L¹ integrals by Hölder: ∫_A|f_n|≤C μ(A)^(1−1/p). A.e. convergence plus this estimate implies L¹ convergence on S. Thus pairings converge against simple functions supported on finite-measure sets. Such functions are dense in L^q for 1≤q<∞ on ANY measure space: truncate a given integrable |g|^q above and away from zero, making its nonzero support finite in measure, then approximate by simple functions. Hölder bounds the error uniformly by 2C||g−s||_q. No exhaustion of the whole space or sigma-finiteness is needed. At p=∞, q=1, dominated convergence directly applies to (f_n−f₀)g with bound 2C|g|. This proves precisely the advertised generalization.

## Definitions, dependence, and traps

`HolderConjugate` abbreviates the upstream one-field proposition `HolderTriple p q 1`, with field p⁻¹+q⁻¹=1, not a bundled theorem about convergence. Together with p>1 this forces q<∞ and includes p=∞,q=1. Pinned `eLpNorm` is infinity for functions lacking a.e. strong measurability; `MemLp` is `eLpNorm < ∞`. The bound uses `ENNReal.ofReal C`, always finite. A negative C collapses the bound to zero and forces zero a.e. functions, rather than permitting unbounded ones; one can replace it by max(C,0). The same C works for all n. The conclusion has no new constants, and the testing quantifier is universal, with convergence cutoffs allowed to depend on g and the sequence.

Hölder makes every f_n*g and f₀*g integrable, so none of the displayed integrals uses Lean's nonintegrable-zero fallback. A.e. modifications do not change `MemLp`, the hypotheses, or any pairing; there is no choice of a representative affecting the claim. There are no project-defined structures or predicates in the statement closure. No derivative or division-by-zero definition is used; the infinity conjugacy convention is explicit and correct.

Nonvacuity: on (0,1), f_n(x)=1/(n+1) and f₀=0 work at every admitted p, including infinity. The zero sequence works for every μ. Excluding p=1 is essential: f_n=n 1_(0,1/n) has L¹ norm 1 and tends a.e. to zero, but pairing with g=1 does not tend to zero. At p=∞, a.e. bounded convergence does not imply full Banach weak convergence: in ℓ∞ on counting measure, f_n(k)=1 for k≥n tends pointwise to zero and is uniformly bounded, while a norm-one extension of the ordinary limit functional takes every f_n to 1. The actual L¹-tested conclusion avoids that trap. No finite total measure, unsupported vector-valued target, or compact-support inference is imposed. The entire claimed pairing-convergence result is proved, not a subsequence surrogate.

## Mechanical checks and audit scope

Ran the implementation of `mfg.py coherence` with writes disabled and a guard refusing any stale-export rebuild. The export was current. There are no coherence warnings or failures for this statement, including no argument-free project `Prop` in its definition closure. Coherence's sole global failure was an out-of-date built book edition; this does not concern this statement. Inspected the actual statement and its local definition closure, not just the displayed status. No new build, audit record, approval, review command, or git write was performed. No other system's comparison or seeded-test fixture was read. The comparison is a fidelity judgment, not a new kernel-replay receipt.
