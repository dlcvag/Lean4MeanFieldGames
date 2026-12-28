# Fidelity comparison: Weak-Limit-Of-L1-Limit

Auditor: codex (OpenAI), 2026-12-05.

## Source premises

Source premises reconstructed from literature/books/foundations/Brezis2011.pdf,
Exercise 4.16(2), printed p.123, with Chapter 4's σ-finite measure setting:
1<p<∞; (f_n) is a sequence of real Lp functions with one finite uniform
Lp norm bound; f is measurable and ||f_n-f||_1 tends to zero. For every
L^{p'} test function the integral pairing tends to its pairing with f,
and f belongs to Lp. This is weak convergence σ(Lp,L^{p'}).
The source does not include p=∞ in this exercise; at that endpoint testing
against L1 would mean weak-* convergence, not the full Banach weak topology.

Reading-order disclosure: a citation-locating extraction of the Fidelity section also displayed the generated Lean signature before this source reconstruction was written. I have independently checked the source above; this was a procedural deviation from the requested premises-first order. No challenge or production Lean file had been opened then.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| Universe level | typing |
| α : Type | standing |
| MeasurableSpace α | standing |
| μ : Measure α, with no σ-finiteness assumption | ruled (plan.md section 14, general measures; proof below) |
| p : ENNReal, including ∞ | ruled (docs/SPEC_CHANGES.md, 30 November 2026 AeLimits endpoint entry; plan.md section 14) |
| q : ENNReal | source |
| ENNReal.HolderConjugate p q | source |
| hp : 1 < p | source |
| f : ℕ → α → ℝ | source |
| f₀ : α → ℝ | source |
| hf : every f n belongs to Lp | source |
| n : ℕ in hf | source |
| hbdd : existence of a finite uniform norm bound | source |
| C : ℝ existentially bound in hbdd | source |
| n : ℕ in hbdd | source |
| eLpNorm (f n) p μ ≤ ENNReal.ofReal C | source |
| hf₀ : AEStronglyMeasurable f₀ μ | source |
| hL1 : eLpNorm (f n-f₀) 1 μ tends to 0 | source |
| n : ℕ in hL1 | source |
| g : α → ℝ in conclusion | source |
| MemLp g q μ | source |
| n : ℕ in the sequence of pairings | source |
| x : α in each integral | typing |

The statement uses no project structures. Holder conjugacy is the upstream
reciprocal-exponent relation; together with p>1 it gives 1≤q<∞, including
q=1 at p=∞. No unspecified custom bundle hides integrability or the conclusion.

## Source against note; note against Lean

The canonical key `brezisFunctionalAnalysisSobolev2010` actually has year
2011 and the correct book title; the local book confirms Exercise 4.16(2).
Chapter 4, printed p.89, explicitly assumes σ-finiteness while saying it is
not essential. The note declares both its arbitrary-measure extension and
its infinity endpoint. The Statement explicitly defines its convergence
through Lq pairings and says that p=∞ means weak-* σ(L∞,L1). Thus its
short title/summary uses "weakly" loosely, but its mathematical Statement
does not assert (L∞)*=L1 or convergence against every element of (L∞)*.

The named theorem in `lean/AnalysisBase/Lp/AeLimits.lean` and its target in
`Challenges/AnalysisBase/Lp/AeLimits.lean` agree exactly with that Statement:
limit membership AND whole-sequence pairing convergence for every Lq test.
This is not just extraction of a subsequence. There is no assumption that
μ is finite, or that each f_n individually lies in L1; L1 convergence here
means convergence of the L1 distances, as the Statement explicitly writes.

## Definitions, junk values and independent proof

Inspected Mathlib/MeasureTheory/Function/LpSeminorm/Defs.lean. At this pin,
`eLpNorm` assigns infinity to a function that is not a.e. strongly measurable;
for measurable functions it is the extended integral norm, or essential
supremum when p=∞. `MemLp` is `eLpNorm < ∞`, so it includes a.e. strong
measurability. Definition body/type: PASS, real-valued Lp functions with
extended norms. Representative independence: PASS, a.e. modifications do
not change norms, membership or integrals. Characterization: PASS, these
are the usual finite Lp norms and essential bound at infinity. Choice: PASS,
no conclusion depends on a selected measurable representative. In particular,
`hL1` is not a convergence of totalized Bochner integrals that could be zero
for nonintegrable differences. An infinite L1 distance cannot tend constantly
to zero. Hölder makes every f_n*g integrable, and makes f₀*g integrable
once membership has been proved. There are no junk pairing integrals.

Independent arbitrary-measure proof: L1-distance convergence gives a
subsequence whose distances have summable L1 norms. Tonelli applied to the
nonnegative absolute errors makes their sum finite a.e., so that subsequence
converges pointwise a.e. to f₀. Fatou gives ||f₀||p≤M for finite p,
where M=max(C,0); at p=∞, intersect the countably many a.e. bounds and pass
to the pointwise limit to get |f₀|≤M a.e. Thus f₀∈Lp, without σ-finiteness.
For any test g∈Lq, q<∞, truncate g in magnitude to g_R, |g_R|≤R.
Dominated convergence gives ||g-g_R||q→0 on any measure space. Hölder gives

  |∫(f_n-f₀)g| ≤ R ||f_n-f₀||1 + 2M ||g-g_R||q.

First choose R for the tail, then n for the first term. This proves whole
sequence convergence, including q=1,p=∞. It verifies the source-setting
extension and the endpoint independently of the implementation. All terms
are integrable where this estimate is used. No reflexivity or weak sequential
compactness of L1 is being invoked.

Endpoint p=1 is excluded by hp, but Fidelity explicitly explains why: it is
the immediate L1–L∞ Hölder estimate and needs no Lp boundedness upgrade.
Indeed eventual finite difference norm and f_n∈L1 give f₀∈L1, and the
pairing estimate tends to zero. This is an explicit mathematical reason
for the omission, as requested by section 7, not a claim that the endpoint
fails. The infinity endpoint is included in the separately appropriate
pairing topology, as recorded in SPEC_CHANGES.

Nonvacuity: f_n=f₀=0 works for every μ and exponent; on a probability space
constant functions f_n=1/(n+1), f₀=0 give a nonconstant convergent sequence
with a common bound. A negative C in hbdd merely forces the norms to be
zero because ofReal C=0; replacing C by max(C,0) loses nothing. The only
existential bound C is chosen before n and is independent of g. The
conclusion has no new witness; the limit is the prescribed f₀. Convergence
rates may depend on g and the data, as in the source. Scalar targets avoid
unjustified vector-space assumptions; no compact-support issue arises.

Verdict: PASS
The explicitly defined pairing convergence, its membership conclusion and
quantifiers are faithful, with justified general-measure and weak-* extensions.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 because
the built book and status editions are out of date. Its five task warnings
concern FGU-Theorem-Congestion-Growth, FGU-Theorem-Simple-Power-Growth,
GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters.
It also reports 423 upstream declarations without notes. None of these is a
warning for this statement; no argument-free Prop warning was printed for
its closure. The definitions inspected here hide no fixed proposition as
an assumption. No other system's comparison or seeded-test answer was read.
This is a statement audit, not a fresh compilation or kernel replay.
