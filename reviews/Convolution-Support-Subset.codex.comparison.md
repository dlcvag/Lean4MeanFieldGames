# Fidelity comparison: Convolution-Support-Subset

Audit by codex, 2026-12-09. Source files were inspected under `literature/` in the shared main checkout;
this worktree has no literature directory. No other system comparison was read.
Citation discovery displayed source references and Fidelity excerpts from the notes
before this reconstruction; complete note reading followed the reconstruction.
This is a procedural limitation relative to the requested source-before-note order.

## Source premises reconstructed before opening implementation or challenge

No printed source is claimed for the pointwise project lemma (citation
metadata identifies that distinction). For comparison, Brezis (2011),
Proposition 4.18, printed p.106, assumes f∈L¹(Rᴺ), g∈Lᵖ(Rᴺ),
1≤p≤∞ and uses essential closed supports, defined on p.105.
Its conclusion places the essential support of f*g in the closure of
the Minkowski sum. This is not a statement about arbitrary pointwise
supports. Independently, for arbitrary real functions, outside the sum
of their nonzero sets every convolution integrand vanishes identically;
thus any nonzero convolution value belongs to that sum. This elementary
pointwise assertion needs no global integrability and makes no claim
that convolution exists as an ordinary integral at every other point.

## Binder and hypothesis classification

Rows cover explicit and implicit parameters, nested hypotheses, and quantified conclusion witnesses. Repeated binders across the named targets have the same classification unless distinguished below. There are no additional project-defined structure fields hidden in these signatures.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| p : ℝ≥0∞ | ruled (plan.md section 7, Restricted statements and project lemmas; proof sketch below) |
| _hp : 1 ≤ p | ruled (plan.md section 7, Restricted statements and project lemmas; proof sketch below) |
| f : ℝᵈ → ℝ, a given representative | source |
| g : ℝᵈ → ℝ, a given representative | source |
| _hf : Integrable f volume | ruled (plan.md section 7, Restricted statements and project lemmas; proof sketch below) |
| _hg : MemLp g p volume | ruled (plan.md section 7, Restricted statements and project lemmas; proof sketch below) |
| HasCompactSupport f in the third conjunct | source |
| HasCompactSupport f in the fourth conjunct | source |
| HasCompactSupport g in the fourth conjunct | source |

## Source against note; note against Lean

The note now explicitly calls this a project lemma, carries the project-lemma
tag, and disclaims being Brezis Proposition 4.18. It explicitly defines the
pointwise integral's zero value where the integrand is not integrable. Its four
conclusions agree with both Lean and challenge, including closure in the second
conclusion and the compact-support hypothesis removing that closure in the third.
The unused L¹/Lᵖ assumptions restrict this project lemma to an identified use;
the Statement and Fidelity disclose them, so section 7's project-lemma and
restricted-case ruling applies. p=∞ is included.

Independent proof: if x is outside support f + support g, every product
f(y)g(x−y) is zero. Thus the convolution at x is zero, proving the pointwise
inclusion. Take closures and use support⊆tsupport for the second inclusion.
The sum of one compact set and one closed set is closed in this Euclidean space,
so the third follows. The sum of two compact sets is compact and the convolution's
tsupport is a closed subset, giving the fourth. This establishes the project
lemma without treating Brezis's different support convention as evidence for it.

## Definitions, representatives and junk values

Body: PASS, convolution is exactly ∫ f(y)g(x−y), Function.support is the nonzero
set, and tsupport its closure. Carrier: PASS, real functions on finite Euclidean
space with Lebesgue measure and scalar multiplication. Representative independence:
PASS as a statement about supplied functions, deliberately not an invariant of
Lᵖ classes. For example, changing the zero function at a single point in R
changes its support. Characterization: PASS for this explicitly pointwise theorem,
not for essential support. Choice/default: PASS because the zero totalization
is expressly part of the Statement. It cannot create a nonzero value outside
the sum; there the integrand is genuinely zero and integrable. Young's hypotheses
ensure the convolution is a genuine integral almost everywhere, but not necessarily
everywhere, which the note correctly distinguishes.

There are no existential constants or witnesses. Zero functions witness all
hypotheses; nonzero compactly supported smooth bumps give informative support
and compactness conclusions. No weak compactness, duality, quotient support or
vector-valued ambiguity enters. This is a useful support theorem, not a stand-in
for the separate essential-support result.

Nonblocking documentation defect: both the production theorem docstring and the
challenge docstring, not just the module docstring, still label this Proposition
4.18. The note correctly corrects that attribution and openly records the stale
citation. The audited mathematical claim and its source status are unambiguous;
those docstrings should be brought into line in a later authorized edit.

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
