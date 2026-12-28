# Fidelity audit: BD-Contains-BV

## Source premises recorded before reading Lean

Source: Temam and Strang, *Functions of Bounded Deformation*, Arch. Rational
Mech. Anal. 75 (1980), 7–21. Read the PDF in the main checkout at
`literature/papers/TemamStrang1980/TemamStrang1980.pdf`;
this worktree has no literature directory. Visually checked journal p. 9.

Journal p. 9, §1.1: Ω is an open bounded subset of real Euclidean N-space,
with C¹ boundary, locally on one side of its boundary (1.1). N is a finite
spatial dimension, coordinates are orthonormal and measure is Lebesgue.
Definition 1.1 quantifies over u in L¹(Ω;ℝᴺ) and EVERY α in ℝᴺ:
α·grad(α·u) must be a bounded measure. Equivalently every distributional
εᵢⱼ(u)=(∂ⱼuᵢ+∂ᵢuⱼ)/2 is a bounded measure. Formula (1.4) uses the L¹ norm
plus the SUM of the variations of all entries, not the Frobenius variation.
Distributional tests have compact support inside the open domain. L¹
functions and their distributional derivatives ignore null-set changes.

Journal p. 17, (2.10)–(2.11): rigid motions have u(x)=a+Bx, with a any
vector and B any skew-symmetric N by N matrix. Identifying the entire
zero-strain kernel is stronger than defining these fields or proving their
strain vanishes; connectedness matters for that converse. No converse is
inferred here. Page 8 discusses W¹,¹ and BV vector fields and the larger BD
space. The paper does not print the eight named basic estimates in this batch
as numbered results. They require independent proof sketches and must not
be attributed to the paper as verbatim statements. The weak-gradient
calculation uses ∂ⱼuᵢ=Gᵢⱼ, tested against EVERY smooth compactly supported
scalar test, and the symmetric matrix (Gᵢⱼ+Gⱼᵢ)/2. No boundary trace
condition enters this calculation.

## Source against note; note against Lean

Page 8 calls BD larger than vector BV and describes BV by all first
derivatives being measures. On an open domain the scalar MemBV variational
definition characterizes precisely those scalar functions, using bounded
functionals on C₀ and Riesz representation. The note discloses that vector
integrability is stated explicitly although it follows from component
integrability. This repeats part of the source's BV membership, not a
new restriction on the admitted functions. Lean requires every component
and concludes the full MemBD predicate, with no dimension factor or
boundary premise silently inserted.

## Binder table

The table expands the project bundles used in the statement and its definitions,
including binders inside the weak identity and the variational supremum.

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ, finite Euclidean dimension including zero | ruled (plan.md section 14, The setting; proof below) |
| Ω : Set (E d), arbitrary unless hΩ is stated | ruled (plan.md section 14, The setting; proof below) |
| u : E d → E d, an ambient vector field | source |
| hu : Integrable u (volume.restrict Ω) | source |
| hbv : for every i, MemBV Ω (fun x => u x i) | source |
| MemBV integrability conjunct for each coordinate | source |
| MemBV finite-variation conjunct for each coordinate | source |
| MemBD integrability conjunct in the conclusion | source |
| MemBD finite-deformation conjunct in the conclusion | source |
| Φ : SymUnitTensorField d Ω, universally tested in the supremum | standing |
| SymUnitTensorField.val : Fin d → Fin d → E d → ℝ | typing |
| SymUnitTensorField.smooth : every component is globally C∞ | standing |
| SymUnitTensorField.compact : every component has compact topological support | standing |
| SymUnitTensorField.inside : every component topological support is contained in Ω | standing |
| SymUnitTensorField.symm : Φᵢⱼ = Φⱼᵢ as functions | source |
| SymUnitTensorField.bound : at every x, sum of all component squares ≤ 1 | ruled (plan.md section 14, The setting; proof below) |
| i : Fin d in tensor components and sums | typing |
| j : Fin d in tensor components and sums | typing |
| x : E d in the bound, pairing, and coordinate derivative | typing |
| ψ : UnitField d Ω, universally tested in scalar variation | standing |
| UnitField.val : E d → E d | typing |
| UnitField.regular : ContDiff ℝ 1 val | standing |
| UnitField.compact : HasCompactSupport val | standing |
| UnitField.inside : tsupport val ⊆ Ω | standing |
| UnitField.bound : for every x, Euclidean norm of val x ≤ 1 | standing |

## Independent proof, dependency of constants, and nonvacuity

The independently checked row-test argument gives variation_BD(u) ≤
Σᵢ variation(uᵢ). Each summand is finite by hbv and there are only finitely
many coordinates, so the sum is finite. Pair this with hu. On open domains
this proves the paper's inclusion; the same elementary finite-sum argument
also proves the extension to arbitrary sets under the stated definitions.
The explicit hu is derivable since ‖u‖₂ ≤ Σᵢ|uᵢ| and coordinatewise
measurability is vector measurability in finite dimension. No quantitative
constant or new witness is asserted in the conclusion.

Nonvacuity: nonzero constant fields on bounded open balls are both BV and
BD; nonconstant smooth compactly supported fields also work. Finite
variation is an actual hypothesis, not a fallback for nonintegrable fields,
because every MemBV conjunct includes integrability and hu protects the
sum of pairings. The theorem is inclusion only, not the strictness result
mentioned in the motivation for d≥2.

## Definitions, traps, and scope of verification

`E d` unfolds to EuclideanSpace ℝ (Fin d), with the Euclidean norm, not
the sup norm on an unbundled function space. `coordDeriv` is the Fréchet
derivative applied to the coordinate unit vector. Every differentiated test
is C∞ (C¹ for scalar BV vector tests), so its zero-at-nondifferentiability
fallback is inactive. Compact support is accompanied by the explicit
`tsupport ⊆ Ω` field; it is not merely support relative to a restricted measure.
There is no identification of (L∞)* with L¹, no extraction of a weakly
convergent subsequence from L¹ boundedness, and no infinite-dimensional
vector target. Division by 2 is division by a fixed nonzero real number.
Empty domains and d=0 give the expected zero pairings and empty sums.

For open Ω the definitions have their ordinary distributional meaning.
For an arbitrary Ω the named functionals use `volume.restrict Ω` and ambient
tests supported inside Ω; the extension does not assert a new trace theorem
or the usual Sobolev-space characterization on nonopen sets. Removing
boundedness or boundary regularity in these basic formulas is justified by
the proof below, in the explicit Euclidean setting allowed by section 14.
The Frobenius normalization is explicit, and the source's sum-of-entry
variation is an equivalent, generally unequal, norm. If μ is the symmetric
matrix measure, then |μ|_F ≤ Σᵢⱼ|μᵢⱼ| ≤ d |μ|_F for d≥1, by the polar
decomposition and finite-dimensional Cauchy–Schwarz. Dimension zero is
trivial. This justifies the normalization of the tensor bound in the table.

This is a fidelity audit of source, note, challenge, implementation, and
statement dependencies, not a new kernel replay. All eight theorem
signatures were also compared mechanically, ignoring whitespace: each
implementation signature matches its challenge. No other system's
comparison or seeded-test answers were read. No audit was recorded and no
source, note, challenge, book, ledger, or task was edited.

## Mechanical warnings

Ran `python3 tools/mfg.py coherence` without `--write`. It exited 1 with
42 project problems; it did not report a zero-argument Prop in this statement's
closure. Inspection of the definitions likewise found no hidden fixed-claim
hypothesis. The findings relevant to this note are:

- BD-ELEMENTARY points to BD-Variation-Lower-Semicontinuity rather than this note.
- the note is proved but BD-ELEMENTARY has a lapsed lease.

The command also reports a stale global ledger, other stale book outputs,
and 426 upstream declarations without notes. These are bookkeeping and
coverage findings, not counterexamples to this statement. They remain
unmodified under the audit's read-only scope; this PASS is not a claim that
the project coherence gate passes.

Verdict: PASS
The stated hypotheses and conclusion agree with the note and challenge;
the source comparison and the independently justified extension are faithful.
