# Triage of Codex's 86 objections, 24 November 2026

Codex audited 180 notes in 9 runs on 24 November 2026: 94 passes and 86 objections. This sorts the
objections by cause and proposes a fix for each group. The sources are the comparisons
`reviews/<note>.comparison.md` that each objection records. I read the verdict paragraph of all 86
and checked two of the substantive claims against the Lean (group E). Nothing was changed.

**No objection says a Lean theorem is false.** Every comparison says the mathematics and the
note-to-Lean match pass, or that the Lean is true but the note misdescribes it. The failures are
about provenance, scope disclosure and wording, which is what section 7 of `plan.md` asks auditors
to check.

| Group | Objections | Cause | Fix | Who |
|---|---|---|---|---|
| A | 36 | No printed source, and no `project-lemma` tag | add the tag and the "no printed source" sentence | an agent |
| B | 13 | A restriction of the source is not disclosed | one Fidelity sentence each | an agent |
| C | 16 | The cited source is not in `literature/` | supply the PDFs, or recast as project lemmas | you, then an agent |
| D | 4 | Wrong theorem number or page | correct the citation | an agent |
| E | 17 | The note misdescribes what the Lean says | case by case, two need your ruling | you, then an agent |

## A. Project lemmas without the tag (36)

The owner's decision of 22 November 2026 (`plan.md`, section 7) requires a note with no printed
source to say so plainly and to carry the tag `project-lemma`. These notes were written before it.
Codex passed their mathematics in every case.

Notes: `Ae-Nonneg-Of-Weakly-Tendsto`; `Coercive-Operator-On-Bounded-Set`, `-Plus-Monotone`,
`-Positive-Multiple`; `Cube-Test-To-Smooth-Periodic`; `Cube-To-Torus-Sobolev-Element`;
`Cube-Torus-AE-Equality`, `-AE-Predicates`, `-AE-Strong-Measurability`, `-Composition`,
`-Integrability`, `-Lp-Membership`, `-Periodic-Round-Trip`, `-Pointwise-Product`,
`-Quotient-Round-Trip`, `-Weak-Derivative-Equivalence`; `Exists-Strong-VI-Of-Regularized-Strong-VI`;
`Exists-Subseq-Weakly-Tendsto-Prod`; `Exists-Weak-VI-Of-Regularized-Strong-VI`;
`Heat-Backwards-Uniqueness-Torus`; `Heat-Energy-Uniqueness-Torus`;
`Hemicontinuous-Operator-Restriction`, `-Scalar-Multiple`, `-Sum`;
`Hilbert-Schmidt-Kernel-Conjugate-Transpose`; `Hilbert-Schmidt-Kernel-Sections-Integrable`;
`Interval-Neumann-Linfty-Bound`; `Interval-Neumann-Sign`; `IsClosed-NonnegCone`;
`IsMonotoneOperator-Add-Smul`; `Monotone-Operator-Coercive-Regularization`,
`-Nonnegative-Multiple`, `-Restriction`, `-Sum`; `Norm-Continuity-Implies-Hemicontinuity`;
`Regularized-Strong-Variational-Inequality`.

The five cube–torus bridge notes that cite Brezis must also say Brezis is background only. Seven
cube–torus notes still say `cubeToTorus` is outside `Spec/`, which is stale since the move of
23 November.

**The same defect is wider than these 36.** The vault has 97 theorem notes with `sources: []`, and
none carries the tag. Tagging all of them at once avoids the same objection on the rest.

## B. Restrictions of the source not disclosed (13)

Section 7 asks a note that proves a special case to say what the source covers.

- Ekeland–Temam's Lagrangian duality (9): `Lagrangian-Concave-And-Upper-Semicontinuous`,
  `Lagrangian-Convex-First`, `Lagrangian-Perturbation-Continuity-Iff-Bounded-Superlevels`,
  `-Convex-LSC-Right`, `-Duality-Equivalence`, `-Joint-Convex-LSC`,
  `Lagrangian-Primal-Optimal-Iff-Saddle-Point`, `Lagrangian-Saddle-Point-Iff-Primal-Dual-Optimal`,
  `Cone-Constrained-Lagrangian-Strong-Duality`. The book works with locally convex dual pairs, the
  notes with normed spaces and their continuous duals. Fix: one sentence in Fidelity.
- `Lasry-Lions-Antitone-In-Density`, `Lasry-Lions-Momentum-Gradient-Monotone`: pointwise
  hypotheses where the source has almost-everywhere ones. Fix: say so.
- `Lebesgue-Differentiation-Theorem`: Lebesgue measure only, where the sources cover Radon
  measures; also a wrong page in Evans–Gariepy.
- `Hilbert-Schmidt-Compact`: proves only the forward direction of Friedman's Theorem 6.12.

## C. Cited source not in `literature/` (16)

The auditor must read the cited source, and these aren't on disk:

| Source | Notes |
|---|---|
| Bogachev, *Measure Theory* | `Essential-Supremum-Countable-Subfamily`, `-Countable-Subfamily-Real`, `-Directed-Increasing`, `-Family-Exists` |
| Folland, *Real Analysis* | `Hardy-Littlewood-Strong-Type` |
| Santambrogio (and one other book) | `Integral-Lsc-Narrow` |
| Gomes–Mohr–Souza 2010 and 2013 (finite-state MFGs) | `Kolmogorov-Mass-Conservation`, `-Positivity-Preservation`, `-ProbSimplex-Invariance`, `Continuous-Time-Verification-Lower-Bound`, `-Optimal-Feedback-Equality`, `Continuous-Time-Finite-State-MFG-Unique`, `Discrete-Time-Finite-State-MFG-Unique`, `Discrete-Time-Verification-Equality`, `-Lower-Bound` |
| Bardi 2012; Bardi–Priuli | `Ergodic-LQG-MFG-Equilibrium-Iff`, `Ergodic-LQG-MFG-Isotropic-Exists` |

For the finite-state and LQG notes, Codex also found wrong theorem numbers and claims that the
sources don't make (for example, Bardi's mean-field theorem is Theorem 4.1 and one-dimensional).
Fix: you put the PDFs in `literature/` (ignored by Git), then an agent corrects the citations. The
alternative, for a source you'd rather not supply, is to recast the note as a project lemma.

## D. Wrong citation (4)

- `Hardy-Littlewood-Weak-Type`: Evans–Gariepy Theorem 1.32 is the Lebesgue–Besicovitch
  differentiation theorem, on printed page 53, not a weak-(1,1) estimate on page 43.
- `Cylinder-Sobolev-Max`: Evans–Gariepy Theorem 4.4(i) is the product rule; the maximum follows
  from 4.4(iii).
- `Cylinder-First-Order-HJB-Unique`: Evans page 586 is the endpoint lemma; uniqueness is on page
  587, for viscosity solutions, and the note proves a classical periodic case.
- `Cylinder-First-Order-Lasry-Lions-Pairing`: GPV (1.23) is for classical solutions with a quadratic
  Hamiltonian; the note proves a generalized weak identity no source prints.

## E. The note misdescribes the Lean (17)

Two need your ruling:

1. **Interval Sobolev spaces on any set (4):** `Interval-H1-Hilbert-Space`,
   `Interval-Sobolev-Completeness`, `-Reflexivity`, `-Separability`. Checked: `W1p I p` in
   `lean/AnalysisBase/Spec/Sobolev/Interval.lean` takes any `I : Set ℝ`. The theorems are true, but
   the notes call the space Brezis's `W^{1,p}(I)`, which is defined for an open interval only. For a
   set with empty interior, such as `(0,1)` minus the rationals, there are no test functions, so the
   "Sobolev space" is not Brezis's. Options: (a) the notes say the space is defined for any set and
   agrees with Brezis's on open intervals (no Lean change); (b) add `IsOpen I` or an interval
   hypothesis to the definitions, a `Spec/` change logged in `docs/SPEC_CHANGES.md`.
   Recommended: (a).
2. **Gomes–Üçer's four theorems (4):** `GU-Theorem-Weak-Exists`, `-Weak-Is-Strong`,
   `-Maximal-U-Exists`, `-Strong-Exists`. Checked: the challenge's data has `measurable_H`, Borel
   measurability of `H`, which the paper doesn't print. Codex reads it as excluding Hamiltonians the
   paper admits. The proof needs it (the Stage 1 summary: the countable-dense reduction for
   Assumption 6 uses joint measurability). Options: (a) accept it as a stated restriction, said in
   each note and recorded as a finding; (b) weaken it to what the paper says, which reopens the
   proof. Recommended: (a). This blocks the Gomes–Üçer landing (Stage 3) until settled.

The rest are wording and records:

- `Interval-Sobolev-Dual`, `Interval-Sobolev-Zero-Dual`, `-Zero-Dual-Bounded` (3): explain why
  `p = ∞` is excluded (`plan.md`, section 14).
- `Cube-Torus-Bochner-Integral`, `Cube-Torus-Extended-Lp-Norm` (2): say the integral is 0 when not
  integrable, and what `p = 0` means.
- `Convex-NonnegCone`: the note calls `Lp ℝ 0 μ` the zero subgroup, which it isn't; plus the tag.
- `Gronwall-Integral-Form`: its claim that constant functions show non-vacuity is wrong in general.
- `Hilbert-Schmidt-Expansion`: corrects a false pointwise claim of the source, but the misprint is
  not in `paper_registry/misprints/`.
- `Continuous-Time-Finite-State-MFG-Unique`: `hConvex` asks for more than convexity of the usual
  finite-state Hamiltonian (the whole row, diagonal included), and the note doesn't say so.

**Rulings, 24 November 2026: the owner accepted both recommendations.** (1) The interval Sobolev
notes are reworded: the space is defined for any set and agrees with Brezis's `W^{1,p}(I)` on open
intervals; no Lean or `Spec/` change. (2) Borel measurability of `H` in the Gomes–Üçer challenge is
kept as a stated restriction: each of the four theorem notes says so, and it is recorded as a
finding.

## Proposed order

1. Your two rulings in E, and the PDFs for C if you have them.
2. One agent task for A, B, D and the wording part of E: note edits only, no Lean, about 70 notes
   plus the 61 other untagged project lemmas. Each edited note's fingerprint changes, so its audits,
   passes included, must be redone: run the audit chain on them afterwards.
3. Hold further Codex runs until then, since about half would hit the same defects.
