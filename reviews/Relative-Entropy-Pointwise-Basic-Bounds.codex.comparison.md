# Fidelity comparison: Relative-Entropy-Pointwise-Basic-Bounds

## Premises recorded before project Lean

No printed source is cited (`sources: []`). The task record
`tasks/RELATIVE-ENTROPY-POINTWISE-BOUNDS.toml` specifies an elementary project
lemma. Before reading the note or Lean: quantify over all positive real r,m,
define H(r|m)=r log(r/m)-r+m with the ordinary real logarithm, and assert
H>=0 and (sqrt r-sqrt m)^2<=H. Under the additional strict inequality r>4m,
assert H>=m/4. There is no measure space, integrability assumption, or
asymptotic quantifier. Constants are numerical and uniform in both densities.
The zero-density extension is not part of this positive-density target.
An independent proof must follow by setting t=r/m>0 and using scalar
convexity/logarithm inequalities.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
| --- | --- |
| `relEnt_nonneg`: `r : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `relEnt_nonneg`: `m : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `relEnt_nonneg`: `hr : 0 < r` | ruled (plan.md section 7, project-lemma ruling) |
| `relEnt_nonneg`: `hm : 0 < m` | ruled (plan.md section 7, project-lemma ruling) |
| `sq_sqrt_sub_le_relEnt`: `r : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `sq_sqrt_sub_le_relEnt`: `m : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `sq_sqrt_sub_le_relEnt`: `hr : 0 < r` | ruled (plan.md section 7, project-lemma ruling) |
| `sq_sqrt_sub_le_relEnt`: `hm : 0 < m` | ruled (plan.md section 7, project-lemma ruling) |
| `quarter_le_relEnt_of_gt_four_mul`: `r : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `quarter_le_relEnt_of_gt_four_mul`: `m : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| `quarter_le_relEnt_of_gt_four_mul`: `hm : 0 < m` | ruled (plan.md section 7, project-lemma ruling) |
| `quarter_le_relEnt_of_gt_four_mul`: `hgt : 4 * m < r` | ruled (plan.md section 7, project-lemma ruling) |
| Real logarithm, nonnegative square root and real arithmetic | standing |

No project-defined structure or proposition is in these signatures. In the
third theorem r>0 follows from hm and hgt; absence of a separate hr binder
is not an omitted substantive assumption.

## Independent proof and comparison

Let phi(t)=t log t-t+1 for t>0. Since phi'(t)=log t, phi decreases until 1
and increases thereafter, with phi(1)=0. Thus H(r|m)=m phi(r/m)>=0.
For the Hellinger bound set t=sqrt(r/m)>0, so r=m t^2. Direct expansion gives
H(r|m)-(sqrt r-sqrt m)^2 = 2 m t phi(t)>=0.
For r>4m we have sqrt m < sqrt r/2, and hence
(sqrt r-sqrt m)^2 > r/4. The already established Hellinger bound implies
the required weak inequality r/4<=H. This independent derivation avoids any
need to trust an approximate numerical logarithm bound. It also gives
H>=m/4 since r/4>m>m/4.

The public theorems at
`lean/PDEBase/FokkerPlanck/RelativeEntropyPointwise.lean:169`, line 174 and
line 180 match their counterparts at
`Challenges/PDEBase/FokkerPlanck/RelativeEntropyPointwise.lean:18`, line 23
and line 29. Each writes H as the actual expression, not a hypothesis or
opaque abbreviation. All quantifiers, signs, squares, strict threshold and
constants agree with the note. The task only needed the weaker m/4 lower
bound; the note explicitly states the stronger r/4 bound and derives the
weaker one. This strengthening is independently proved above.

The note's own logarithm-based sketch is valid too: log 4>5/4, so for r/m>4,
r log(r/m)-r+m > r/4+m. Its Hellinger expansion has the correct factor
2 m t. No constants depend on r or m; the coefficient 1/4 is universal.
There are no existential witnesses or unmentioned asymptotic thresholds.
The nonnegative-density extensions at r=0 or m=0 are not asserted; the
positive-reference hypothesis is essential to the written finite log ratio.
The strict r>4m condition follows the stated project target even though some
boundary cases also obey the estimate.

## Definition checks and traps

The public targets use only the explicit expression. The proof helper
`pointwiseRelEnt` at production line 26 has body r log(r/m)-r+m.
Body: PASS on the stated positive domain. Carrier/type: PASS, real numbers.
Representative independence: PASS, no quotient classes or pointwise choices.
Characterization: PASS, H=m phi(r/m), the unnormalized scalar relative entropy
with its indispensable -r+m correction, not just r log(r/m).
Choice dependence: PASS, ordinary log and square roots on positive arguments;
no arbitrary witness or fallback is used. On all of R^2 the helper is only
a totalized extension; no entropy interpretation at m=0 is claimed here.

Both denominators and logarithm arguments are positive. Real.log at zero and
Real.sqrt at negative inputs cannot occur. There are no integrals or
derivatives in the target, so neither associated junk convention is relevant.
Nonvacuity: r=m=1 gives equality in the first two bounds, and r=9,m=1
satisfies the strict hypothesis of the third and has H=9 log 9-8>9/4.
The estimates are nontrivial away from r=m. No compact-support, vector-space,
duality, or weak-L1 compactness premise is hidden. These are deliberately
pointwise project lemmas, not claims to have proved an integrated entropy or
PDE theorem.

## Mechanical checks and verdict

`mfg.py coherence` emitted no statement-specific or disguised-theorem warning
for this note. Its global stale-ledger failure and other notes' claimed-task
warnings do not alter these scalar statements. No records were changed and
no fresh kernel replay is claimed.

Verdict: PASS — all three positive-density inequalities and their constants match the note and challenge, with an independent scalar proof and no problematic totalization.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
