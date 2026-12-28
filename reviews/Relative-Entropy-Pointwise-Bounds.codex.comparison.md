# Fidelity comparison: Relative-Entropy-Pointwise-Bounds

## Premises recorded before project Lean

No printed source is cited (`sources: []`). The task record
`tasks/RELATIVE-ENTROPY-POINTWISE-BOUNDS.toml` explicitly leaves the precise
unilateral bounds to be stated, so it is not evidence for a particular printed
formula. Before reading the note or Lean: H(r|m)=r log(r/m)-r+m for positive
r,m; the target is to absorb a product |s-mu| |r-m| by a positive epsilon
quadratic term and a uniform multiple of H, for positive densities with
specified upper bounds. The bound on reference densities is M; a valid
constant may depend on M (and explicit epsilon factors), not freely on r,s.
A universal product bound cannot be inferred merely from positivity of H:
the weighting and any one-sided assumptions must be checked in an independent
proof. This is audited as a project lemma under plan.md section 7, not as a
restatement of an unavailable source.

The checkout has no `literature/` directory. There are no bibliography keys to
resolve for this note; no fidelity to a printed source is claimed or certified.

## Binder and hypothesis table

The two public theorems have separate scopes, so shared-looking hypotheses
are listed separately. Every inequality is an explicit assumption of this
project lemma, justified by the proof below rather than a nonexistent citation.

| Binder or hypothesis | Classification |
| --- | --- |
| Right theorem: `r : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `m : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `s : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `μ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `M : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hr : 0 < r` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hm : 0 < m` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hs : 0 < s` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hM : 0 < M` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hmM : m ≤ M` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hμM : μ ≤ M` | ruled (plan.md section 7, project-lemma ruling) |
| Right theorem: `hsM : s ≤ M` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `r : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `m : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `s : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `μ : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `M : ℝ` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hr : 0 < r` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hm : 0 < m` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hs : 0 < s` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hM : 0 < M` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hmM : m ≤ M` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hμM : μ ≤ M` | ruled (plan.md section 7, project-lemma ruling) |
| Left theorem: `hrM : r ≤ M` | ruled (plan.md section 7, project-lemma ruling) |
| Real absolute value, arithmetic and logarithm | standing |

There are no project-defined structures or bundled fields in either
statement. The positivity of M is implied already by m>0 and m<=M, but
is explicitly printed and is not an unexplained additional restriction.

## Independent proof and comparison

First establish H(a|b)>=0 and (sqrt a-sqrt b)^2<=H(a|b) for positive a,b:
for phi(t)=t log t-t+1, phi has its minimum zero at 1, and with
u=sqrt(a/b) the difference is 2 b u phi(u)>=0. If a>4b, then
sqrt a-sqrt b>sqrt a/2, so H(a|b)>=a/4.

For the right theorem suppose s,mu,m<=M. If r<=4M, factor
abs(r-m)=(sqrt r+sqrt m) abs(sqrt r-sqrt m), and similarly for s-mu.
The two positive square-root sums are bounded by 3 sqrt M and 2 sqrt M.
Writing A=abs(sqrt r-sqrt m) and B=abs(sqrt s-sqrt mu), the product is at most
6M A B <=3M(A^2+B^2)<=3M(H(r|m)+H(s|mu)). Nonnegativity of both entropies
allows enlargement to 4M times their sum.
If r>4M, then r>4m, abs(r-m)<=r, and abs(s-mu)<=M. Thus the product is at
most rM<=4M H(r|m)<=4M(H(r|m)+H(s|mu)). This covers all positive r without
bounding it above. The left theorem follows by interchanging (r,m) and
(s,mu); its stated bounds are exactly those needed after that exchange.

The note and
`lean/PDEBase/FokkerPlanck/RelativeEntropyPointwise.lean:186` and line 194
match exactly, as do
`Challenges/PDEBase/FokkerPlanck/RelativeEntropyPointwise.lean:35` and line 43.
Both challenge targets import Mathlib only. The hypotheses bound both
reference densities and precisely one current density, and the conclusion
contains the sum of both relative entropies with constant 4M. No current
density is accidentally bounded in both variants. The absolute values and
parentheses around the entropy sum are correct.

The constant is uniform in r,m,s,mu once M is fixed and is independent of
positive lower bounds on m or mu. There is no existential constant that could
be chosen after seeing the product. The task's earlier sketch of an
epsilon-absorption bound was expressly provisional about its formula; this
note labels its actual pointwise lemma and supplies a usable entropy bound,
without claiming a printed epsilon theorem or a whole PDE uniqueness result.
All three of title, Statement and Fidelity describe the same unilateral
product bound. The independent proof validates that chosen project target.

## Definition checks and traps

The targets spell out both entropies; the proof's `pointwiseRelEnt` helper
is defined at production line 26. Body: PASS, H(a|b)=a log(a/b)-a+b.
Carrier/type: PASS on positive real density pairs. Representative independence:
PASS, no quotient or a.e. representative is involved. Characterization: PASS,
this is the actual relative entropy density with the linear correction.
Choice dependence: PASS, no arbitrary witness or exceptional branch is
used on positive inputs. In particular m,mu>0 excludes division-by-zero and
logarithm-at-zero fallbacks. H can equal zero when the pair coincides, and
the proof handles that case rather than assuming strict entropy positivity.

Nonvacuity: r=m=s=mu=M=1 gives equality. To test that the right theorem truly
allows an unbounded current density, take M=m=mu=1, s=1/2 and any r>4;
the proof's second branch applies with a nonzero product. Exchange the pairs
to test the left theorem. A missing one-sided bound would be a genuine flaw:
with m=mu=M=1 and r=s=t large, the product grows like t^2 while the proposed
right side would grow only like t log t. The present assumptions exclude
exactly that obstruction. Positivity and the upper bounds are mutually
consistent. No integrals, fderiv, compact-support, dual-space assertion or
weak compactness argument occurs. The formulas have a standard scalar
mathematical interpretation, and no helper lemma has replaced the advertised
product estimate.

## Mechanical checks and verdict

`mfg.py coherence` reports that this proved note's task
`RELATIVE-ENTROPY-POINTWISE-BOUNDS` remains `claimed`. That is a workflow
warning, not a hidden premise or failure of the product estimate. There is
no disguised-theorem/nullary-Prop warning. The global ledger is stale; no
record was changed. No fresh build or kernel replay is claimed.

Verdict: PASS — the two one-sided hypotheses suffice for the exact constant 4M and entropy sum, and both note-to-Lean comparisons are faithful.

Validation: `mfg.py audit-form` accepted this comparison. All audited target
signatures match their challenge signatures after whitespace normalization.
