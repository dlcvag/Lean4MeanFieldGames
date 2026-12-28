# Fidelity comparison: Hopf-Lax-Semiconcavity-Initial-Data

Auditor: codex (OpenAI). Date: 2026-11-24. Independent source reconstruction was written before opening the Lean declaration or challenge. Only citation metadata was used to locate the sources; no other comparison or seeded-test expectations were read.

## Source premises and quantifiers (recorded first)

Source checked: Lawrence C. Evans, *Partial Differential Equations*, second edition, local `literature/books/foundations/Evans2010.pdf`, printed pp. 123–129 (PDF pp. 139–145), bibliography key `evansPartialDifferentialEquations2010`. Section 3.3.2 assumes a finite-dimensional Euclidean space R^n (positive integer n in the book), a smooth convex superlinear Hamiltonian H:R^n→R, its Legendre transform L=H*, and a globally Lipschitz initial datum g:R^n→R. L is finite, convex and superlinear; H=L*. The Hopf–Lax expression is u(x,t)=inf_y {t L((x-y)/t)+g(y)} for all x and every t>0, with continuous extension g at t=0. These are global hypotheses, not only hypotheses at a minimizer.

Lemma3 (p.129) adds a real constant C with g(x+z)-2g(x)+g(x-z)≤C|z|² for all x,z. It concludes the identical inequality for u(·,t), with the **same C**, for every x,z and every t>0. There is no strict positivity assumption on C and no new time-dependent constant. Its proof chooses a minimizer at x and uses the competitors y±z.

## Comparison and verdict

Verdict: PASS

The source's same-constant semiconcavity inequality, its global quantifiers, and its standing assumptions are preserved. The use of a real infimum is justified by the convex-superlinear/Lipschitz assumptions; the target does not assume that the infimum is already attained or that the solution has second derivatives.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `n : ℕ` | ruled | `plan.md` section 14 permits concrete Euclidean settings; the additional zero-dimensional case is proved below. |
| `L : EuclideanSpace ℝ (Fin n) → ℝ` | standing | Source finite convex Lagrangian. |
| `g : EuclideanSpace ℝ (Fin n) → ℝ` | standing | Source initial datum. |
| `K : NNReal` | standing | Explicit nonnegative Lipschitz constant for g. |
| `C : ℝ` | source | The constant in (34); the source does not assume C>0. |
| `hL : ConvexOn ℝ univ L` | standing | Standing convexity of the Lagrangian. |
| `hLs : Superlinear L` | standing | Standing superlinear growth. |
| `hg : LipschitzWith K g` | standing | Standing equation (20), not an ad hoc restriction added to control the infimum. |
| `hg_sc` | source | Exactly (34), with the same C. |
| `x` quantified inside `hg_sc` | source | Every center of the initial-data second difference. |
| `z` quantified inside `hg_sc` | source | Every increment, including zero. |
| `t : ℝ` | source | Arbitrary time. |
| `ht : 0 < t` | source | The source conclusion is for positive time. |
| `x : EuclideanSpace ℝ (Fin n)` in conclusion | source | Arbitrary spatial center. |
| `z : EuclideanSpace ℝ (Fin n)` in conclusion | source | Arbitrary increment. |
| `y` in each `hopfLaxInf` | standing | Whole-space minimization from (21). |
| `q` in `Superlinear L` | standing | Arbitrary spatial direction at large norm. |
| `Superlinear`'s norm-infinity limit | standing | Source superlinear growth; not a pointwise or single-ray surrogate. |
| Canonical Euclidean/real instances | typing | Realization of R^n and scalar arithmetic, without extra mathematical assumptions. |

No project structure/bundle occurs: `hopfLax`, `hopfLaxInf`, and `Superlinear` have only the parameters displayed here and no hidden fields.

**Independent proof and generality.** Convexity implies continuity of finite L; superlinearity yields L(q)≥K‖q‖−M globally. Lipschitz continuity gives g(y)≥g(x)−K‖x−y‖, so the objective is bounded below by g(x)−tM. It is nonempty. Choose an ε-minimizer y for u(x,t). At x+z and x−z choose the competitors y+z and y−z. In all three evaluations the Lagrangian argument is (x−y)/t. Their Lagrangian terms cancel, leaving the initial-data second difference plus 2ε. Applying `hg_sc` and sending ε to zero proves the same bound C‖z‖². No smoothness is used, so the disclosed weakening of the source's smooth Hamiltonian setting is legitimate in the concrete Euclidean setting of `plan.md` section 14. At n=0, every point and increment is zero; the conclusion is 0≤0, for every C. For n>0, a globally Lipschitz g satisfying this condition cannot have C<0: the second difference is bounded below by −2K‖z‖ whereas C‖z‖² would be more negative for large z.

**Source against note.** Printed p.129, Lemma3, was checked visually to distinguish ≤ from OCR's `<`. The note states exactly that lemma with its §3.3.2 standing assumptions made explicit. The title and Statement correctly distinguish this result from the different semiconcavity estimate induced by uniformly convex H. The old Fidelity bullet saying the definitions have no notes/wikilinks and live outside `Spec/` is stale; `docs/SPEC_CHANGES.md` records their move to `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean` and creation of definition notes. This does not affect the mathematical Statement.

**Note against Lean.** `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean:100` quantifies C before `hg_sc` and uses that very C after all t,x,z. The scalar square is ‖z‖², the second difference has coefficients 1,−2,1, and positive time appears explicitly. All hypotheses match the note. No challenge was supplied, and no challenge/kernel check is claimed here.

**Definitions.** Body: PASS—the positive-time branch of `hopfLax` is the given infimum. Carrier/type: PASS—R-valued functions on R^n, with finiteness established under the theorem assumptions. Representatives: PASS—no quotient representatives. Characterization: PASS—the bounded-below nonempty infimum and ε-minimizer property characterize the true value. Choice: PASS—neither the theorem's value nor C depends on a chosen minimizer; auxiliary ε-minimizers disappear. `Superlinear` is the stated norm-infinity limit; q=0 is eventually excluded in positive dimension. The vacuous n=0 growth condition was handled independently.

**Vacuity, junk, dependence.** L(q)=‖q‖², g=0, K=0, C=0, t=1 witness satisfiability. Positive time makes t⁻¹ genuine; the global lower bound prevents `iInf` from returning a fallback for an unbounded-below family. No derivatives or integrals occur. The conclusion introduces no new constant: C is exactly the supplied semiconcavity constant, independent of t,x,z and of any optimizer. The source permits this and states it. At t=0 the same inequality is the hypothesis itself, so limiting the theorem to t>0 follows the source rather than hiding a failed endpoint.

**Readability, weak targets and known traps.** All assumptions have standard meanings and no theorem is hidden in a bundle. This is the full second-difference conclusion, not an assumption about an already semiconcave solution. Compact-support, L∞-duality, vector-valued and L¹-subsequence traps are inapplicable. The relevant conditional-infimum trap is explicitly resolved above.

## Mechanical warnings

The coordinator ran read-only `python3 tools/mfg.py coherence`; I read the complete output in `/tmp/lean4mfg-audit-coherence.txt`. Exit status 1 is explained by stale built book and status editions. The three warnings concern open tasks for GPSM15-Lemma-Parameters, GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters; an aggregate note reports 388 upstream declarations without notes. None names this statement or its project definitions, and no nullary-`Prop` warning appears for it. This review does not claim global coherence passed, does not audit all upstream declarations, and performs no build or audit registration.
