# Fidelity comparison: Ball-Poincare-C1

Auditor: claude (Anthropic family), 2026-12-06. Audited in the clone of packet P-ENDPOINT-BALL-POINCARE (branch `work/P-ENDPOINT-BALL-POINCARE`, HEAD 97cff4f8).

Re-audit of a changed statement. My comparison of 22 November 2026 (at d45dbde6) failed the note because `hp_top : p ≠ ⊤` left out the endpoint p = infinity with no reason. Since then the challenge and the library theorem have dropped `hp_top` (logged in `docs/SPEC_CHANGES.md`, entry of 5 December 2026), and the note's Statement, Proof idea and Fidelity were rewritten. This comparison is redone from scratch on the current note, challenge and Lean statement; it replaces the earlier one.

Sources were read from the main checkout (`literature/books/foundations/Evans2010.pdf` and `EvansGariepy2015.pdf`), since the clone has no `literature/` folder. The output of `mfg.py coherence` will be attached by the recorder: I ran no build and no coherence command for this audit.

## Source premises (written before reading the note's Lean or the challenge)

Evans, Partial Differential Equations, 2nd ed., Section 5.8.1, Theorem 2 (Poincare's inequality for a ball), printed p. 291 (PDF p. 306, page image read; PDF p. 305 is printed p. 290). Notation on that page: (u)_{x,r} is the average of u over the ball B(x,r).

- Assumed: 1 <= p <= infinity (endpoint included).
- Quantifiers: there exists a constant C, depending only on n and p, such that for each ball B(x,r) in R^n and each u in W^{1,p}(B^0(x,r)), the L^p(B(x,r)) norm of u - (u)_{x,r} is at most C r times the L^p(B(x,r)) norm of Du. So C is chosen after n and p and before x, r, u.
- Standing conventions: Lebesgue measure on R^n, n >= 1 implicitly; |Du| is the Euclidean norm of the gradient; L^infinity norm is the essential supremum; r > 0 (a ball).
- Proof in the source: the unit-ball case from Theorem 1 (printed p. 290, compactness, also for 1 <= p <= infinity), then scaling.

Evans-Gariepy, Measure Theory and Fine Properties of Functions, revised ed., Section 4.5.2, Theorem 4.9, printed p. 165 (PDF p. 181): the Sobolev-Poincare inequality with L^{p*} on the left, for 1 <= p < n and f in W^{1,p}(B^0(x,r)). Its proof, Step 1, printed p. 166 (PDF p. 182), derives for C^1 functions the L^p estimate (star): average of |f - (f)_{x,r}|^p <= C r^p average of |Df|^p, from Lemma 4.1 (printed p. 164, 1 <= p < infinity, f in C^1(B(x,r))). This is a secondary source for the finite-p proof only.

## Statements compared

Note (Statement): for n >= 0 and 1 <= p <= infinity there is C = C(n,p) > 0 such that for every x, every r > 0 and every u : R^n -> R of class C^1 near each point of the closed ball, the L^p(B(x,r)) norm of u minus its ball average is at most C r times the L^p(B(x,r)) norm of Du; p = infinity is the essential supremum; dimension zero included.

Challenge `Challenges/AnalysisBase/Sobolev/MorreyC1.lean` and library `lean/AnalysisBase/Sobolev/MorreyC1.lean` (line 182): both read

`theorem ball_poincare_c1 {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) : ∃ C : ℝ, 0 < C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}, 0 < r → ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ}, (∀ y ∈ Metric.closedBall x r, ContDiffAt ℝ 1 u y) → eLpNorm (fun y => u y - ⨍ z in Metric.ball x r, u z) p (volume.restrict (Metric.ball x r)) ≤ ENNReal.ofReal C * ENNReal.ofReal r * eLpNorm (fderiv ℝ u) p (volume.restrict (Metric.ball x r))`

The two signatures are identical token for token, under the same `open MeasureTheory Metric Set Filter` and `open scoped ENNReal NNReal Topology` in the same namespace `AnalysisBase.Sobolev`. `MorreyC1.json` still names the theorem; the other two targets of the challenge are unchanged (`morrey_inequality_c1` keeps its finite exponent, which is not part of this note). The diff of the challenge since d45dbde6 removes only `(hp_top : p ≠ ⊤)` and edits two docstrings.

## Binder table (ball_poincare_c1)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| n : N | typing | The dimension. Evans takes n >= 1 implicitly; n = 0 is included and true trivially (u is constant on a one-point space, so the left side is 0). |
| p : extended nonnegative reals | source | Evans's exponent, with p = infinity represented by top. |
| hp : 1 <= p | source | Evans: 1 <= p <= infinity. No upper bound is assumed, matching the source; the former hp_top is gone. |
| existence of C : R with 0 < C, chosen after n and p and before x, r, u | source | C depends only on n and p, as in Evans. |
| x : EuclideanSpace R (Fin n) | source | Centre of each ball B(x,r) in R^n. |
| r, 0 < r | standing | A ball has positive radius. |
| u : EuclideanSpace R (Fin n) -> R | source | Real-valued function, as in Evans. |
| for all y in closedBall x r, ContDiffAt R 1 u y | ruled (plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026) | Restricts W^{1,p}(B^0(x,r)) to functions C^1 near the closed ball. The title and Statement name the C^1 class, the Statement is true as written (sketch below), and the Fidelity section says Evans's theorem is for W^{1,p} and that Lean is restricted to this C^1 class. |
| conclusion: eLpNorm (u - set average over ball) p on the ball <= ofReal C * ofReal r * eLpNorm (fderiv u) p on the ball | source | Estimate (7). The operator norm of fderiv u y : E ->L R equals the Euclidean norm of the gradient; eLpNorm with restricted Lebesgue measure is the L^p(B(x,r)) norm, and at p = top it is the essential supremum on the ball. |

No binder is `excess`. The dropped hypothesis is logged in `docs/SPEC_CHANGES.md` (5 December 2026), and dropping it only strengthens the statement.

## Truth of the statement (own sketch, both cases)

Fix n >= 1, x, r > 0, and u that is C^1 at every point of the closed ball B' = closedBall x r. Then u and Du are continuous on the compact B', so u is integrable on B = ball x r, Du is bounded on B, and every quantity in the inequality is finite.

p = infinity (constant C = 2). Let K = sup over B of |Du|. Since Du is continuous on the open set B and Lebesgue measure gives positive mass to nonempty open sets, the essential supremum of |Du| on B equals K. For y, z in B the segment [y,z] lies in the convex ball, and the mean value inequality gives |u(y) - u(z)| <= K |y - z| <= 2 r K. Hence |u(y) - (u)_{x,r}| = |average over z of (u(y) - u(z))| <= 2 r K for every y in B, so the essential supremum of |u - (u)_{x,r}| on B is at most 2 r K = 2 r ||Du||_{L^infinity(B)}. This is the inequality with C = 2, independent of n.

1 <= p < infinity. By Jensen, average of |u - (u)_{x,r}|^p <= double average of |u(y) - u(z)|^p, and Lemma 4.1 of Evans-Gariepy (for C^1 functions on the ball, which u is) with the bound of the integral of |y - z|^{1-n} over B by C r gives (star), that is ||u - (u)_{x,r}||_p <= C(n,p) r ||Du||_p. This is the library's finite-p route.

n = 0: the space is a single point with Lebesgue (counting) measure 1, so u equals its average and the left side is 0 <= anything; C = 1 works.

So the statement is true at every 1 <= p <= infinity, including the endpoint that the packet added.

## Constants and witnesses

C may depend on n and p (it is chosen after both), and on nothing else: not on x, r or u. This matches Evans. The proof gives C = (2 n C0)^{1/p} for finite p, where C0 is the existential constant of `ball_potential_estimate_c1` (through `ball_poincare_lintegral` in `MorreyC1Average.lean`), C = 2 at p = infinity, and C = 1 in dimension zero. The note's claim that the finite-exponent proof chooses C = 2^{n+1} does not match the Lean (see Stale text below); this concerns only the Proof idea and the constant the proof happens to supply, not the statement, which only asserts existence of C(n,p).

## Source against note

Nothing generalized beyond Evans except the trivial n = 0 case. Restricted: W^{1,p}(B^0(x,r)) to functions C^1 near the closed ball, stated plainly in the title, Statement and Fidelity, so it is a stepping stone under the 22 November 2026 ruling. Exponent range: now the source's full range 1 <= p <= infinity. Nothing lost.

The Fidelity section is honest about the new endpoint: it says Evans's Theorem 2 covers 1 <= p <= infinity, that the p = infinity proof is a project proof for the C^1 case by the mean value inequality and averaging with constant 2, that Evans instead reduces to Theorem 1 by scaling, and that the finite-p proof is unchanged. Both page citations were checked: Evans Theorem 2 is on printed p. 291, Evans-Gariepy Theorem 4.9 on printed p. 165 and (star) in Step 1 of its proof on printed p. 166; the note correctly says the present result does not assert the L^{p*} conclusion of Theorem 4.9.

## Note against Lean

Quantifier order (n, p, then C, then x, r, u) matches. Exponent: `1 ≤ p` over the extended reals, including top, as the note says. Endpoints: p = 1 and p = infinity both included. Boundary case r > 0 matches "ball". The average is Mathlib's set average over the open ball, matching u_{x,r} in the note; the L^p quantities use `volume.restrict (Metric.ball x r)`, matching "Lebesgue measure restricted to the ball". The hypothesis on u is on the closed ball, as the note says.

## Vacuity

The hypotheses are satisfiable: every constant or linear function, and every C^1 function on R^n, satisfies the ContDiffAt hypothesis at every point; hp holds for p = 1, 2, top. Nothing forces a contradiction, and the conclusion has content for nonconstant u (for u linear and nonzero both sides are positive and finite).

## Junk values

- fderiv: under the hypothesis u is differentiable at every point of the closed ball, so fderiv on the ball is the genuine derivative, not the junk 0.
- Integral and average: u is continuous on the compact closed ball, hence integrable on the open ball, whose volume is positive and finite, so the set average is genuine (no division by 0, no junk integral 0).
- eLpNorm at p = top: Mathlib's `eLpNorm f ⊤ μ` is `eLpNormEssSup`, the essential supremum of the extended norm, which is the L^infinity norm the note describes; with continuous integrands it equals the supremum over the open ball. At finite p it is the usual (integral of norm^p)^(1/p).
- Right side infinite: cannot happen under the hypothesis (Du is bounded on the closed ball), so the inequality is not trivially satisfied by a top on the right. The proof does handle M = top for formal completeness, which is harmless.
- `ENNReal.ofReal r` with r > 0 and `ENNReal.ofReal C` with C > 0 are genuine.

## Definitions

No project-specific definition appears in the statement; it uses only Mathlib's `eLpNorm`, `fderiv`, `ContDiffAt`, set average, `Metric.ball`, `Metric.closedBall` and `volume`, each with its standard meaning. No structure or bundle hides a hypothesis.

## Readability and weak targets

Each hypothesis reads in standard language (1 <= p <= infinity; r > 0; u of class C^1 near the closed ball). The target is the source's theorem restricted to C^1 functions, which the note presents as such; it is not a lemma standing in for something else.

## Known traps

None apply: no compact-support or duality statement, the target is real-valued, and no weak compactness is used.

## Mechanical warnings

The coherence output is attached by the recorder. The statement's closure contains no project definitions and no Prop-valued definition without arguments, so I expect no warning; any warning attached later is to be read against this paragraph.

## Stale or doubtful text noticed (not affecting the verdict)

- The note's generated block (`Formal status`) still prints the old signature with `(hp_top : p ≠ ⊤)` and "Review: approved". It is generated and will be rewritten by the next export; the approval it reports is of the old version.
- The note's Proof idea ("the finite-exponent proof chooses C = 2^{n+1}") and Fidelity ("the proof supplies C = 2^{n+1} at finite p") state a constant the Lean doesn't choose: `ball_poincare_c1` takes D^{1/p} with D = 2 n C0 from `ball_poincare_lintegral`, C0 being existential from `ball_potential_estimate_c1`. The sentence predates this packet (the old Proof idea said the same). Smallest fix: drop the explicit value, or say "a constant of the form (2 n C0)^{1/p}".
- The library module docstring attributes the C^1 Poincare result to Evans-Gariepy Theorem 4.9, whose conclusion is the L^{p*} Sobolev-Poincare inequality for p < n; the L^p estimate proved here is the intermediate (star) of its proof. The note says this correctly; the module docstring is loose but not wrong in a way that affects the statement.

Verdict: PASS

Reasons: the statement is now Evans's Theorem 2 (printed p. 291) for its full range 1 <= p <= infinity, restricted to functions C^1 near the closed ball, a restriction named in the title, Statement and Fidelity as the 22 November 2026 ruling requires. The endpoint is true (sketch above, C = 2), there are no junk values or vacuity, the challenge and library signatures are identical, and the Fidelity section says plainly that the p = infinity proof is the project's own. The earlier objection is resolved.

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit b4811798 on 2026-12-06T20:34Z.

No warning or problem names this note.

Last line: coherence: 1063 notes, 1 problems
