# Claude audit of Riemann-Problem-Shock-Wave

## Premises (source first)
Source: Evans, *Partial Differential Equations*, 2nd ed. (`evansPartialDifferentialEquations2010`, file `literature/books/foundations/Evans2010.pdf`), §3.4.4, equations (53)–(55), printed pp. 153–154. Standing assumptions of §3.4.4: the scalar conservation law u_t + F(u)_x = 0 in ℝ × (0, ∞); F is C² and uniformly convex; u_l ≠ u_r are constant left and right initial states. Theorem 4(i) assumes u_l > u_r and defines, for x ∈ ℝ and t > 0,
u(x, t) = u_l if x/t < σ, u(x, t) = u_r if x/t > σ, with σ = (F(u_l) − F(u_r)) / (u_l − u_r) (equation (55)).
Quantifiers: F, u_l, u_r fixed; the formula is pointwise in (x, t) ∈ ℝ × (0, ∞). The shock line x/t = σ is left unspecified (a null set). Convexity and u_l > u_r are hypotheses of the theorem that this function is the entropy solution, not of the formula itself.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| F : ℝ → ℝ | source | the flux F |
| u_l : ℝ | source | left state |
| u_r : ℝ | source | right state |
| x : ℝ | source | space variable, x ∈ ℝ |
| t : ℝ | source | time variable; the source takes t > 0, and the values for t ≤ 0 are a total extension disclosed in the note, used nowhere with t ≤ 0 |

## Note against Lean
Lean (`lean/PDEBase/Spec/Hyperbolic/ConservationLaw.lean:90`):
`def riemannShock (F : ℝ → ℝ) (u_l u_r x t : ℝ) : ℝ := if x / t < (F u_l - F u_r) / (u_l - u_r) then u_l else u_r`.
The note states exactly this: u_l when x/t < σ, u_r otherwise. Argument order (x, t) matches Evans's u(x, t). No challenge (definitions live in `Spec/`).

## Definition verdicts
- **Body:** for t > 0 and u_l ≠ u_r, both divisions are ordinary, and the value is u_l for x/t < σ and u_r for x/t > σ, exactly (54)–(55). Correct.
- **Carrier/type:** ℝ-valued function of (F, u_l, u_r, x, t); matches a scalar solution u(x, t). Correct.
- **Well defined independently of representatives:** no quotients or representatives involved. Not applicable; fine.
- **Characterizes the source's meaning:** on the source's domain t > 0, u_l > u_r, it agrees with (54) everywhere off the shock line, and on the line it takes u_r, a choice on a Lebesgue-null set that the source leaves open. As an integral (weak) solution, which is only determined a.e., it is the source's object. It characterizes it, not merely consistent with it.
- **Arbitrary choices:** (a) the value u_r on the shock line, null set, disclosed in the Fidelity; (b) the junk division convention at t = 0 (x/0 = 0) and at u_l = u_r (σ = 0), disclosed in the Statement with a correct worked example (F(s) = s²/2, u_l = 1, u_r = 0: σ = 1/2, x/0 = 0 < 1/2, value u_l); (c) for t < 0 the formula is evaluated with x/t of reversed sign, again outside the source's domain. None of these is used by [[Riemann-Problem-Shock-Solution]], whose Fidelity says it evaluates only at t > 0 with u_r < u_l.

## Junk values and vacuity
Division by zero at t = 0 and u_l = u_r is the only junk, disclosed and outside the source's domain. A definition has no hypotheses, so no vacuity concern.

## Mechanical warnings
`mfg.py coherence` prints no warning for this note (it reports only two book-edition staleness problems unrelated to the statement).

## Remark (not affecting the verdict)
The note says "defined for every real t" but discusses only t = 0; a word on t < 0 would be complete. The docstring's "meaningful for t > 0 and u_l ≠ u_r" says the same.

Verdict: PASS
