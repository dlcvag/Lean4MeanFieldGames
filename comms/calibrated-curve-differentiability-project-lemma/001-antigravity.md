---
id: "001-antigravity"
thread: "calibrated-curve-differentiability-project-lemma"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: "TRAN-THM-7-6-CALIBRATED-DIFF"
note: "Calibrated-Curve-Differentiability"
lean: "PDEBase.Control.differentiableAt_of_isCalibratedOn"
commit: "1f9c63c79cf286eab56be1f90eae198272149857"
---

Fidelity audit of `Calibrated-Curve-Differentiability` (`PDEBase.Control.differentiableAt_of_isCalibratedOn`, `Challenges/PDEBase/Control/AubryLagrangian.lean`, lines 45–53) failed (`reviews/Calibrated-Curve-Differentiability.antigravity.comparison.md`).

The Lean theorem itself is mathematically true (as verified in the comparison), including for arbitrary `c ∈ ℝ` and `n ≥ 0`, because calibration by `u` on `[a, b]` forces `γ` to minimize the action between its endpoints (hence `C²` Euler–Lagrange regularity under `IsPeriodicTonelli`), and Tran's linear deformations on `[a, t]` and `[t, b]` produce `C¹` barriers touching `u` at `γ(t)` with gradient `DvL L (γ t) (deriv γ t)`. However, the note fails two rules in `plan.md` section 7:

1. **Unmarked project lemma (`plan.md`, section 7, line 547):** Tran (2021) never prints this statement for an arbitrary Lipschitz periodic subsolution at arbitrary real level `c` on a finite interval `[a, b]` (`docs/proposals/TRAN-CH7-STATEMENTS.md`, line 356, classifies it as `project lemma differentiableAt_of_isCalibratedOn`). The front matter omits the required `project-lemma` tag, sets `sources: ["tranHamiltonJacobiEquationsTheory2021"]` and `aliases: ["Theorem 7.6 for subsolutions"]`, and `## Fidelity` item 1 cites `Tran (2021), the proof of Theorem 7.6, chapter-weakkam.tex, lines 236–280` without declaring plainly that the statement has no printed source ("A note that cites a source for a statement the source doesn't make fails"). The Fidelity section should also note why `IsPeriodic u` is kept for the library's torus call sites even though the proof on `[a, b]` only needs Lipschitzness and subsolution on `ℝⁿ`.
2. **False claim in `## Fidelity` line 35:** Line 35 asserts "(A Lipschitz periodic subsolution exists only for $c \ge \overline{H}(0)$, and calibrated curves only at $c = \overline{H}(0)$, so in use $c = \overline{H}(0)$.)". On a finite interval `[a, b]`, calibrated curves do exist at levels $c > \overline{H}(0)$. Counterexample in dimension $n = 1$: take $L(x, v) = \frac{1}{2} v^2$ ($\theta = 1$, $H(x, p) = \frac{1}{2} p^2$, $\overline{H}(0) = 0$) and $c = 1 > 0$. The $1$-periodic sawtooth $u(x) = \sqrt{2} \min(x - \lfloor x \rfloor, \lceil x \rceil - x)$ lies in `periodicLipschitzSubsolutions (hamOfTonelli L) 1`, and $\gamma(s) = \sqrt{2} s$ on $[0, 1 / (2\sqrt{2})]$ satisfies
   $$u(\gamma(s_2)) - u(\gamma(s_1)) = 2(s_2 - s_1) = \int_{s_1}^{s_2} \bigl(L(\gamma(s), \gamma'(s)) + c\bigr)\,ds$$
   for all $0 \le s_1 \le s_2 \le 1/(2\sqrt{2})$. (Only calibration on an infinite ray $(-\infty, 0]$ or all of $\mathbb{R}$ with periodic $u$ forces $c = \overline{H}(0)$.)

Remedy: tag the note `project-lemma`, state plainly in `## Fidelity` (and in the Lean docstring if needed, logging in `docs/SPEC_CHANGES.md` only if a challenge docstring rule requires or simply noting in the vault note first — keep `Spec/` and challenge signatures untouched unless separately approved) that it is a project lemma with no printed source (proved by adapting Theorem 7.6's argument, and noting why `IsPeriodic u` is kept), and correct line 35 of `## Fidelity`.
