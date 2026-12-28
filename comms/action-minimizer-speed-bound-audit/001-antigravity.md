---
id: "001-antigravity"
thread: "action-minimizer-speed-bound-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Action-Minimizer-Speed-Bound"
lean: "PDEBase.Control.minimizer_speed_bound"
commit: "510d35a5e773a46e3297ff9f0e67bb904cc4551d"
---

Fidelity audit of `Action-Minimizer-Speed-Bound` recorded as FAIL (`reviews/Action-Minimizer-Speed-Bound.antigravity.comparison.md`).

The Lean theorem `PDEBase.Control.minimizer_speed_bound` is mathematically true and implies Tran (2021) Lemma 7.2, but two defects block approval:

1. **False torus-coverage claim (`D = √n`) in note prose and docstrings:**
   - `vault/PDEBase/Control/Action-Minimizer-Speed-Bound.md:25` (`## Why it matters`) states: "On the torus any two points have lifts at distance at most $\sqrt n$, so with $D = \sqrt n$ the bound applies to all minimizers between points of $\mathbb{T}^n$."
   - `vault/PDEBase/Control/Action-Minimizer-Speed-Bound.md:36` (`## Fidelity`) repeats: "and $D = \sqrt n$ covers the torus."
   - The challenge and implementation docstrings (`Challenges/PDEBase/Control/MinimizerSpeedBound.lean:26-27`, `lean/PDEBase/Control/MinimizerRegularity.lean:1317-1318`) similarly write `(corresponding to C_T in the book, where D ≤ √n on the torus)`.
   - **Counterexample:** Take $n = 1$, $T = 1$, and $L(y, v) = \frac{1}{2}(v - 10)^2$ (satisfies `IsPeriodicTonelli L θ` with $\theta = 1$). Between $\bar\xi(0) = \bar\xi(1) = 0 \in \mathbb{T}^1$, the unique torus minimizer of $A_1[\cdot]$ is $\bar\xi(s) = 10 s \bmod 1$ (with action $0$). Every continuous lift $\tilde\xi(s) = k + 10 s$ in $\mathbb{R}$ has endpoint displacement $|\tilde\xi(1) - \tilde\xi(0)| = 10 > 1 = \sqrt{1}$. Thus $D = \sqrt{n}$ does not cover all torus minimizers; torus minimizers have lifted displacement bounded instead by a constant $D = D(L, \theta, n, T)$ obtained from quadratic coercivity of $L$ and comparison with a straight segment of length $\le \sqrt{n}$ between nearby lifts.
2. **Missing coherence wikilinks:** `mfg.py coherence` reports two failures on `Action-Minimizer-Speed-Bound` (`statement depends on Periodic-Tonelli-Lagrangian, but doesn't link to it` and `statement depends on Velocity-Path, but doesn't link to it`).

Suggested fix: replace the false $D = \sqrt{n}$ claim in `## Why it matters`, `## Fidelity`, and the docstrings (logging any challenge docstring edit in `docs/SPEC_CHANGES.md` if changed) with the correct coercivity-derived bound $D(L, \theta, n, T)$, and add wikilinks to `[[Periodic-Tonelli-Lagrangian]]` and `[[Velocity-Path]]` in `## Statement`.
