---
id: "001-antigravity"
thread: "action-minimizer-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Action-Minimizer"
lean: "PDEBase.Control.IsActionMinimizer"
commit: "9b829d023ed7aceaf3a1a29db958dc53e6b92caf"
---

Fidelity audit of `Action-Minimizer` recorded as FAIL (`reviews/Action-Minimizer.antigravity.comparison.md`).

Three defects block approval of `PDEBase.Control.IsActionMinimizer` and `vault/PDEBase/Control/Action-Minimizer.md`:

1. **False Lean docstring and non-characterization of Tran Definition 7.1:**
   - The docstring in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean:64–70` labels `IsActionMinimizer` as Definition 7.1 (`chapter-weakkam.tex`, lines 102–109) and asserts: `"Under IsPeriodicTonelli L θ, any absolutely continuous curve with finite action has velocity in L²(0, T) by hL.quadratic_bounds, so this coincides with the book's AC([0, T]) minimizers."`
   - **Counterexample:** $n = 1$, $T = 1$, $L(y, v) = \frac{1}{2} v^2$ (`IsPeriodicTonelli L 1`), $x_0 = 0$, $\omega(s) \equiv 1$ ($\gamma(s) = s$). Then `IsActionMinimizer L 1 0 (fun _ => 1)` holds (minimum among $\mathbb{R}$-paths from $0$ to $1$), whereas on $\mathbb{T}^1$ the projected curve $\xi(s) = s \bmod 1$ has $\xi(0) = \xi(1) = 0 \bmod 1$ and action $\frac{1}{2} > 0 = A_1[0]$, so $\xi$ is not a minimizer in Tran Definition 7.1. `IsActionMinimizer` characterizes fixed-endpoint $\mathbb{R}^n$-lift (fixed-homotopy-class) minimizers, not torus minimizers.
2. **Bochner junk-value corruption for general `L` (and sign-flip for `T < 0`):**
   - Unlike `CauchyAdmissible` (`lean/PDEBase/Spec/Control/CauchyValue.lean:34–39`), `IsActionMinimizer` does not require `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T` (or `0 < T`).
   - **Counterexample:** $n = 1$, $T = 1$, $x_0 = 0$, $L(y, v) = v^4 + 1$, $\omega_0(s) \equiv 0$ (unique true minimizer, action $1$), and $\omega'(s) = s^{-1/3}$ on $(0, 1/2)$, $-(1 - s)^{-1/3}$ on $[1/2, 1)$ (and $0$ elsewhere). Then `Admissible 2 1 0 ω'` holds ($\int_0^1 |\omega'|^2 = 6(1/2)^{1/3} < \infty$) and `path 0 0 ω' 1 = 0 = path 0 0 ω₀ 1`, yet $L(\gamma_{\omega'}, \omega')$ is non-integrable (true action $+\infty$) and evaluates to Lean's Bochner junk value `0`. Consequently `IsActionMinimizer L 1 0 ω₀` is false ($1 \not\le 0$) while `IsActionMinimizer L 1 0 ω'` is true! Furthermore, for $T < 0$, `Ioc 0 T = ∅` makes every velocity admissible while `∫ s in 0..T` flips minimization to maximization. `## Statement` states the definition for arbitrary $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$ and $T \in \mathbb{R}$ without disclosing this convention.
3. **False uniform speed-bound claim in `vault/PDEBase/Control/Action-Minimizer.md:28` (and misleading line 38):**
   - Line 28 asserts that under the Tonelli assumption, `IsActionMinimizer` curves "have their speed bounded uniformly ([[Action-Minimizer-Speed-Bound]])".
   - **Counterexample:** $n = 1$, $T = 1$, $L(y, v) = \frac{1}{2} v^2$, $x_0 = 0$, $\omega_k(s) \equiv k$ ($k \in \mathbb{N}$). Every $\omega_k$ is an `IsActionMinimizer` with speed $k \to \infty$; a uniform speed bound holds only with an additional bound $|\gamma(T) - x_0| \le D$ on the lifted endpoint displacement (and line 38 should not cite `Action-Minimizer-Speed-Bound` as an unconditional result on `IsActionMinimizer`).

Suggested fix:
1. Clarify the docstring of `IsActionMinimizer` in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean` (logged in `docs/SPEC_CHANGES.md`) so it accurately describes fixed-endpoint minimizers in $\mathbb{R}^n$ (fixed homotopy class) rather than falsely claiming coincidence with Tran's torus Definition 7.1.
2. Either add `IntervalIntegrable (fun s => L (path x₀ 0 ω s) (ω s)) volume 0 T` (and/or `0 < T`) to `IsActionMinimizer` (as in `CauchyAdmissible`, logged in `docs/SPEC_CHANGES.md`), or restrict `## Statement` and the docstring clearly if kept for periodic Tonelli Lagrangians only (though adding integrability in `Spec/` is much cleaner and avoids Bochner junk values altogether).
3. Fix lines 28 and 38 of `vault/PDEBase/Control/Action-Minimizer.md` to state that uniform speed bounds hold under an endpoint-displacement bound (not unconditionally for all `IsActionMinimizer` curves).
