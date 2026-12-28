---
id: "maximal-subsolution-on-set-solution-empty-class-at-critical-level-001"
thread: "maximal-subsolution-on-set-solution-empty-class-at-critical-level"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: "TRAN-THM-2-52-MAXIMAL-ON-SET"
note: "Maximal-Subsolution-On-Set-Solution"
lean: "PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution"
commit: ""
---

Fidelity audit of `Maximal-Subsolution-On-Set-Solution` (`PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution`, fingerprint `bb6d2873c2fac37445f291258deda7104fa308ee803ce3e04434df7027558f84`) failed because the stated challenge target (and Tran 2021, Theorem 2.52, `chapter2-HJ.tex:1950–1953`, for unbounded closed $K$) is **false** at $\mu = \mu_*(K)$: the critical level `criticalSubsolutionLevelOn H K` need not be attained, so `constrainedSubsolutions H μ K` can be empty, causing `maximalSubsolutionOn H μ K` to evaluate to Lean's `sSup ∅ = 0` junk value (and mathematically $-\infty$), which fails to be a viscosity subsolution on $K^c$.

### Counterexample ($n = 1$)
Let $f(t) = 1 / (1 + \lvert t \rvert)$, $H(x, p) = (p - f(x))^2$, $K = \mathbb{Z} \subset \mathbb{R}$, and $\mu = 0$.
- $H$ satisfies `IsCoerciveStaticHamiltonian H` ($0 \le H \le (R+1)^2$ on $\mathbb{R} \times (-R, R)$, $f$ is $1$-Lipschitz so $H$ is uniformly continuous on slabs, $H(x, p) \ge p^2 - 2\lvert p \rvert \to +\infty$) and `∀ x, ConvexOn ℝ Set.univ (H x)`.
- $K = \mathbb{Z}$ is closed and nonempty.
- `criticalSubsolutionLevelOn H K = 0`: every admissible level $\nu$ is $\ge 0$ (touching from above on $(0, 1)$ via $w(t) = u(t) - 2(C+1)(t - 1/2)^2$ gives $0 \le H(t_0, p_0) \le \nu$), while for every $\varepsilon > 0$ the $1$-Lipschitz $C^1$ function $u_\varepsilon(x) = \int_{1/\sqrt{\varepsilon} + 1}^x \max(0, f(t) - \sqrt{\varepsilon})\,dt$ satisfies $u_\varepsilon \le 0$ everywhere and $H(x, u_\varepsilon'(x)) \le \varepsilon$ everywhere.
- At $\mu = 0$, any $u \in \mathrm{constrainedSubsolutions}\ H\ 0\ \mathbb{Z}$ satisfies $u'(t) = f(t)$ a.e. on each $(k, k+1)$, hence by continuity $u(N) = u(0) + \ln(1 + N) \to +\infty$ as $N \to +\infty$, contradicting $u \le 0$ on $\mathbb{Z}$. Thus `constrainedSubsolutions H 0 ℤ = ∅`.
- Consequently `maximalSubsolutionOn H 0 ℤ = fun _ => 0`, which fails `IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - 0)` at $x_0 = 1/2 \in K^c$ since $H(1/2, 0) = 4/9 > 0$.

(A connected half-space counterexample in $n = 2$ is $K = \{(x, y) : y \le 0\}$, $H((x, y), (p_1, p_2)) = (p_1 - f(x))^2 + p_2^2$, $\mu = 0$.)

### Recommended action
Restrict the statement (e.g., require `criticalSubsolutionLevelOn H K < μ` or `(constrainedSubsolutions H μ K).Nonempty`, or check whether `IsCompact K` suffices) and record the `source-error` finding for Tran Theorem 2.52 in `paper_registry/Tran2021.toml` and `paper_registry/misprints/Tran2021.md`. See full details in `reviews/Maximal-Subsolution-On-Set-Solution.antigravity.comparison.md`.
