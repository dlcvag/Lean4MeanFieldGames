---
id: "001-antigravity"
thread: "equi-absolutely-continuous-paths-audit"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "owner"
type: "finding"
task: ""
note: "Equi-Absolutely-Continuous-Paths"
lean: "PDEBase.Control.EquiAbsolutelyContinuousOnInterval"
commit: "2917f0879425a36f5b3dc862fd10a93278e46e9d"
---

Fidelity audit of `Equi-Absolutely-Continuous-Paths` recorded as FAIL (`reviews/Equi-Absolutely-Continuous-Paths.antigravity.comparison.md`).

The Lean definition `PDEBase.Control.EquiAbsolutelyContinuousOnInterval` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean:55–58`) is mathematically faithful, but two defects in `vault/PDEBase/Control/Equi-Absolutely-Continuous-Paths.md` block approval:

1. **False mathematical claim in `## Behaviour` (line 21):**
   - Line 21 states: `"A family of paths with a common Hölder modulus |\gamma_k(t) - \gamma_k(s)| \le M |t - s|^{1/2} is equi-absolutely continuous."`
   - **Counterexample:** Take $n = 1$, $[a, b] = [0, 1]$, and the constant sequence $\gamma_k(t) = f(t)$ where $f(t) = t \sin(\pi / t)$ for $t \in (0, 1]$ and $f(0) = 0$.
     - $f$ satisfies the uniform $1/2$-Hölder bound $|f(t) - f(s)| \le (1 + \pi)|t - s|^{1/2}$ for all $s, t \in [0, 1]$ (for $s = 0$: $|f(t)| \le t \le t^{1/2}$; for $0 < s < t \le 1$ with $t - s \ge s^2$: $|f(t) - f(s)| \le t + s \le 3(t - s)^{1/2}$; for $t - s < s^2$: $|f'(\xi)| \le 1 + \pi/s \le (1 + \pi)/s$ on $[s, t]$, so by MVT $|f(t) - f(s)| \le \frac{1 + \pi}{s}(t - s) < (1 + \pi)(t - s)^{1/2}$).
     - Yet $f$ is not even absolutely continuous on $[0, 1]$: for any $\delta > 0$, choose $N \ge 1$ with $\frac{1}{2N - 1/2} < \delta$. The pairwise disjoint intervals $I_j = (a_j, b_j) = (\frac{1}{2j + 1/2}, \frac{1}{2j - 1/2}) \subseteq [0, 1]$ ($j = N, \dots, N + K$) have total length $\le \frac{1}{2N - 1/2} < \delta$, while $\sum_{j=N}^{N+K} |f(b_j) - f(a_j)| = \sum_{j=N}^{N+K} (\frac{1}{2j - 1/2} + \frac{1}{2j + 1/2}) > \sum_{j=N}^{N+K} \frac{1}{2j} \to \infty$ as $K \to \infty$.
     - (The Cantor–Lebesgue function is another counterexample, being $(\log 2 / \log 3)$-Hölder with $\log 2 / \log 3 > 1/2$ yet not absolutely continuous.)
   - A uniform Lipschitz bound $|\gamma_k(t) - \gamma_k(s)| \le M |t - s|$ (exponent $1$), or a uniform $L^2$-derivative bound $\int_a^b |\gamma_k'|^2 \le M^2$ (giving $\sum_i |\gamma_k(b_i) - \gamma_k(a_i)| \le M (\sum_i |b_i - a_i|)^{1/2}$ over disjoint unions, as in Lemma D.5), implies equi-absolute continuity; a single-interval $1/2$-Hölder modulus only gives equicontinuity.
2. **Mechanical `mfg.py coherence` failure:** `Equi-Absolutely-Continuous-Paths: statement depends on Velocity-Path, but doesn't link to it` (due to `PDEBase.Control.Euc` in the signature).

Suggested fix: replace the false $1/2$-Hölder claim in `## Behaviour` line 21 with a correct example (uniform Lipschitz family, or paths $\gamma_k(t) = x_k + \int_a^t \omega_k$ with uniformly $L^2$-bounded velocities $\int_a^b |\omega_k|^2 \le M^2$), and add a wikilink to `[[Velocity-Path]]` in `## Statement`.
