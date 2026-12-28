Verdict: PASS

# Audit comparison: `Taylor-Poly-Remainder-Bound`

- **Note:** `vault/AnalysisBase/Holder/Taylor-Poly-Remainder-Bound.md`
- **Lean declaration:** `AnalysisBase.Holder.norm_sub_taylorPoly_le_of_norm_iteratedFDeriv_le`
- **Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets` (`Challenges/AnalysisBase/Holder/TaylorJets.lean:104-111`)
- **Source:** None (`sources: []`, `tags: ["analysis", "holder-spaces", "project-lemma"]`). Audited as a project lemma (`plan.md` section 7).
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Intended mathematical statement (project lemma, no printed source)

Let $E$ be a real normed space and $F$ a real Banach space. Let $U \subseteq E$ be open and convex, $k \in \mathbb{N}$, and $u : E \to F$ of class $C^{k+1}$ on $U$. If $M \in \mathbb{R}$ satisfies $\|D^{k+1} u(z)\| \le M$ for all $z \in U$ (operator norm on $(k+1)$-linear maps), then for all $x_0, x \in U$,
$$\|u(x) - T_k u(x_0; x)\| \le \frac{M}{(k+1)!} \|x - x_0\|^{k+1}.$$

## Proof sketch (`plan.md` section 7)

Let $y = x - x_0$ and $\gamma(s) = u(x_0 + s y)$. Because $U$ is convex and $x_0, x \in U$, we have $x_0 + s y \in U$ for every $s \in [0, 1]$; because $U$ is open and $u$ is $C^{k+1}$ on $U$, `iteratedDeriv_comp_add_smul_of_contDiffOn` applies on $[0, 1]$ and yields $\gamma^{(j)}(s) = D^j u(x_0 + s y)[y, \dots, y]$ for all $j \le k + 1$. Since $F$ is complete (`[CompleteSpace F]`) and $\gamma$ is $C^{k+1}$ on a neighbourhood of $[0, 1]$, the one-variable Taylor formula with integral remainder gives
$$u(x) - T_k u(x_0; x) = \gamma(1) - \sum_{j=0}^{k} \frac{\gamma^{(j)}(0)}{j!} = \frac{1}{k!} \int_0^1 (1 - t)^k D^{k+1} u(x_0 + t y)[y, \dots, y]\,dt.$$
For every $t \in [0, 1]$, `hM` at $z = x_0 + t y \in U$ and the multilinear operator-norm bound give
$$\|(1 - t)^k D^{k+1} u(x_0 + t y)[y, \dots, y]\| \le (1 - t)^k M \|y\|^{k+1}.$$
(Also $0 \le \|D^{k+1} u(x_0)\| \le M$, so no sign assumption on $M$ is needed.) Taking the norm under the integral and evaluating $\int_0^1 (1 - t)^k\,dt = \frac{1}{k + 1}$ yields
$$\|u(x) - T_k u(x_0; x)\| \le \frac{M}{k! (k + 1)} \|y\|^{k+1} = \frac{M}{(k + 1)!} \|x - x_0\|^{k+1}.$$

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` | ruled (plan.md section 7, project lemma) | Domain and codomain spaces |
| `[NormedAddCommGroup E] [NormedSpace ℝ E]` | typing | Real normed space structure on `E` |
| `[NormedAddCommGroup F] [NormedSpace ℝ F]` | typing | Real normed space structure on `F` |
| `[CompleteSpace F]` | ruled (plan.md section 7, project lemma) | Completeness of `F` for the Banach-valued Bochner integral remainder |
| `{k : ℕ}`, `{u : E → F}`, `{U : Set E}`, `{x₀ x : E}`, `{M : ℝ}` | ruled (plan.md section 7, project lemma) | Order, function, set, points, and bound constant |
| `(hU : IsOpen U)` | ruled (plan.md section 7, project lemma) | Makes `ContDiffOn` agree with `ContDiffAt` at each point of `U` |
| `(hconv : Convex ℝ U)` | ruled (plan.md section 7, project lemma) | Keeps the segment from `x₀` to `x` inside `U` |
| `(hu : ContDiffOn ℝ (k + 1 : ℕ) u U)` | ruled (plan.md section 7, project lemma) | `C^{k+1}` regularity on `U` |
| `(hx₀ : x₀ ∈ U)`, `(hx : x ∈ U)` | ruled (plan.md section 7, project lemma) | Endpoints in `U` |
| `(hM : ∀ z ∈ U, ‖iteratedFDeriv ℝ (k + 1) u z‖ ≤ M)` | ruled (plan.md section 7, project lemma) | Uniform operator-norm bound on `D^{k+1} u` over `U` (implies `M ≥ 0` since `x₀ ∈ U`) |

## Constants, witnesses, and checks

- **Constants and witnesses:** Explicit constant `1 / (k + 1)!` times `M`; no existential witnesses or hidden constants.
- **Vacuity and junk values:** Non-vacuous (e.g., any degree-`k` polynomial with `M = 0`). `hU` and `hu` ensure all derivatives up to order `k + 1` along the segment are true derivatives (no `iteratedFDeriv` zero fallbacks); `γ^{(k+1)}` is continuous on the compact interval `[0, 1]` so the Bochner integral is genuinely integrable; `(k + 1)! ≥ 1` avoids division by zero.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1865 notes, 0 problems` with no warnings for `Taylor-Poly-Remainder-Bound`.
