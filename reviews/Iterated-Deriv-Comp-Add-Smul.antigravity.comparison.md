Verdict: PASS

# Audit comparison: `Iterated-Deriv-Comp-Add-Smul`

- **Note:** `vault/AnalysisBase/Holder/Iterated-Deriv-Comp-Add-Smul.md`
- **Lean declarations:** `AnalysisBase.Holder.iteratedDeriv_comp_add_smul`, `AnalysisBase.Holder.iteratedDeriv_comp_add_smul_of_contDiffOn`
- **Challenge:** `Challenges.AnalysisBase.Holder.TaylorJets` (`Challenges/AnalysisBase/Holder/TaylorJets.lean:24-39`)
- **Source:** None (`sources: []`, `tags: ["analysis", "holder-spaces", "project-lemma"]`). Audited as a project lemma (`plan.md` section 7).
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Intended mathematical statement (project lemma, no printed source)

For real normed spaces $E$ and $F$, $u : E \to F$, $j \in \mathbb{N}$, $x_0, e \in E$, and $t \in \mathbb{R}$, set $\gamma(s) = u(x_0 + s e)$.
1. If $u$ is of class $C^j$ on a neighbourhood of $x_0 + t e$ (`ContDiffAt ℝ j u (x₀ + t • e)`), then $\gamma^{(j)}(t) = D^j u(x_0 + t e)[e, \dots, e]$.
2. If $U \subseteq E$ is open, $u$ is of class $C^j$ on $U$, and $x_0 + t e \in U$, the same equality holds.

## Proof sketch (`plan.md` section 7)

Proceed by induction on $j$.
- **Base case ($j = 0$):** Both sides reduce definitionally to $u(x_0 + t e)$.
- **Inductive step ($j \to j + 1$):** Assume `hu : ContDiffAt ℝ (j + 1) u (x₀ + t • e)`. By `ContDiffAt.eventually`, $u$ is $C^j$ on a neighbourhood of $x_0 + s e$ for all $s$ near $t$ (since $s \mapsto x_0 + s e$ is continuous), and `iteratedFDeriv ℝ j u` is differentiable at $x_0 + t e$ with Fréchet derivative whose evaluation on $e$ gives the $(j+1)$-st derivative slot `iteratedFDeriv ℝ (j + 1) u (x₀ + t • e) (Fin.cons e ·)`. By the inductive hypothesis, `iteratedDeriv j γ` agrees near $t$ with $s \mapsto D^j u(x_0 + s e)[e, \dots, e]$. Applying `deriv` to both sides using `Filter.EventuallyEq.deriv_eq`, the chain rule (`HasFDerivAt.comp_hasDerivAt`), and continuous multilinear evaluation (`ContinuousMultilinearMap.hasFDerivAt`) yields
  $$\gamma^{(j+1)}(t) = \bigl(D(D^j u)(x_0 + t e)(e)\bigr)[e, \dots, e] = D^{j+1} u(x_0 + t e)[e, \dots, e].$$
- **Part 2:** Since `hU : IsOpen U` and `hx : x₀ + t • e ∈ U`, `U ∈ 𝓝 (x₀ + t • e)`, so `hu.contDiffAt (hU.mem_nhds hx)` reduces directly to Part 1.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` (both) | ruled (plan.md section 7, project lemma) | Domain and codomain spaces |
| `[NormedAddCommGroup E] [NormedSpace ℝ E]` (both) | typing | Real normed space structure on `E` |
| `[NormedAddCommGroup F] [NormedSpace ℝ F]` (both) | typing | Real normed space structure on `F` |
| `{j : ℕ}`, `{u : E → F}`, `{x₀ e : E}`, `{t : ℝ}` (both) | ruled (plan.md section 7, project lemma) | Derivative order, function, ray base/direction, and parameter |
| `(hu : ContDiffAt ℝ j u (x₀ + t • e))` (Part 1) | ruled (plan.md section 7, project lemma) | `C^j` on a neighbourhood of `x₀ + t • e`, matching Mathlib's `ContDiffAt` |
| `{U : Set E}`, `(hU : IsOpen U)`, `(hu : ContDiffOn ℝ j u U)`, `(hx : x₀ + t • e ∈ U)` (Part 2) | ruled (plan.md section 7, project lemma) | Open-set specialization yielding `ContDiffAt` at `x₀ + t • e` |

## Constants, witnesses, and checks

- **Constants and witnesses:** Pure equalities with no existential witnesses or constants.
- **Vacuity and junk values:** Non-vacuous (satisfied by every smooth `u`, e.g. `u(x) = x` or constant `u`). `ContDiffAt ℝ j` ensures `u` is `C^j` on a genuine neighbourhood of `x₀ + t • e`, so both `iteratedFDeriv ℝ j u (x₀ + t • e)` and `iteratedDeriv j γ t` are true derivatives, not junk `0` fallbacks.
- **Note vs Lean:** Exact match; `## Fidelity` accurately notes that `ContDiffAt ℝ j γ t` follows from composition with the affine ray map and isn't stated separately.
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1865 notes, 0 problems` with no warnings for `Iterated-Deriv-Comp-Add-Smul`.
