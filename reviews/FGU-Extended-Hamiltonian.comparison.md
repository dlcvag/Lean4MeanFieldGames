# Fidelity Comparison: `FGU-Extended-Hamiltonian`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption (H2) (`a:Hat0`), lines 383–396, and Remark 2.2 (`rmk:cxty`), lines 436–438):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$.
  - Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$, spatial point $x \in \mathbb{T}^d$, momentum $p \in \mathbb{R}^d$, and density $m \in \mathbb{R}^+_0$.
- **Definition:**
  The $(\mathbb{R} \cup \{\infty\})$-valued extension $\widetilde{H} : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R} \cup \{\infty\}$ is defined by
  $$\widetilde{H}(x, p, m) = \begin{cases} H(x, p, m) & \text{if } m > 0, \\ \lim_{m' \to 0^+} H(x, p, m') & \text{if } m = 0, \end{cases}$$
  where under Assumption `onH.monotone` (`rmk:cxty`, line 437), $m' \mapsto H(x, p, m')$ is nonincreasing on $(0, \infty)$ for a.e. $x \in \mathbb{T}^d$, so the limit $\lim_{m' \to 0^+} H(x, p, m') = \sup_{m' > 0} H(x, p, m') \in \mathbb{R} \cup \{\infty\}$ exists for a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$ on the coordinate model of $\mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}$. |
| `(x : Fin d → ℝ)` | `source` | Spatial point $x$. |
| `(p : Fin d → ℝ)` | `source` | Momentum vector $p \in \mathbb{R}^d$. |
| `(m : ℝ)` | `source` | Density value $m \in \mathbb{R}$. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `Hext H x p m` returns `((H x p m : ℝ) : WithTop ℝ)` when `0 < m` and `limUnder (𝓝[>] (0 : ℝ)) fun m' : ℝ => ((H x p m' : ℝ) : WithTop ℝ)` when `m ≤ 0`, matching the formula in (H2) (`a:Hat0`, lines 389–394) on $m \ge 0$.
2. **Verdict on Carrier/Type (`PASS`):** The return type `WithTop ℝ` ($\mathbb{R} \cup \{+\infty\}$) equipped with the order topology matches the source's codomain $\mathbb{R} \cup \{\infty\}$ (line 386), allowing congested Hamiltonians to blow up to $+\infty$ at $m = 0$ while still giving meaning to the HJB inequality $\widetilde{H}(x, Du, m) \le V(x) - u(x)$ in `WithTop ℝ`.
3. **Verdict on Representative Independence (`PASS`):** `Hext` is a pointwise operation at $(x, p, m)$ depending only on the values of $H(x, p, m')$ for $m' > 0$, so modifying $H$ on $m' \le 0$ has no effect on `Hext H x p m`.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Whenever the right limit $\lim_{m' \to 0^+} H(x, p, m')$ exists in `WithTop ℝ`—which holds for a.e. $x$ and all $p$ under `HypothesisMonotone` by Remark 2.2 (`rmk:cxty`, line 437)—`Hext H x p 0` equals that exact limit because `WithTop ℝ` is Hausdorff (`T2Space`) and `𝓝[>] (0 : ℝ)` is `NeBot`.
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Although `limUnder` uses `Classical.epsilon` and would return an arbitrary element of `WithTop ℝ` if the limit failed to exist, `Hext` is only used inside `IsStrongSolutionHJB` / `IsStrongSolution`, which is only invoked in `exists_strongSolution_simplePowerGrowth` and `exists_strongSolution_congestionGrowth` where `hmon : HypothesisMonotone H DpH` is assumed. Under `HypothesisMonotone`, $m' \mapsto H(x, p, m')$ is antitone on $(0, \infty)$ for a.e. $x$, so its right limit at $0$ always exists in `WithTop ℝ` (as $\sup_{m' > 0} H(x, p, m') \ge H(x, p, 1) > -\infty$) and no junk value is ever reached on a set of positive measure. This is also explicitly tracked in `paper_registry/FerreiraGomesUcer2025.toml` (`FGU-EXTENSION-AT-ZERO`).

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
