# Independent comparison for `GU-Solution-Regularity`

Verdict: PASS

## Source reconstruction (before reading the note and Lean)

In Gomes and Üçer (2026), Theorem 1.5 (`main.tex`, lines 356–361), for $\alpha > 1$ and $\beta > 1$ with $\beta' = \beta / (\beta - 1)$, the four core integrability bounds on $(m, u)$ are:
1. $m \in L^\beta(Q; \mathbb{R}_0^+)$ (`integrability.further.m`),
2. $Du \in L^\alpha(Q; \mathbb{R}^d)$ (`integrability.further.du`),
3. $(u_t)^- \in L^{\beta'}(Q)$ (`integrability.further.ut`) — as a measure, its singular negative part vanishes ($u_t^{\text{s}} \ge 0$) and $(u_t^{\text{ac}})^- \in L^{\beta'}(Q)$,
4. $\sup_{(s, y) \in \bar Q} \int_s^T \int_{\mathbb{T}^d} m(t - s, x - y)|Du(t, x)|^\alpha\,dx\,dt < \infty$ (`integrability.further.mdu`).

## Five definition checks

1. **Body:**
   - `def shiftedEnergy α m Du s y := fun z => m (z.1 - s, fun i => Int.fract (z.2 i - y i)) * ‖Du z‖ ^ α` wraps the spatial shift into `[0, 1)^d` via `Int.fract`, so for `z ∈ (s, T) × [0, 1)^d` and `s ∈ [0, T]`, the shifted argument `(z.1 - s, fract (z.2 - y))` always lands inside `cylinder T d`.
   - `structure SolutionRegularity T α β m Du ν : Prop` has five fields: `density_memLp`, `gradient_memLp`, `timeDeriv_singular_nonneg`, `timeDeriv_negPart_memLp`, and `shifted_energy_bounded` (requiring both `Integrable` and a uniform bound `≤ K` for every `s ∈ [0, T]` and `y : Point d`). Matches lines 356–361 faithfully (nonnegativity $m \ge 0$ is carried by `IsMFGSolution`/`IsVISolution`/`IsDensity`).
2. **Carrier and type:** `shiftedEnergy` returns `STField d`; `SolutionRegularity` is a `Prop`-valued structure on `{d : ℕ}`, `(T α β : ℝ)`, `m`, `Du`, `ν`.
3. **Well-definedness independent of representatives:** `MemLp`, `SingularPartNonneg`, `Integrable`, and Bochner integrals all depend only on `cylMeasure T d`-a.e. equivalence classes of `m`, `Du`, and `timeDerivAC ν` (since the shift `(t, x) ↦ (t - s, fract (x - y))` is measure-preserving from `(s, T) × [0, 1)^d` onto `(0, T - s) × [0, 1)^d ⊆ cylinder T d`). Using `‖Du z‖` (sup norm) instead of Euclidean norm changes the constant `K` by a dimensional factor without affecting finiteness.
4. **Characterization vs. mere consistency:** Exact characterization of `integrability.further.m`, `.du`, `.ut`, `.mdu` for $\alpha > 1$, $\beta > 1$ (with `m ≥ 0` a.e. carried separately). Requiring `Integrable (shiftedEnergy ...)` prevents vacuous satisfaction via Lean's `∫ = 0` convention.
5. **Arbitrary choice and junk values:** No `Classical.choose` is used. Outside $\alpha > 1, \beta > 1$, `ENNReal.ofReal` and `betaConj` totalize to `0` (or $< 1$); Statement explicitly documents this and notes that every theorem supplies $\alpha, \beta > 1$ via `HypothesisPowerGrowth`.

## Binder and field table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` in `shiftedEnergy` and `SolutionRegularity` | source | Spatial dimension $d$ of $\mathbb{T}^d$. |
| `(T : ℝ)` in `SolutionRegularity` | source | Terminal time $T$ of $Q = (0, T) \times \mathbb{T}^d$. |
| `(α : ℝ)` in `shiftedEnergy` and `SolutionRegularity` | source | Momentum growth exponent $\alpha$ ($\alpha > 1$ in the theorems). |
| `(β : ℝ)` in `SolutionRegularity` | source | Density growth exponent $\beta$ ($\beta > 1$ in the theorems). |
| `(m : STField d)` in `shiftedEnergy` and `SolutionRegularity` | source | Candidate density $m$ on $Q$. |
| `(Du : STGradient d)` in `shiftedEnergy` and `SolutionRegularity` | source | Weak spatial gradient $Du$ of $u$. |
| `(s : ℝ)` in `shiftedEnergy` | source | Time shift $s \in [0, T]$ in `integrability.further.mdu`. |
| `(y : Point d)` in `shiftedEnergy` | source | Space shift $y \in \mathbb{T}^d$ in `integrability.further.mdu`. |
| `(ν : SignedMeasure (SpaceTime d))` in `SolutionRegularity` | source | Distributional time-derivative measure $du_t$. |
| `density_memLp : MemLp m (ENNReal.ofReal β) (cylMeasure T d)` | source | $m \in L^\beta(Q)$ (line 357). |
| `gradient_memLp : ∀ i, MemLp (fun z => Du z i) (ENNReal.ofReal α) (cylMeasure T d)` | source | $Du \in L^\alpha(Q; \mathbb{R}^d)$ (line 358). |
| `timeDeriv_singular_nonneg : SingularPartNonneg ν` | source | Vanishing of singular negative part of $du_t$ in $(u_t)^- \in L^{\beta'}(Q)$ (line 359). |
| `timeDeriv_negPart_memLp : MemLp (fun z => max (-(timeDerivAC ν z)) 0) (ENNReal.ofReal (betaConj β)) (cylMeasure T d)` | source | $(u_t^{\text{ac}})^- \in L^{\beta'}(Q)$ (line 359). |
| `shifted_energy_bounded : ∃ K, ∀ s ∈ Set.Icc 0 T, ∀ y, Integrable (shiftedEnergy α m Du s y) ... ∧ (∫ z, shiftedEnergy α m Du s y z ...) ≤ K` | source | Uniform shifted energy bound `integrability.further.mdu` (line 360), with explicit integrability guarding against Lean's zero-integral convention. |

## Note vs. Lean check

The note accurately describes `shiftedEnergy`, `SolutionRegularity`, and `SolutionRegularity.mk`, all five fields, the fractional-part spatial shift, the sup norm, and the behavior outside $\alpha, \beta > 1$. No discrepancies found.
