# Fidelity audit: `Power-Growth-Hypothesis`

- **Note:** `vault/MFG/Systems/Power-Growth-Hypothesis.md`
- **Lean declarations (5):** `MFG.Systems.PowerGrowth.HypothesisPowerGrowth`, `HypothesisPowerGrowth.mk`, `HypothesisPowerGrowth.C`, `HypothesisPowerGrowth.α`, `HypothesisPowerGrowth.β` (`lean/MFG/Spec/Systems/PowerGrowth.lean:107–121`)
- **Challenge:** none (library specification structure in `Spec/`)
- **Fingerprint:** `c08b54c49e7129260aab8b637bbe3755781bbe209b741060d33185d48e8c0807`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Assumption `onH.powergrowth`, lines 457–466, inequalities `eq:assH.upper.simple`, `eq:assH.DpH.upper.simple`, `eq:assH.lower.simple`), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (Assumption `onH.powergrowth`, lines 457–466):
- $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ satisfies `(H1)` (`a:regularityH`), and there exist constants $C > 0$, $\alpha > 1$, $\beta > 0$ such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
  1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$ (`eq:assH.upper.simple`),
  2. $\lvert D_p H(x, p, m) \rvert \le C(\lvert p \rvert^{\alpha - 1} + m^{\beta - \beta / \alpha} + 1)$ (`eq:assH.DpH.upper.simple`),
  3. $H(x, p, m) \ge \frac{1}{C} \lvert p \rvert^\alpha - C(m^\beta + 1)$ (`eq:assH.lower.simple`).

## Binder and hypothesis audit

Every parameter of `HypothesisPowerGrowth`, every field of its constructor `HypothesisPowerGrowth.mk`, and the projections `C`, `α`, `β` (`lean/MFG/Spec/Systems/PowerGrowth.lean:107–121`) are listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$, lifted via `Point d = Fin d → ℝ`. |
| `H` | `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ lifted to $\mathbb{R}^d \times \mathbb{R}^d \times \mathbb{R}$. |
| `DpH` | `(DpH : Point d → Point d → ℝ → Point d)` | source | Momentum gradient $D_p H(x, p, m)$ (linked to `H` via `RegularityH`). |
| `C` | `C : ℝ` (field & projection) | source | Constant $C$ in Assumption `onH.powergrowth`. |
| `α` | `α : ℝ` (field & projection) | source | Momentum growth exponent $\alpha$ in Assumption `onH.powergrowth`. |
| `β` | `β : ℝ` (field & projection) | source | Density growth exponent $\beta$ in Assumption `onH.powergrowth`. |
| `hC` | `0 < C` | source | Positivity $C > 0$. |
| `hα` | `1 < α` | source | Exponent condition $\alpha > 1$. |
| `hβ` | `0 < β` | source | Exponent condition $\beta > 0$. |
| `H_zero_momentum_upper` | `∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / C + C` | source | Inequality `eq:assH.upper.simple` on $[0, 1)^d$. |
| `DpH_upper` | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → ‖DpH x p m‖ ≤ C * (‖p‖ ^ (α - 1) + m ^ (β - β / α) + 1)` | source | Inequality `eq:assH.DpH.upper.simple` on $[0, 1)^d$ (with sup norm on `Point d`, equivalent to Euclidean up to a $d$-dependent change of $C$). |
| `H_lower` | `∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H x p m ≥ (‖p‖ ^ α) / C - C * (m ^ β + 1)` | source | Inequality `eq:assH.lower.simple` on $[0, 1)^d$ (with sup norm on `Point d`). |
| `self` (in `.C`, `.α`, `.β`) | `(self : HypothesisPowerGrowth H DpH)` | typing | Structure instance argument for the projections extracting `C`, `α`, `β`. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - Packs `(C, α, β)` with `0 < C`, `1 < α`, `0 < β` and the three a.e. growth/coercivity inequalities `H_zero_momentum_upper`, `DpH_upper`, `H_lower` for all `p : Point d` and `0 < m`. Having three separate `∀ᵐ x ∂cubeMeasure d` fields is mathematically equivalent to a single `∀ᵐ x` quantifier (finite intersection of full-measure sets).
2. **Carrier / type — PASS:**
   - `HypothesisPowerGrowth H DpH : Type` stores `(C, α, β)` as data rather than existential `Prop`, allowing downstream definitions (`X`, `K`, `A`, `valueRegularizer`) to refer directly to `hpow.C`, `hpow.α`, `hpow.β` without `Classical.choose`. This choice is transparently documented in `## Statement` (line 25) and `## Fidelity` (line 42).
3. **Well-defined independently of representatives — PASS:**
   - Each bound is quantified `∀ᵐ x ∂cubeMeasure d` on `[0, 1)^d` and depends only on the values of `H` and `DpH` for `0 < m` and a.e. `x ∈ [0, 1)^d`.
4. **Characterizes what the source means — PASS (with disclosed structural conventions):**
   - Exact counterpart of Assumption `onH.powergrowth` (`FGU-monotone_revised.tex:457–466`) up to three explicitly disclosed conventions in `## Fidelity` (lines 40–42): (i) `(H1)` regularity is separated into `RegularityH` / `HypothesisMonotone` rather than duplicated here; (ii) `Point d` uses the sup norm rather than Euclidean norm (equivalent on $\mathbb{R}^d$ with constants depending only on $d$, leaving the class of Hamiltonians identical up to adjusting $C$); and (iii) `(C, α, β)` are data fields rather than existentially hidden in `Prop`.
   - Satisfiable and non-trivial: $H(x, p, m) = \lvert p \rvert_2^\alpha - m^\beta$ with $D_p H = \alpha \lvert p \rvert_2^{\alpha - 2} p$ satisfies all three bounds with $C = \max(1, \alpha d^{(\alpha - 1)/2})$.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, derivative, or integral appears. Every division is by `C > 0` or `α > 1`, and every real power has a strictly positive exponent (`β > 0`, `α > 1`, `α - 1 > 0`, `β - β / α = β (α - 1) / α > 0`) on a nonnegative base (`‖p‖ ≥ 0`, `m > 0`), so no junk value can arise.

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Systems/Power-Growth-Hypothesis.md` matches all fields and projections, discloses all three conventions accurately, and cites existing theorems (`hamiltonian_upper`, `flux_growth`, `momentum_coercivity`) in `lean/MFG/Systems/PowerGrowthEstimates.lean`.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-Hypothesis`.
