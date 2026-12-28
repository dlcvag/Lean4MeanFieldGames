# Fidelity Audit: `Power-Growth-Coercivity-Bounds`

Rechecked and revised on 15 December 2026 against fingerprint `83355bc6c9f411ef90abe596512cdad31d9dee2f57f6ec80f81087d9131a0772`: branch `fix/coercivity-bounds-positivity` (logged in `docs/SPEC_CHANGES.md`, 15 December 2026) added the three missing fields `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β` to `MFG.Weak.PowerGrowth.CoercivityBounds` and updated `vault/MFG/Weak/Power-Growth-Coercivity-Bounds.md`. All three defects from the 11–13 December FAIL audits are resolved, so the verdict is now PASS.

## Source compared

- Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`ferreiraSolvingMeanFieldGames2025`), `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`: Assumption `onH.powergrowth` (lines 457–466, equations `eq:assH.upper.simple` and `eq:assH.lower.simple`), Assumption `onH.weakgrowth` (lines 477–486, `eq:assH.upper.weak` and `eq:assH.lower.weak`), Proposition `prop:boundsHepsilon` (lines 1781–1789), and Theorem `thm:apriori-weak.power.growth` (lines 1881–1899).
- Misprints file checked: `paper_registry/misprints/FerreiraGomesUcer2025.md` (no entry alters these inequalities).

## Formal declarations inspected

- Lean declarations: `MFG.Weak.PowerGrowth.CoercivityBounds`, `MFG.Weak.PowerGrowth.CoercivityBounds.mk` in `lean/MFG/Spec/Weak/PowerGrowthOperator.lean` (lines 72–82).
- Challenge: none (`Spec/` definition).
- Fingerprint: `83355bc6c9f411ef90abe596512cdad31d9dee2f57f6ec80f81087d9131a0772`.
- Vault note: `vault/MFG/Weak/Power-Growth-Coercivity-Bounds.md`.
- Auditor: `antigravity` (`antigravity-audit-1`), 2026-12-15.

## Premises reconstructed from the source

In `FGU-monotone_revised.tex` Assumption `onH.powergrowth` (lines 457–466) and Assumption `onH.weakgrowth` (lines 477–486), there exist $C > 0$, $\alpha > 1$, and $\beta > 0$ such that for a.e. $x \in \mathbb{T}^d$ and all $(p, m) \in \mathbb{R}^d \times \mathbb{R}^+$:
1. $H(x, 0, m) \le -\frac{1}{C} m^\beta + C$ (`eq:assH.upper.simple` / `eq:assH.upper.weak`),
2. $H(x, p, m) \ge \frac{1}{C} \lvert p \rvert^\alpha - C (m^\beta + 1)$ (`eq:assH.lower.simple` / `eq:assH.lower.weak`).
In Section 6 (`prop:boundsHepsilon` lines 1781–1789 and `thm:apriori-weak.power.growth` lines 1881–1899), the uniform a priori estimate depends quantitatively only on the constant $C > 0$ appearing in these two bounds (and on $\alpha > 1$, $\beta > 0$), while the upper bound on $\lvert D_p H \rvert$ is used only qualitatively.

## Binder and hypothesis audit

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | source | Spatial dimension $d$ of $\mathbb{T}^d$ (line 459; includes $d = 0$, where `cubeMeasure 0` has mass $1$ and `‖p‖ = 0`). |
| `(H : Point d → Point d → ℝ → ℝ)` | source | Hamiltonian $H(x, p, m)$ on coordinate space `Point d = Fin d → ℝ` (with sup norm, matching `HypothesisPowerGrowth`; periodicity is imposed separately in `RegularityH`). |
| `(c : ℝ)` | source | Coercivity constant $c$ corresponding to $C$ in `onH.powergrowth` (line 459), guarded by `hc : 0 < c`. |
| `(α : ℝ)` | source | Momentum growth exponent $\alpha$ (line 459), guarded by `hα : 1 < α`. |
| `(β : ℝ)` | source | Density growth exponent $\beta$ (line 459), guarded by `hβ : 0 < β`. |
| `H_zero_momentum_upper : ∀ᵐ x ∂cubeMeasure d, ∀ m, 0 < m → H x 0 m ≤ -(m ^ β) / c + c` | source | Field of `CoercivityBounds` / argument of `CoercivityBounds.mk` encoding `eq:assH.upper.simple` (line 461). |
| `H_lower : ∀ᵐ x ∂cubeMeasure d, ∀ p m, 0 < m → H x p m ≥ (‖p‖ ^ α) / c - c * (m ^ β + 1)` | source | Field of `CoercivityBounds` / argument of `CoercivityBounds.mk` encoding `eq:assH.lower.simple` (line 464) in the library's sup norm on `Point d`. |
| `hc : 0 < c` | source | Positivity $C > 0$ from `onH.powergrowth` (line 459), preventing division by zero at `c = 0` and sign reversal for `c < 0`. |
| `hα : 1 < α` | source | Exponent condition $\alpha > 1$ from `onH.powergrowth` (line 459), ensuring `‖0‖ ^ α = 0` is genuine with no `Real.zero_rpow` junk value. |
| `hβ : 0 < β` | source | Exponent condition $\beta > 0$ from `onH.powergrowth` (line 459). |

## Definition verdicts

1. **Body — PASS:** The structure bundles the exact two quantitative bounds (`H_zero_momentum_upper` and `H_lower`, matching `eq:assH.upper.simple` and `eq:assH.lower.simple` in the library's sup norm) together with `hc : 0 < c`, `hα : 1 < α`, and `hβ : 0 < β`. Every previous degenerate case (`c = 0`, `c < 0`, `α ≤ 0`, `β ≤ 0`) is now excluded.
2. **Carrier or type — PASS:** `{d : ℕ} → (Point d → Point d → ℝ → ℝ) → ℝ → ℝ → ℝ → Prop` matches `MFG.Systems.PowerGrowth.HypothesisPowerGrowth` and the library's cube-representative carrier `Point d = Fin d → ℝ` (`Power-Growth-Coordinate-Setting`). The sup norm vs. Euclidean norm equivalence (up to a $d$-dependent constant absorbed into $c$) is explicitly documented in `## Statement` and `## Fidelity`.
3. **Well-defined independently of representatives — PASS:** Both inequalities quantify `∀ᵐ x ∂cubeMeasure d`, so `CoercivityBounds H c α β` depends on $H$ only up to modification on a `cubeMeasure d`-null set of $x$, and ignores nonpositive densities $m \le 0$.
4. **Characterizes what the source means — PASS:** Faithfully isolates the two coercivity bounds of Assumptions `onH.powergrowth` and `onH.weakgrowth` with all three positivity conditions (`c > 0`, `α > 1`, `β > 0`). Non-vacuous and non-trivial: $H(x, p, m) = \lVert p \rVert^\alpha - m^\beta$ satisfies `CoercivityBounds H 1 α β` for any $\alpha > 1, \beta > 0$, whereas $H \equiv 0$ fails `H_zero_momentum_upper` for large $m$ because $c > 0$ and $\beta > 0$.
5. **Dependence on arbitrary choices / junk values — PASS:** No `Classical.choose` or conditional fallback. With `hc : 0 < c`, `/ c` never divides by zero; with `hα : 1 < α`, `‖p‖ ^ α` is genuine at $p = 0$ (`0 ^ α = 0`); with `0 < m` and `hβ : 0 < β`, `m ^ β` is a genuine positive real power.

## Mechanical warnings from `mfg.py coherence`

`python3 tools/mfg.py coherence` reports `coherence: 1565 notes, 0 problems` (zero mechanical warnings).

## Note and cross-reference fidelity

`vault/MFG/Weak/Power-Growth-Coercivity-Bounds.md` accurately matches `CoercivityBounds` and `CoercivityBounds.mk`, documents all five fields (`H_zero_momentum_upper`, `H_lower`, `hc`, `hα`, `hβ`), references the 15 December 2026 entry in `docs/SPEC_CHANGES.md`, and gives a valid non-vacuity example.

Verdict: PASS
