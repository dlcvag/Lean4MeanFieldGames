Verdict: PASS

# Fidelity audit: `First-Exit-Time`

**Note:** `vault/AnalysisBase/Stochastic/First-Exit-Time.md`
**Definition file:** `lean/AnalysisBase/Spec/Stochastic/FirstExitTime.lean`
**Declarations:** `AnalysisBase.Stochastic.firstExitTime`
**Source:** Øksendal (6th edition, `MR2001996`), Example 7.2.2 (printed p. 119) and Section 7.2 (printed p. 122).
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Example 7.2.2 (printed p. 119):

- For any set `H ⊂ ℝ^n` and stochastic process `X`, the first exit time from `H` is `τ_H = inf {t > 0 ; X_t ∉ H}` (with values in `[0, ∞]`, `inf ∅ = ∞`).
- On printed p. 122, for another stopping time `α`, the first exit time from `H` after `α` is `τ_H^α = inf {t > α ; X_t ∉ H}`.
- Note that the inequality `t > 0` (respectively `t > α`) is strict.

## Lean definition reviewed

```lean
noncomputable def firstExitTime {E : Type*} (H : Set E) (a : ℝ≥0) (w : ℝ≥0 → E) : WithTop ℝ≥0 :=
  sInf ((↑) '' {t : ℝ≥0 | a < t ∧ w t ∉ H})
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | ruled (plan.md section 14) | Generalizes `ℝ^n` to any ambient type `E`. Proof sketch: the set `{t > a ; w_t ∉ H}` and its infimum in `WithTop ℝ≥0` use only set membership and the order on `ℝ≥0`, with no vector-space or topological structure. |
| `(H : Set E)` | source | Any subset `H` of the state space (Example 7.2.2 explicitly states "any set"). |
| `(a : ℝ≥0)` | source | Finite starting time `a ≥ 0` (`a = 0` gives `τ_H`, and `a = α(ω)` gives `τ_H^α(ω)` where `α(ω) < ∞`). |
| `(w : ℝ≥0 → E)` | source | Sample path `t ↦ X_t(ω)` on `[0, ∞)`. |

## Definition audit (five separate verdicts)

1. **Body:** `sInf ((↑) '' {t : ℝ≥0 | a < t ∧ w t ∉ H})` in `WithTop ℝ≥0` is the exact infimum of `{t > a ; w(t) ∉ H}` with `sInf ∅ = ⊤`, matching `inf {t > a ; w_t ∉ H}` and `inf ∅ = ∞`. **PASS.**
2. **Carrier and type:** `WithTop ℝ≥0` is the standard Mathlib codomain for stopping times in `[0, ∞]`. Generalizing `ℝ^n` to any type `E` preserves exact meaning. Taking `a : ℝ≥0` restricts `τ_H^α` to the region `α(ω) < ∞`; where `α(ω) = ∞`, the source gives `τ_H^α(ω) = ∞` by convention (disclosed in the note's Fidelity section). **PASS.**
3. **Representative independence:** `firstExitTime H a w` is a direct function of `(H, a, w)` with no quotient, equivalence class, or representative choice. **PASS.**
4. **Characterization:** It is the exact definitional transcription of Øksendal's strict-inequality first exit time, properly distinct from Mathlib's `MeasureTheory.hittingAfter` (which uses `t ≥ a` and disagrees when `w_a ∉ H` while `w_t ∈ H` for `t > a` near `a`). **PASS.**
5. **Arbitrary choice and junk values:** No `Classical.choose` or arbitrary fallback is used. When `{t : ℝ≥0 | a < t ∧ w t ∉ H}` is empty, `sInf ∅ = ⊤` in `WithTop ℝ≥0`, which is the exact mathematical value `∞`. No out-of-domain inputs exist. **PASS.**

## Fidelity section check

The note's Behaviour and Fidelity sections accurately explain the pathwise formulation, the strict inequality `t > a` vs `hittingAfter`, the restriction to finite `a : ℝ≥0`, and the generalization from `ℝ^n` to any type `E`.

## Verdict

PASS. `firstExitTime` faithfully formalizes Øksendal's first exit time definition.
