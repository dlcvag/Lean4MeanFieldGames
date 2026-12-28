# Fidelity comparison: MemLp-Smul-Of-Mfg-Drift-Growth

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states that `m D ∈ L^{γ'}` under the source's drift growth bound (`main.tex` line 615) and the integrability of `Dυ`, `μ`, `V` used at lines 1477–1479. This is the dual form of the source's claim that `μ D_pH · Dν ∈ L^1` for every `Dν ∈ L^γ`, and the exponent bookkeeping below confirms it on an arbitrary measure space. No `excess` hypothesis.

## Source premises (read before the Lean)

`literature/papers/GomesUcer2026/main.tex`.

- `α, β > 1` (line 605), `β' = β/(β−1)` (line 618), `γ = αβ'` (line 1472).
- Assumption 2, line 615: `|D_pH(t,x,p,m)| ≤ C(|p|^{α−1} + m^{(α−1)(β−1)/α} + V^{(α−1)/α})` for a.e. `(t,x)` and all `p`, `m ≥ 0`, with `C > 0`, `V ∈ L^{β'}(Q; ℝ_0^+)`.
- Lines 1477–1479: with `μ ∈ L^β`, `μ ≥ 0`, `Dυ, Dν ∈ L^γ`: `|μ D_pH(·,Dυ,μ)·Dν| ≤ Cμ(|Dυ|^{α−1} + μ^{(α−1)(β−1)/α} + V^{(α−1)/α})|Dν|`, each term integrable by Hölder. Measurability of `D_pH(t,x,Dυ,μ)` is from the standing regularity of `H`.
- Finite measure of `Q` is not used at this step.

## Note against source

The note's statement replaces the pairing with `Dν` by the membership `m D ∈ L^{γ'}`, the natural (and stronger, as it yields a bounded functional) formulation. Generalizations: arbitrary measure space, `E` normed group for `p`, `F` real normed space for `D`, signed `m` via `|m|`, `C ≥ 0`. Nothing restricted.

## Lean against note

Identical to the challenge `Challenges.AnalysisBase.Lp.GrowthExponents` (checked verbatim). Exponent of the conclusion: `a(b/(b−1)) / (a(b/(b−1)) − 1)` = `γ/(γ−1)` = `γ'`, finite since `γ > 1`. Growth bound: `‖D z‖ ≤ C(‖p z‖^(a−1) + |m z|^((a−1)/a·(b−1)) + |V z|^((a−1)/a))` a.e., the source's with `|m|`, `|V|`; all bases nonnegative.

## Proof sketch (section 14 generalization)

On any measure space, Hölder's inequality `‖fg‖_r ≤ ‖f‖_s ‖g‖_t` for `1/r = 1/s + 1/t` holds.
1. `|m| ‖p‖^{α−1}`: `|m| ∈ L^β`, `‖p‖^{α−1} ∈ L^{γ/(α−1)}`; `1/β + (α−1)/(αβ') = 1/β + 1/β' − 1/(αβ') = 1 − 1/γ = 1/γ'`.
2. `|m|^{1+(α−1)(β−1)/α}`: `1 + (α−1)(β−1)/α = (αβ−β+1)/α`, and `γ' = αβ/(αβ−β+1)`, so `(1 + (α−1)(β−1)/α) γ' = β`; it lies in `L^{γ'}`.
3. `|m| |V|^{(α−1)/α}`: `|V|^{(α−1)/α} ∈ L^{αβ'/(α−1)}`, same exponent sum as in 1.
Hence `|m| · C(...) ∈ L^{γ'}`, and `m • D` (a.e. strongly measurable) is dominated by it. True for every measure.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `Ω`, `[MeasurableSpace Ω]`, `μ` | ruled | plan.md section 14, general measures for `L^p` estimates; sketch above |
| `E`, `[NormedAddCommGroup E]` | ruled | plan.md section 14, target spaces; source `ℝ^d` |
| `F`, `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | ruled | plan.md section 14; source `ℝ^d`; `NormedSpace ℝ F` is also needed for `m z • D z` |
| `a b C : ℝ` | source | `α, β, C` |
| `ha : 1 < a`, `hb : 1 < b` | source | line 605 |
| `hC : 0 ≤ C` | source | source `C > 0`, weaker here |
| `p : Ω → E` | source | `Dυ` |
| `m V : Ω → ℝ` | source | `μ`, `V` |
| `D : Ω → F` | source | `D_pH(t,x,Dυ,μ)` |
| `hp : MemLp p γ μ` | source | `Dυ ∈ L^γ` |
| `hm : MemLp m β μ` | source | `μ ∈ L^β` |
| `hV : MemLp V β' μ` | source | Assumption 2 |
| `hD : AEStronglyMeasurable D μ` | standing | measurability of the composed `D_pH` from the standing regularity of `H` |
| `hgrowth` | source | line 615 |

## Vacuity and junk values

No totalized integral, derivative or division by zero: `b − 1 > 0`, `γ − 1 > 0`. Satisfiable with all functions zero.

## Constants and witnesses

None; membership statement.
