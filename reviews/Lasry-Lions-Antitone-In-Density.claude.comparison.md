# Lasry-Lions-Antitone-In-Density: Claude's comparison

Verdict: PASS

The first half of Remark 2.2 of Ferreira–Gomes–Üçer (and Remark 2.1 of Gomes–Üçer), in a pointwise form: the hypothesis is the Lasry–Lions condition at every `x` rather than for almost every `x`. The Fidelity section says so in a dedicated "Scope" paragraph, with an example, and calls it a restricted case under section 7 of plan.md. The statement is true by the one-line argument the sources give.

## Premises from the sources, written before reading the Lean

**Ferreira–Gomes–Üçer** (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`).
- `H : T^d × R^d × R^+ → R`, where `R^+ = (0, ∞)` (the paper writes `R^+_0` for `[0, ∞)`).
- Assumption `onH.monotone` (hmon): for a.e. `x ∈ T^d` and all `(p₁,m₁), (p₂,m₂) ∈ R^d × R^+`, `(−H(x,p₁,m₁) + H(x,p₂,m₂))(m₁ − m₂) + (m₁D_pH(x,p₁,m₁) − m₂D_pH(x,p₂,m₂))·(p₁ − p₂) ≥ 0`.
- Remark `rmk:cxty`: taking `p₁ = p₂` gives that for a.e. `x` and all `p`, `H(x,p,·)` is nonincreasing on `R^+`.

**Gomes–Üçer (2026)** (`literature/papers/GomesUcer2026/main.tex`).
- Assumption `onH.monotone`: the same inequality for a.e. `(t,x) ∈ Q` and all `(p_k, m_k) ∈ R^d × R^+_0`.
- Remark `rmk:cxty`: `H(t,x,p,·)` is non-increasing on `R^+_0` for a.e. `(t,x)`.

## Comparison

**Source against note.** The note's conclusion is FGU's remark at every `x` and for positive densities, with `D_pH` an arbitrary field (the argument uses no relation to `H`, and `p₁ = p₂` kills the `D_pH` term). The hypothesis is the pointwise version of (hmon). The Fidelity section's Scope paragraph says the sources assume (hmon) only almost everywhere, gives an example (a Hamiltonian bad at the single point `x = 0`) where the sources' hypothesis holds but this note's does not, and calls the note a restricted case that does not count as the sources' remark. Relative to Gomes–Üçer it also omits `t` and `m = 0`; it matches FGU's setting, which the note cites first.

**Note against Lean.** `IsLasryLionsMonotone H DpH` is (hmon) for all `x, p₁, p₂ ∈ R^d` and `m₁, m₂ > 0`, with `·` written as a coordinate sum, exactly as in the linked definition note. The theorem's binders `x, p`, `0 < m₁`, `0 < m₂`, `m₁ ≤ m₂` and conclusion `H x p m₂ ≤ H x p m₁` are the note's Statement verbatim. There is no challenge.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | The sources' dimension. |
| `H : R^d → R^d → ℝ → ℝ` | source | FGU's `H(x,p,m)`; `x ∈ R^d` rather than `T^d` is harmless (a periodic `H` is a special case and the argument is pointwise in `x`). |
| `DpH : R^d → R^d → ℝ → R^d` | ruled (plan.md section 14) | The sources' `D_pH`, here an arbitrary field; the conclusion does not involve it, and the argument with `p₁ = p₂` uses no relation to `H`. |
| `hLL : IsLasryLionsMonotone H DpH` | ruled (plan.md section 7, restricted statements, 22 November 2026) | (hmon) at every `x` in place of almost every `x`; disclosed in the Fidelity section's Scope paragraph with an example. |
| `x p : R^d` | source | The point and momentum of the remark. |
| `m₁ m₂ : ℝ`, `hm₁ : 0 < m₁`, `hm₂ : 0 < m₂` | source | FGU's `m ∈ R^+ = (0, ∞)`. |
| `hle : m₁ ≤ m₂` | source | "nonincreasing" unfolded. |

**Proof sketch, which I checked.** Apply `hLL` with `p₁ = p₂ = p`: the `D_pH` sum is `0`, leaving `(H(x,p,m₂) − H(x,p,m₁))(m₁ − m₂) ≥ 0`. If `m₁ < m₂`, divide by `m₁ − m₂ < 0` to get `H(x,p,m₂) ≤ H(x,p,m₁)`; if `m₁ = m₂`, equality.

**Vacuity and junk values.** No `fderiv`, integral or division in the statement. `hLL` is satisfiable (`H = 0`, `DpH = 0`; or `H(x,p,m) = −m`, `DpH = 0`, where the inequality reads `(m₁ − m₂)² ≥ 0`), so not vacuous.

**Definitions.** `IsLasryLionsMonotone`: concrete, no choice or junk values.

**Constants and witnesses.** None.

**Coherence warnings.** `mfg.py coherence` prints none for this note.

**Remark (not a failure).** The title and Statement do not themselves say "at every point"; the restriction is carried by the linked definition and spelled out in Fidelity. Since the conclusion is exactly the sources' remark at each point where (hmon) holds, nothing is overstated, but adding "pointwise" to the title would make the restriction visible at a glance.
