# Fidelity Audit Comparison: Radial-Well-Profile

Rechecked on 13 December 2026; the statement is unchanged. (Only Why it matters and Behaviour were improved: the (|p|^2 - 1)^2 remark and the non-linear branch-tail construction.)

- **Note:** `Radial-Well-Profile` (`vault/PDEBase/HamiltonJacobi/Radial-Well-Profile.md`)
- **Lean declarations:** `PDEBase.HamiltonJacobi.IsRadialWellProfile`, `PDEBase.HamiltonJacobi.IsRadialWellProfile.mk`, `PDEBase.HamiltonJacobi.IsRadialWellBranches`, `PDEBase.HamiltonJacobi.IsRadialWellBranches.mk`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/RadialWells.lean` (lines 37–66)
- **Fingerprint:** `1d322fc65e691740fab180458ba5e428bf5c1bec1df14e147ea2c9833cdb4213`
- **Source:** `literature/books/Tran2021/chapter-periodic.tex`, Section 4.6.3, display `eq: H bar nonconvex general radial 1` (lines 2045–2054) and monotone branch construction (lines 2056–2066); `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

## Premises from source

In `literature/books/Tran2021/chapter-periodic.tex` (Section 4.6.3, lines 2045–2066):
- For the first general radial case (`eq: H bar nonconvex general radial 1`), there exist `m ∈ ℕ` (`m ≥ 1` for the induction) and `0 = s₀ < s₁ < ... < s_{2m} < ∞ = s_{2m+1}` such that `φ ∈ C([0, ∞), ℝ)` is strictly increasing on `(s_{2i}, s_{2i+1})` (for `0 ≤ i ≤ m`, where `(s_{2m}, s_{2m+1}) = (s_{2m}, ∞)`), strictly decreasing on `(s_{2i+1}, s_{2i+2})` (for `0 ≤ i < m`), with strictly decreasing local minima `φ(s₀) > φ(s₂) > ... > φ(s_{2m})`, strictly increasing local maxima `φ(s₁) < φ(s₃) < ... < φ(s_{2m-1})`, and `φ(s_{2m+1}) = ∞` (coercivity `lim_{r → ∞} φ(r) = +∞`).
- Monotone branches `φ₀, ..., φ_{2m}` on `[0, ∞)`:
  - For `0 ≤ i ≤ m`, `φ_{2i} : [0, ∞) → ℝ` is continuous and strictly increasing, equals `φ` on `[s_{2i}, s_{2i+1}]` (or `[s_{2m}, ∞)` when `i = m`), satisfies `lim_{r → ∞} φ_{2i}(r) = +∞`, and `φ_{2i} ≥ φ_{2i+2}` for `0 ≤ i ≤ m - 1`.
  - For `0 ≤ i ≤ m - 1`, `φ_{2i+1} : [0, ∞) → ℝ` is continuous and strictly decreasing, equals `φ` on `[s_{2i+1}, s_{2i+2}]`, satisfies `lim_{r → ∞} φ_{2i+1}(r) = -∞`, and `φ_{2i+1} ≤ φ_{2i+3}` for `0 ≤ i ≤ m - 2`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(m : ℕ)` | source | Well count `m` (`1 ≤ m` enforced by `one_le`). |
| `(s : ℕ → ℝ)` | source | Partition sequence `s₀, s₁, ..., s₂ₘ` (`s 0 = 0 < s 1 < ... < s (2*m)`). |
| `(φ : ℝ → ℝ)` | source | Radial profile `φ` on `[0, ∞)` (totalized to `ℝ → ℝ`, evaluated only on `Ici 0`). |
| `(φs : ℕ → ℝ → ℝ)` | source | Family of monotone branches `φs j` for `0 ≤ j ≤ 2 * m` (`IsRadialWellBranches`). |
| `IsRadialWellProfile.one_le : 1 ≤ m` | source | Book's `m ∈ ℕ` starts at `1` (`chapter-periodic.tex:2091, 2113`). |
| `IsRadialWellProfile.s_zero : s 0 = 0` | source | Left endpoint `s₀ = 0` (`eq: H bar nonconvex general radial 1`). |
| `IsRadialWellProfile.s_lt : ∀ i < 2 * m, s i < s (i + 1)` | source | Strict ordering `0 = s₀ < s₁ < ... < s₂ₘ`. |
| `IsRadialWellProfile.continuousOn : ContinuousOn φ (Ici 0)` | source | `φ ∈ C([0, ∞), ℝ)`. |
| `IsRadialWellProfile.strictMonoOn : ∀ i < m, StrictMonoOn φ (Icc (s (2 * i)) (s (2 * i + 1)))` | source | Strictly increasing on `(s_{2i}, s_{2i+1})` for `i < m` (closed `[s_{2i}, s_{2i+1}]` equivalent by continuity of `φ`). |
| `IsRadialWellProfile.strictMonoOn_last : StrictMonoOn φ (Ici (s (2 * m)))` | source | Strictly increasing on `(s_{2m}, ∞)` (closed `[s_{2m}, ∞)` equivalent by continuity). |
| `IsRadialWellProfile.strictAntiOn : ∀ i < m, StrictAntiOn φ (Icc (s (2 * i + 1)) (s (2 * i + 2)))` | source | Strictly decreasing on `(s_{2i+1}, s_{2i+2})` (closed equivalent by continuity). |
| `IsRadialWellProfile.min_lt : ∀ i < m, φ (s (2 * i + 2)) < φ (s (2 * i))` | source | `φ(s₀) > φ(s₂) > ... > φ(s₂ₘ)`. |
| `IsRadialWellProfile.max_lt : ∀ i, i + 1 < m → φ (s (2 * i + 1)) < φ (s (2 * i + 3))` | source | `φ(s₁) < φ(s₃) < ... < φ(s_{2m-1})`. |
| `IsRadialWellProfile.tendsto_atTop : Tendsto φ atTop atTop` | source | `φ(s₂ₘ₊₁) = ∞` (`lim_{r → ∞} φ(r) = +∞`). |
| `IsRadialWellBranches.continuousOn_even : ∀ i ≤ m, ContinuousOn (φs (2 * i)) (Ici 0)` | source | Even branches `φ_{2i}` continuous on `[0, ∞)` (`0 ≤ i ≤ m`). |
| `IsRadialWellBranches.strictMonoOn_even : ∀ i ≤ m, StrictMonoOn (φs (2 * i)) (Ici 0)` | source | Even branches strictly increasing on `[0, ∞)`. |
| `IsRadialWellBranches.eqOn_even : ∀ i < m, EqOn (φs (2 * i)) φ (Icc (s (2 * i)) (s (2 * i + 1)))` | source | `φ_{2i} = φ` on `[s_{2i}, s_{2i+1}]` for `i < m`. |
| `IsRadialWellBranches.eqOn_last : EqOn (φs (2 * m)) φ (Ici (s (2 * m)))` | source | `φ_{2m} = φ` on `[s_{2m}, ∞)` (matching `s_{2m+1} = ∞`). |
| `IsRadialWellBranches.tendsto_even : ∀ i ≤ m, Tendsto (φs (2 * i)) atTop atTop` | source | `lim_{s → ∞} φ_{2i}(s) = +∞`. |
| `IsRadialWellBranches.even_le : ∀ i < m, ∀ r, 0 ≤ r → φs (2 * i + 2) r ≤ φs (2 * i) r` | source | `φ_{2i} ≥ φ_{2i+2}` on `[0, ∞)` for `0 ≤ i ≤ m - 1`. |
| `IsRadialWellBranches.continuousOn_odd : ∀ i < m, ContinuousOn (φs (2 * i + 1)) (Ici 0)` | source | Odd branches `φ_{2i+1}` continuous on `[0, ∞)` (`0 ≤ i ≤ m - 1`). |
| `IsRadialWellBranches.strictAntiOn_odd : ∀ i < m, StrictAntiOn (φs (2 * i + 1)) (Ici 0)` | source | Odd branches strictly decreasing on `[0, ∞)`. |
| `IsRadialWellBranches.eqOn_odd : ∀ i < m, EqOn (φs (2 * i + 1)) φ (Icc (s (2 * i + 1)) (s (2 * i + 2)))` | source | `φ_{2i+1} = φ` on `[s_{2i+1}, s_{2i+2}]`. |
| `IsRadialWellBranches.tendsto_odd : ∀ i < m, Tendsto (φs (2 * i + 1)) atTop atBot` | source | `lim_{s → ∞} φ_{2i+1}(s) = -∞`. |
| `IsRadialWellBranches.odd_le : ∀ i, i + 1 < m → ∀ r, 0 ≤ r → φs (2 * i + 1) r ≤ φs (2 * i + 3) r` | source | `φ_{2i+1} ≤ φ_{2i+3}` on `[0, ∞)` for `0 ≤ i ≤ m - 2`. |

## Definition verdicts

1. **Body:**
   Both `IsRadialWellProfile` and `IsRadialWellBranches` (`RadialWells.lean:37-66`) encode Tran's conditions (lines 2045–2066) field-by-field. Index guards handle `m = 1` cleanly (`max_lt` and `odd_le` are vacuously true, while `even_le` at `i = 0` enforces `φs 2 ≤ φs 0`), and every subscript uses addition (`2 * i + 1`, `2 * i + 2`, `2 * i + 3`) with no `ℕ` subtraction underflow. Note also `eqOn_last` explicitly captures `i = m` on `[s (2 * m), ∞)`, which in the book is grouped under `[s_{2m}, s_{2m+1}]` with `s_{2m+1} = ∞`.

2. **Carrier / type:**
   Totalized sequences/functions `(m : ℕ) (s : ℕ → ℝ) (φ : ℝ → ℝ)` and `(φs : ℕ → ℝ → ℝ)` with `Prop`-valued structures (whose `.mk` constructors package all 10 and 11 fields respectively), logged in `docs/SPEC_CHANGES.md` (13 December 2026).

3. **Well-definedness independent of representatives:**
   Completely invariant under altering:
   - `s j` for `j > 2 * m` (only `s 0, ..., s (2 * m)` are referenced; `s_zero` and `s_lt` ensure `0 ≤ s i` for all `i ≤ 2 * m`);
   - `φ r` for `r < 0` (every continuity, monotonicity, agreement, extremum, and limit condition evaluates `φ` strictly on `Ici 0` or `atTop`);
   - `φs j` for `j > 2 * m`, and `φs j r` for `r < 0` (evaluated strictly for `0 ≤ j ≤ 2 * m` and `r ∈ Ici 0` or `atTop`).

4. **Exact characterization vs consistency:**
   Under continuity on `[0, ∞)`, strict monotonicity on each closed interval `[a, b]` (or `[a, ∞)`) is mathematically equivalent to strict monotonicity on `(a, b)` (or `(a, ∞)`), so `IsRadialWellProfile` and `IsRadialWellBranches` characterize Tran's conditions in lines 2045–2066 verbatim. Every profile admits a branch family by extending each monotone piece recursively backwards from `φ_{2m}` with tails dominating the next branch while respecting the ordering `even_le` and `odd_le`.

5. **Dependence on arbitrary choices / junk values:**
   None — no `Classical.choose`, no derivatives, no integrals, no division, and no `ℕ` subtraction.

## Vacuity, source-vs-note, readability, coherence, and editorial observation

- **Vacuity check:** Satisfiable for every `m ≥ 1` (using continuous piecewise-linear profiles and steep linear extensions outside each matched subinterval) and not identically true (`φ = 0` fails `strictMonoOn`, `tendsto_atTop`, etc.).
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Radial-Well-Profile.md` (`## Statement`, `## Behaviour`, `## Fidelity`) accurately presents both structures, the `m ≥ 1` requirement, the `φ(s_{2m+1}) = ∞` notation, and the invariance outside `Ici 0` and indices `≤ 2 * m`.
  *(The earlier editorial remark on `## Why it matters` line 21 regarding `(|p|² - 1)²` vs Lemma 4.34 has been resolved.)*
- **Readability:** Clear, well-structured Lean matching `Chapter 4` notation and `SPEC_CHANGES.md`.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1517 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
