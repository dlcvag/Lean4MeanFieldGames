# Fidelity audit: Viscous-HJ-Global-Solution

Rechecked on 12 December 2026; the statement is unchanged. (Updated fingerprint `c7d88a91321e07b490cc38b24be3c2b89b3beb7dca833649236d955c43cc2a41`; `git diff 5d2fa5b8 HEAD` confirms that only `"PDEBase.Parabolic.IsGlobalHJSolution.mk"` was added to `lean:` and the missing wikilink `[[Bounded-Hamiltonian]]` was added to line 19 of `vault/PDEBase/Parabolic/Viscous-HJ-Global-Solution.md`, leaving the mathematical statement and Lean definition unchanged.)

- **Note:** `Viscous-HJ-Global-Solution` (`vault/PDEBase/Parabolic/Viscous-HJ-Global-Solution.md`)
- **Lean declaration:** `PDEBase.Parabolic.IsGlobalHJSolution` (`lean/PDEBase/Spec/Parabolic/ViscousHJ.lean:125-128`)
- **Challenge:** none (definition note)
- **Source:** H. V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), `\eqref{Lec7-Cvarepsilon}` (`chapter1-HJ.tex`, lines 1266–1271 and line 1295), extended with the zeroth-order term `\lambda u` per the owner's decision of 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16); moved unchanged to `lean/PDEBase/Spec/Parabolic/ViscousHJ.lean` on 11 December 2026 (`docs/SPEC_CHANGES.md`).
- **Auditor:** `antigravity` (`antigravity-audit-1`)
- **Fingerprint:** `4f1fba23735e6198e55faf47c73e7db0c6f9d3021823afdaa0908bae9bd17ecb`

## Reconstructed premises from source

In Section 1.6 of Tran (2021) (`\eqref{Lec7-Cvarepsilon}`, `chapter1-HJ.tex`, lines 1266–1271 and 1295), the viscous Cauchy problem on `\mathbb{R}^n \times [0, \infty)` is
`u_t^\varepsilon + H(x, Du^\varepsilon) = \varepsilon \Delta u^\varepsilon` in `\mathbb{R}^n \times (0, \infty)`, `u^\varepsilon(x, 0) = u_0(x)` on `\mathbb{R}^n`.
Under the owner's decisions of 29 November 2026 (`docs/TRAN2021_PLAN.md`, section 14: construct classical solutions from scratch) and 7 December 2026 (`docs/TRAN2021_PLAN.md`, section 16: include the zeroth-order term `\lambda u`, with `\lambda = 0` recovering the book's Cauchy problem), a global classical solution on `\mathbb{R}^n \times [0, \infty)` with initial datum `u_0` satisfies `u(x, 0) = u_0(x)` for all `x \in \mathbb{R}^n` and restricts to a finite-horizon closed classical solution (`IsClosedHJSolution`) on `\mathbb{R}^n \times [0, T]` for every `T > 0`, with qualitative bounds `A_0, A_1, A_2` allowed to depend on `T`.

## Binder and hypothesis audit

Covers every parameter and both fields of `IsGlobalHJSolution` (with the eight fields of `IsClosedHJSolution` and six fields of `IsHeatRegular` audited in `Viscous-HJ-Closed-Solution` and `Heat-Regular-Function`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | typing | Ambient spatial dimension of `Eucl n = EuclideanSpace ℝ (Fin n)`. |
| `(ε : ℝ)` | source | Viscosity coefficient `\varepsilon` in `\eqref{Lec7-Cvarepsilon}`. |
| `(lam : ℝ)` | ruled (docs/TRAN2021_PLAN.md, section 16, decision of 7 December 2026) | Zeroth-order damping coefficient `\lambda` unifying the Cauchy (`\lambda = 0`) and static (`\lambda = 1`, `t \to \infty`) viscous equations. |
| `(H : Eucl n → Eucl n → ℝ)` | source | Hamiltonian `H(x, p)` in `\eqref{Lec7-Cvarepsilon}`. |
| `(u₀ : Eucl n → ℝ)` | source | Initial datum `u_0` at `t = 0` (`\eqref{Lec7-Cvarepsilon}`). |
| `(u : Eucl n × ℝ → ℝ)` | source | Candidate global solution `u(x, t)` (space first). |
| `init : ∀ x : Eucl n, u (x, 0) = u₀ x` (`IsGlobalHJSolution` field) | source | Initial condition `u(x, 0) = u_0(x)` on `\mathbb{R}^n` (`\eqref{Lec7-Cvarepsilon}`). |
| `closed : ∀ T : ℝ, 0 < T → ∃ A0 A1 A2 : ℝ, IsClosedHJSolution ε lam H T u A0 A1 A2` (`IsGlobalHJSolution` field) | ruled (docs/TRAN2021_PLAN.md, section 14, decision of 29 November 2026) | On every finite strip `\mathbb{R}^n \times [0, T]` (`T > 0`), `u` is a closed classical solution with `T`-dependent bounds `(A_0, A_1, A_2)`. |

## Definition audit (five required verdicts)

1. **Body:**
   - `init` enforces `u(x, 0) = u_0(x)` for all `x \in \mathbb{R}^n`.
   - `closed` quantifies strictly over `T > 0`, asserting `∃ A0 A1 A2, IsClosedHJSolution ε lam H T u A0 A1 A2`. For every `(x, t) \in \mathbb{R}^n \times (0, \infty)`, choosing `T = t + 1` gives `(x, t) \in \mathbb{R}^n \times (0, T)`, so the PDE `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` holds everywhere on `\mathbb{R}^n \times (0, \infty)` with genuine two-sided time derivatives and `C^2` spatial derivatives, `u`, `Du`, `D^2 u` are continuous on `\mathbb{R}^n \times [0, \infty)` and bounded on every finite strip, and `u_t` is continuous on `\mathbb{R}^n \times (0, \infty)`. Unlike the finite-horizon structures, there is no degenerate `T \le 0` regime because `0 < T` is built into `closed`.
   - **Verdict on body:** Sound.

2. **Carrier / type:**
   - `IsGlobalHJSolution : {n : ℕ} → ℝ → ℝ → (Eucl n → Eucl n → ℝ) → (Eucl n → ℝ) → (Eucl n × ℝ → ℝ) → Prop`.
   - Clean `Prop` structure on space-first functions matching `IsClosedHJSolution`.
   - **Verdict on carrier / type:** Sound.

3. **Representative independence:**
   - No quotient is involved. Because `init` inspects `t = 0` and each `IsClosedHJSolution ε lam H T u A0 A1 A2` depends strictly on the values of `u` on `\mathbb{R}^n \times [0, T]`, `IsGlobalHJSolution` depends strictly on the values of `u` for `t \ge 0` (exactly as stated in `## Statement`).
   - **Verdict on representative independence:** Sound.

4. **Characterization of the source:**
   - Characterizes global-in-time classical solutions of `u_t + \lambda u + H(x, Du) = \varepsilon \Delta u` on `\mathbb{R}^n \times [0, \infty)` with initial datum `u_0` and strip-wise `C^2_x` bounds (specializing to Tran `\eqref{Lec7-Cvarepsilon}` at `\lambda = 0`, matching `docs/TRAN2021_PLAN.md` §§14, 16). Matches `vault/PDEBase/Parabolic/Viscous-HJ-Global-Solution.md` (`## Statement`, items 1–2) verbatim.
   - **Verdict on characterization:** Sound.

5. **Arbitrary choices and junk values:**
   - None. Every `T > 0` supplies `IsClosedHJSolution`, ensuring every time and space derivative is genuine; no `Classical.choose`, integral, division, or `sSup`/`sInf` occurs.
   - **Verdict on arbitrary choices / junk values:** Sound.

## Mechanical warnings from `mfg.py coherence`

Adding `PDEBase.Parabolic.IsGlobalHJSolution.mk` (and the other `.mk` constructors on their notes) plus the wikilink to `[[Bounded-Hamiltonian]]` cleared all four earlier notices; `mfg.py coherence` now reports `1160 notes, 0 problems`, and there is no zero-argument `Prop` in its closure.

Verdict: PASS
