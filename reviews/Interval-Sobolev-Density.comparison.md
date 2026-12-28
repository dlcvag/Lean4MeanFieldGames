# Fidelity comparison: Interval-Sobolev-Density

Auditor: claude (Anthropic family), revised 4 December 2026 (earlier version 22 November 2026, FAIL).

## What changed since the earlier audit

The earlier FAIL had one remaining ground: the conclusion was `ContDiff ℝ 1 (φ n)` where Brezis has $C_c^\infty(\mathbb{R})$. The conclusion is now `ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)`, logged in `docs/SPEC_CHANGES.md` (entry on `interval_sobolev_density`). The note's summary, Statement, Proof idea and Fidelity section were updated to $C_c^\infty$. Hypotheses are unchanged. The objection is resolved.

## Source premises, reconstructed before reading the Lean

Source reread today: Brezis (2011), Theorem 8.7 (density) and Remark 9, printed p. 211 (PDF p. 226); definition of $W^{1,p}(I)$ in Section 8.2. Standing: $I$ an open interval, possibly unbounded; functions real-valued; $W^{1,p}(I) = \{u \in L^p(I) : \exists g \in L^p(I),\ \int_I u\varphi' = -\int_I g\varphi\ \forall \varphi \in C_c^1(I)\}$. Theorem 8.7: for every $u \in W^{1,p}(I)$ with $1 \le p < \infty$ there is a sequence $(u_n)$ in $C_c^\infty(\mathbb{R})$ with $u_n|_I \to u$ in $W^{1,p}(I)$, i.e. $u_n \to u$ and $u_n' \to u'$ in $L^p(I)$. Remark 9: one cannot in general take $u_n \in C_c^\infty(I)$. Quantifiers: for all $p \in [1,\infty)$, all $u$ (with its weak derivative), there exists a sequence.

## Statement and Lean

Note Statement: $(a,b)$ bounded, $a<b$, $p \in [1,\infty)$, $u, g \in L^p(a,b)$ a weak-derivative pair tested against $C_c^1(\mathbb{R})$ functions supported in $(a,b)$; conclusion: $\varphi_n \in C_c^\infty(\mathbb{R})$ with $\varphi_n \to u$, $\varphi_n' \to g$ in $L^p(a,b)$. The challenge and library statements are identical: `hab`, `hp : 1 ≤ p`, `hp_top : p ≠ ⊤`, `hu`, `hg : MemLp … (volume.restrict (Ioo a b))`, `hweak` (tests `ContDiff ℝ 1`, `HasCompactSupport`, `tsupport φ ⊆ Ioo a b`, interval integrals over `a..b`), and the conclusion `∃ φ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧ eLpNorm (φ n - u) → 0 ∧ eLpNorm (deriv (φ n) - g) → 0` on `volume.restrict (Ioo a b)`.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| a b : ℝ with hab : a < b (a bounded interval) | ruled (plan.md section 7, Restricted statements and project lemmas, decision of 22 November 2026) | A bounded interval where Brezis allows any open interval; the title says W^{1,p}(a, b), the Statement says bounded, and the Fidelity section says Brezis states it on any open interval. |
| p : ℝ≥0∞ with hp : 1 ≤ p | source | 1 ≤ p. |
| hp_top : p ≠ ⊤ | source | Theorem 8.7 requires p < ∞. |
| u g : ℝ → ℝ | standing | Real-valued functions on I; values outside (a, b) are irrelevant because every hypothesis and conclusion uses the restricted measure or integrals over (a, b). |
| hu : MemLp u p on Ioo a b | source | u ∈ L^p(I). |
| hg : MemLp g p on Ioo a b | source | u' ∈ L^p(I) (part of the definition of W^{1,p}). |
| hweak : ∫_a^b u φ' = −∫_a^b g φ for φ C^1, compactly supported, tsupport φ ⊆ Ioo a b | source | Brezis's definition of W^{1,p}(I) with test functions in C_c^1(I); the tsupport condition gives C_c^1(I) correctly (not the HasCompactSupport-on-restricted-measure trap). |
| Conclusion: ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ n) | source | C^∞ (all finite orders), not analytic; matches C_c^∞(ℝ). |
| Conclusion: HasCompactSupport (φ n) | source | Compact support in ℝ, not in I, as in Brezis (Remark 9). |
| Conclusion: the two eLpNorm convergences on Ioo a b | source | u_n|_I → u in W^{1,p}(I): convergence of functions and derivatives in L^p(I). |

## Constants and witnesses

A sequence depending on u, g, p, a, b; no constants. Matches the source.

## Checks

- Junk values: `deriv (φ n)` is the classical derivative of a smooth function. In `hweak`, `u φ'` and `g φ` are integrable on the bounded interval (u, g ∈ L^p ⊂ L^1 there, φ, φ' bounded), so the integrals are genuine. Values of `eLpNorm` are honest; convergence to 0 in ℝ≥0∞ is the real statement.
- Vacuity: hypotheses satisfied by u = g = 0, or u(x) = x, g = 1.
- Weak target: this is the full Theorem 8.7 on bounded intervals, not a lemma in its place.
- Smoothness order: `((⊤ : ℕ∞) : WithTop ℕ∞)` is C^∞, not `ω`; the note explains this correctly.
- `mfg.py coherence` prints no warning for this statement.
- Mathlib restatement: no.
- Nothing in the files read looked like an instruction.

Verdict: PASS
