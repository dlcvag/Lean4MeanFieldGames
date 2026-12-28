# Fidelity audit: Interval-Sobolev-Spaces (claude)

Fingerprint: c33dee92d734b04d0b3f93cfd302de70fc68a133db41f6be3a324d0c4a2e17f1

Rechecked on 3 December 2026 against commit 39962191: the Lean and the Statement are unchanged, and the Fidelity section now discloses the bounded-interval restriction of Theorem 8.12. The verdict changes to PASS.

Verdict: PASS

## Premises from the source (written before reading the note or the Lean)

Brezis (2011), Section 8.2 (pp. 202–203) and Section 8.3 (p. 217):

- $I=(a,b)$ an open interval, **possibly unbounded**; real functions; Lebesgue measure.
- $W^{1,p}(I)$, $1\le p\le\infty$: $u\in L^p(I)$ with some $g\in L^p(I)$ such that $\int_I u\varphi' = -\int_I g\varphi$ for all $\varphi\in C^1_c(I)$; norm $\|u\|_p+\|u'\|_p$; Proposition 8.1: Banach.
- $W^{1,p}_0(I)$, **only for $1\le p<\infty$**: the closure of $C^1_c(I)$ in $W^{1,p}(I)$, with the $W^{1,p}$ norm. Footnote 10: "We do not define $W^{1,p}_0$ for $p=\infty$."
- Theorem 8.12 (p. 217), for every such $I$, bounded or unbounded: for $u\in W^{1,p}(I)$, $u\in W^{1,p}_0(I)$ iff $u=0$ on $\partial I$ (on the continuous representative). For unbounded $I$, $\partial I$ is the finite endpoint(s), or empty for $I=\mathbb R$ (Remark 13: $W^{1,p}_0(\mathbb R)=W^{1,p}(\mathbb R)$).

Ruling R4 (`pending_decisions.md`): open carrier, recorded as `I : Opens ℝ` in `docs/SPEC_CHANGES.md`.

## Table of binders

| Binder or hypothesis | Classification |
|---|---|
| `I : Opens ℝ` in `IntervalJet`, `intervalSobolevGraph`, `intervalSobolevZero` and their closedness and completeness theorems; pending_decisions.md R4 | ruled |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` for `IntervalJet` and `intervalSobolevGraph` | source |
| `p = ∞` allowed in `intervalSobolevZero` (Brezis defines none); disclosed as our extension, plan.md section 14 "Exponents" | ruled |
| `IntervalJet I p = WithLp 1 (L^p(I) × L^p(I))` | source |
| `intervalSobolevGraph` test quantifier: `φ : ℝ → ℝ`, `ContDiff ℝ 1 φ`, `HasCompactSupport φ`, `tsupport φ ⊆ I` | source |
| `intervalSobolevZero` test jets: same four conditions, `x.fst =ᵐ φ`, `x.snd =ᵐ deriv φ` on $I$ | source |
| `mem_intervalSobolevZero_Ioo_iff`: `a b : ℝ`, `hab : a < b`, carrier `⟨Ioo a b, isOpen_Ioo⟩` (bounded intervals only); a disclosed stepping stone, plan.md section 7, "Restricted statements and project lemmas", decided 22 November 2026 | ruled |
| `mem_intervalSobolevZero_Ioo_iff`: `hp_top : p ≠ ⊤` (Brezis has no $W^{1,\infty}_0$; the note explains why the characterization fails for our $p=\infty$ closure) | source |
| `mem_intervalSobolevZero_Ioo_iff`: `x : IntervalJet …` | source |
| conclusion witness `u_tilde`, `ContinuousOn u_tilde (Icc a b)`, a.e. equality on `(a,b)`, `u_tilde a = 0`, `u_tilde b = 0` | source |

## Definition verdicts

- **`intervalSobolevGraph`.** Body: the integration-by-parts identity against $C^1_c(I)$, on `Lp` classes; integrals are genuine because $u\in L^p(I)$ and $\varphi,\varphi'$ are continuous with compact support (`integrable_mul_of_continuous_hasCompactSupport`). Carrier: a submodule of $L^p\times_1 L^p$, giving exactly $\|u\|_p+\|u'\|_p$. Well defined on classes: yes. Characterizes Brezis's $W^{1,p}(I)$ as his graph: yes. No arbitrary choice.
- **`intervalSobolevZero`.** Body: closure of the span of test jets $(\varphi|_I,\varphi'|_I)$; the span equals the set of test jets (`span_testJetSet_eq_self`). For $p<\infty$ this is exactly Brezis's closure of $C^1_c(I)$ in $W^{1,p}(I)$, since $W^{1,p}$ carries the norm of the jet space. Well defined: yes. No arbitrary choice. At $p=\infty$ it is our own object, disclosed, and no theorem attributes a property of it to Brezis.
- `intervalSobolevZero_le_intervalSobolevGraph`, closedness and completeness: correct and as Brezis says.

## Source against note

The definitions match Brezis. `mem_intervalSobolevZero_Ioo_iff` gives Theorem 8.12 only for a bounded interval $(a,b)$, while Brezis proves it for every open interval. The Fidelity section now says so plainly: Theorem 8.12 holds for bounded and unbounded intervals (vanishing at the finite endpoint, and $W^{1,p}_0(\mathbb R)=W^{1,p}(\mathbb R)$), this note proves only the bounded case, and the unbounded cases are not formalized. The Statement names the restriction ("on a bounded open interval"), and the bounded case is true as written. All three conditions of the stepping-stone paragraph of section 7 of `plan.md` hold, so the restricting binder is `ruled`. (In my earlier version of this comparison this row was `excess`, because the disclosure was missing.)

## Note against Lean

Otherwise the Lean matches the Statement. The characterization's right side, `x ∈ intervalSobolevGraph` plus a continuous $\tilde u$ on $[a,b]$ equal to $u$ a.e. with $\tilde u(a)=\tilde u(b)=0$, is Brezis's "$u=0$ on $\partial I$" on his continuous representative (Theorem 8.2).

## Constants, vacuity, junk values

No constants. Satisfiable ($I=(0,1)$, $p=2$, the zero jet, or the jet of a bump). No junk: `deriv φ` is classical for `ContDiff ℝ 1`, and the integrals are of integrable functions.

## Mechanical warnings

`mfg.py coherence` printed no warning for this statement.

## Conclusion

PASS. The definitions of $W^{1,p}(I)$ and $W^{1,p}_0(I)$ are faithful, the $p=\infty$ case of $W^{1,p}_0$ is disclosed as our extension, and the bounded-interval form of Theorem 8.12 is now a disclosed stepping stone. It does not count as Brezis's full Theorem 8.12 for coverage.
