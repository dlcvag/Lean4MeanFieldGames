# Fidelity Audit: Torus-Smooth-Chain-Rule

**Note:** `vault/AnalysisBase/Sobolev/Torus-Smooth-Chain-Rule.md`
**Lean:** `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth`
**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLattice`
**Auditor:** `antigravity` (`antigravity-audit-1`)
**Fingerprint:** `f223e07b506516555588dd5f37a610241f64fb7f4101ad474da1a598a553a8ea`

Rechecked on 8 December 2026; the statement is unchanged.
Rechecked on 3 December 2026 after the merge of main (6f870e65); the statement is unchanged.

## 1. Premises First (from the source)

**Sources:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions* (revised edition, 2015), §4.2.2, Theorem 4.4(ii) and finite-measure remark, p. 153 (proof pp. 154–155); Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), Proposition 9.5, p. 270.

- **Standing assumptions and quantifiers in the sources:**
  - Open set $U \subset \mathbb{R}^d$ (here the finite-measure torus $\mathbb{T}^d$).
  - Exponent $1 \le p < \infty$ in Evans–Gariepy, $1 \le p \le \infty$ in Brezis.
  - $u \in W^{1,p}(U)$.
  - $F \in C^1(\mathbb{R})$ with $F'$ globally bounded (and $F(0) = 0$ if $|U| = \infty$; not needed when $|U| < \infty$, as noted in Evans–Gariepy's finite-measure remark).
- **Conclusion in the sources:** $F \circ u \in W^{1,p}(U)$ with weak derivatives $D_i(F \circ u) = F'(u) D_i u$ for every coordinate $i$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d \ge 0$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p$. |
| `[Fact (1 ≤ p)]` | `source` | $1 \le p \le \infty$; matches Brezis Prop. 9.5 and extends Evans–Gariepy's $1 \le p < \infty$ to $p = \infty$ per `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (30 November 2026). Proof sketch below. |
| `(u : W1p d p)` — field `u.val.1 : Lp ℝ p (torusMeasure d)` | `source` | Function class $u \in L^p(\mathbb{T}^d)$. |
| `(u : W1p d p)` — field `u.val.2 : Fin d → Lp ℝ p (torusMeasure d)` | `source` | Coordinate weak derivatives $D_i u \in L^p(\mathbb{T}^d)$. |
| `(u : W1p d p)` — field `u.property : u.val ∈ weakGradientGraph d p` | `source` | Weak-derivative integration-by-parts identity against all `SmoothPeriodic d` tests. |
| `{F : ℝ → ℝ}` | `source` | Outer composition function $F$. |
| `(hF : ContDiff ℝ ∞ F)` | `ruled` | Stepping-stone restriction from $C^1(\mathbb{R})$ to $C^\infty(\mathbb{R})$; allowed by `plan.md` section 7 ("A stepping stone may be approved", decided 22 November 2026), as the title ("The smooth chain rule"), Statement ("$C^\infty$"), and Fidelity all state the restriction explicitly. |
| `{C : ℝ≥0}` | `source` | Uniform bound constant for $|F'|$. |
| `(hC : ∀ t, ‖deriv F t‖₊ ≤ C)` | `source` | Global boundedness of $F'$. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Proof Sketch for Generalization (`plan.md` section 14)

- **Endpoint $p = \infty$:** Since `torusMeasure d` is a probability measure, `W1p d ⊤ ⊆ W1p d 1` (preserving a.e. representatives of `value u` and `Torus.gradient i u`), so applying the $p = 1$ chain rule gives `HasWeakDeriv i (fun x => F (value u x)) (fun x => deriv F (value u x) * Torus.gradient i u x)`.

## 4. Constants and Witnesses

No existential constants or witnesses appear in the conclusion.

## 5. Detailed Comparison

- **Source against note:** The note clearly states the $C^\infty$ stepping-stone restriction relative to Evans–Gariepy Theorem 4.4(ii) and Brezis Proposition 9.5 (satisfying all three criteria of the 22 November 2026 ruling in `plan.md` section 7), notes the omission of $F(0) = 0$ on the finite-measure torus, and records the $p = \infty$ inclusion.
- **Note against Lean:** Every binder, hypothesis, and conclusion matches between the Statement and the Lean signature.
- **Vacuity:** Non-vacuous; witnessed by `d = 1`, `p = 2`, `u = 0`, `F = id`, `C = 1`, `i = 0`.
- **Junk values:** Since `hF : ContDiff ℝ ∞ F`, `F` is everywhere differentiable, so `deriv F` is never a junk value. `HasWeakDeriv` includes $L^1$ integrability of both `F ∘ u` and `F'(u) D_i u`, so the Bochner integrals in `HasWeakDeriv` are genuine.
- **Definitions:** `W1p`, `value`, `gradient`, `HasWeakDeriv`, and `torusMeasure` match their `Spec/` definitions.
- **Readability:** Clean and standard mathematical language.
- **Weak targets:** Appropriately scoped as the smooth chain rule stepping stone (with `compSmooth` noted as deferred until in `Spec/`).
- **Known traps:** All endpoints $1 \le p \le \infty$ are included; no representative-dependence issue; no junk `deriv`.
- **Mechanical warnings (`mfg.py coherence`):** None for `Torus-Smooth-Chain-Rule`.

Verdict: PASS
