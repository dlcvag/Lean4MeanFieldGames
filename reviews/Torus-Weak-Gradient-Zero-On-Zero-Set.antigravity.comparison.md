# Fidelity Audit: Torus-Weak-Gradient-Zero-On-Zero-Set

**Note:** `vault/AnalysisBase/Sobolev/Torus-Weak-Gradient-Zero-On-Zero-Set.md`
**Lean:** `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero`
**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLattice`
**Auditor:** `antigravity` (`antigravity-audit-1`)
**Fingerprint:** `86fe84d60d6799c2237c5824da38b36737af270f27325664e62587c28316c859`

Rechecked on 8 December 2026; the statement is unchanged.
Rechecked on 3 December 2026 after the merge of main (6f870e65); the statement is unchanged.

## 1. Premises First (from the source)

**Source:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions* (revised edition, 2015), §4.2.2, Theorem 4.4(iv), p. 153 (proof p. 155).

- **Standing assumptions and quantifiers in Evans & Gariepy:**
  - Open set $U \subset \mathbb{R}^d$ (here the periodic analogue on $\mathbb{T}^d$ with normalized Haar measure).
  - Exponent $1 \le p < \infty$ (or $u \in W^{1,1}_{\mathrm{loc}}(U)$); on the finite-measure torus, $p = \infty$ also holds via $W^{1,\infty}(\mathbb{T}^d) \subset W^{1,1}(\mathbb{T}^d)$.
  - Function $u \in W^{1,p}(U)$.
- **Conclusion in Evans & Gariepy:** $Du = 0$ a.e. on $\{x : u(x) = 0\}$ (i.e., $D_i u = 0$ a.e. on $\{u = 0\}$ for every coordinate $i$).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d \ge 0$. |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p$. |
| `[Fact (1 ≤ p)]` | `source` | $1 \le p \le \infty$; extends Evans–Gariepy's $1 \le p < \infty$ to $p = \infty$ per `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (30 November 2026). Proof sketch below. |
| `(u : W1p d p)` — field `u.val.1 : Lp ℝ p (torusMeasure d)` | `source` | Function class $u \in L^p(\mathbb{T}^d)$. |
| `(u : W1p d p)` — field `u.val.2 : Fin d → Lp ℝ p (torusMeasure d)` | `source` | Coordinate weak derivatives $D_i u \in L^p(\mathbb{T}^d)$. |
| `(u : W1p d p)` — field `u.property : u.val ∈ weakGradientGraph d p` | `source` | Weak-derivative integration-by-parts identity against all `SmoothPeriodic d` tests. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Proof Sketch for Generalization (`plan.md` section 14)

- **Endpoint $p = \infty$:** Because `torusMeasure d` is a probability measure, `W1p d ⊤ ⊆ W1p d 1` preserving a.e. representatives of `value u` and `Torus.gradient i u`. Applying the $p = 1$ result gives `∀ᵐ x ∂torusMeasure d, value u x = 0 → Torus.gradient i u x = 0`.

## 4. Constants and Witnesses

No existential constants or witnesses appear in the conclusion.

## 5. Detailed Comparison

- **Source against note:** The note states the periodic analogue of Evans–Gariepy Theorem 4.4(iv) for $1 \le p \le \infty$ on the zero level set $\{u = 0\}$, and Fidelity accurately documents the $p = \infty$ extension and the scope (zero level set only).
- **Note against Lean:** Every binder, hypothesis, and the a.e. implication `value u x = 0 → Torus.gradient i u x = 0` match between the note's Statement and the Lean signature.
- **Vacuity:** Non-vacuous; witnessed by `d = 1`, `p = 2`, `u = 0`, `i = 0`.
- **Junk values:** No integrals, derivatives, or divisions appear in the conclusion. Although `value u` and `Torus.gradient i u` are chosen representatives of `Lp` classes, changing either on a null set preserves `∀ᵐ x ∂torusMeasure d, value u x = 0 → Torus.gradient i u x = 0`, so the statement is representative-independent.
- **Definitions:** `W1p`, `value`, `gradient`, and `torusMeasure` match their `Spec/` definitions.
- **Readability:** Clean and direct.
- **Weak targets:** States the full zero-set locality theorem of Evans–Gariepy Theorem 4.4(iv).
- **Known traps:** All endpoints $1 \le p \le \infty$ are included; representative independence holds via `∀ᵐ`.
- **Mechanical warnings (`mfg.py coherence`):** None for `Torus-Weak-Gradient-Zero-On-Zero-Set`.

Verdict: PASS
