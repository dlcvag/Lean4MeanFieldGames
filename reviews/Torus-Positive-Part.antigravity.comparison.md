# Fidelity Audit: Torus-Positive-Part

**Note:** `vault/AnalysisBase/Sobolev/Torus-Positive-Part.md`
**Lean:** `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_posPart`
**Challenge:** `Challenges.AnalysisBase.Sobolev.TorusLattice`
**Auditor:** `antigravity` (`antigravity-audit-1`)
**Fingerprint:** `ca8177800847e248dd95fb7a22af5b5a11b14dde561a1c1ffa9e9139b531bf4a`

Rechecked on 8 December 2026; the statement is unchanged.
Rechecked on 3 December 2026 after the merge of main (6f870e65); the statement is unchanged.

## 1. Premises First (from the source)

**Source:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions* (revised edition, 2015), §4.2.2, Theorem 4.4(iii), p. 153 (proof pp. 154–155).

- **Standing assumptions and quantifiers in Evans & Gariepy:**
  - Open set $U \subset \mathbb{R}^d$ (here the periodic analogue on $\mathbb{T}^d$ with normalized Haar measure).
  - Exponent $1 \le p < \infty$ (or $u \in W^{1,1}_{\mathrm{loc}}(U)$); on the finite-measure torus, $p = \infty$ also holds via $W^{1,\infty}(\mathbb{T}^d) \subset W^{1,1}(\mathbb{T}^d)$.
  - Function $u \in W^{1,p}(U)$.
- **Conclusion in Evans & Gariepy:** $u^+ = \max(u, 0) \in W^{1,p}(U)$ with weak derivatives $D_i u^+ = D_i u$ a.e. on $\{u > 0\}$ and $D_i u^+ = 0$ a.e. on $\{u \le 0\}$.

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Dimension $d \ge 0$ (vacuously true for `i : Fin 0` when $d = 0$). |
| `{p : ℝ≥0∞}` | `source` | Integrability exponent $p$. |
| `[Fact (1 ≤ p)]` | `source` | $1 \le p \le \infty$; extends Evans–Gariepy's $1 \le p < \infty$ to $p = \infty$ per `plan.md` section 14 ("Endpoints") and `docs/SPEC_CHANGES.md` (30 November 2026). Proof sketch below. |
| `(u : W1p d p)` — field `u.val.1 : Lp ℝ p (torusMeasure d)` | `source` | Function class $u \in L^p(\mathbb{T}^d)$. |
| `(u : W1p d p)` — field `u.val.2 : Fin d → Lp ℝ p (torusMeasure d)` | `source` | Coordinate weak derivatives $D_i u \in L^p(\mathbb{T}^d)$. |
| `(u : W1p d p)` — field `u.property : u.val ∈ weakGradientGraph d p` | `source` | Weak-derivative integration-by-parts identity against all `SmoothPeriodic d` tests. |
| `(i : Fin d)` | `source` | Coordinate index $i \in \{1, \dots, d\}$. |

## 3. Proof Sketch for Generalization (`plan.md` section 14)

- **Endpoint $p = \infty$:** Because `torusMeasure d` is a probability measure, `MemLp f ⊤ (torusMeasure d)` implies `MemLp f 1 (torusMeasure d)`. Thus any $u \in W^{1,\infty}(\mathbb{T}^d)$ induces an element of $W^{1,1}(\mathbb{T}^d)$ with the same a.e. representative for `value u` and `Torus.gradient i u`. Applying the $p = 1$ theorem yields `HasWeakDeriv i (fun x => max (value u x) 0) (fun x => if 0 < value u x then Torus.gradient i u x else 0)`.

## 4. Constants and Witnesses

No existential constants or witnesses appear in the conclusion.

## 5. Detailed Comparison

- **Source against note:** The note states the periodic analogue of Evans–Gariepy Theorem 4.4(iii) for $1 \le p \le \infty$, explicitly stating the weak-derivative identity in the sense of `HasWeakDeriv` and documenting in Fidelity both the $p = \infty$ extension and the fact that the constructed `W1p` element `posPart` is not yet in `Spec/`.
- **Note against Lean:** Every binder, exponent, and formula matches. `HasWeakDeriv` includes $L^1$ integrability of both `max (value u) 0` and `if 0 < value u then gradient i u else 0`, together with the integration-by-parts identity against all `SmoothPeriodic d` tests.
- **Vacuity:** Non-vacuous; witnessed by `d = 1`, `p = 2`, `u = 0`, `i = 0`.
- **Junk values:** Both functions in `HasWeakDeriv` are explicitly required to be `Integrable` with respect to `torusMeasure d`, and smooth periodic tests are bounded, so both Bochner integrals in `HasWeakDeriv` are genuine. Representative dependence of `value u` and `Torus.gradient i u` is harmless because changing them on a null set leaves `HasWeakDeriv` invariant.
- **Definitions:** `W1p`, `value`, `gradient`, `HasWeakDeriv`, and `torusMeasure` match their specifications in `AnalysisBase.Spec.Sobolev.Torus` and `AnalysisBase.Spec.Domains.Torus`.
- **Readability:** Clean and matches standard mathematical statement.
- **Weak targets:** Faithfully states the weak derivative of $u^+$ (the $L^p$ membership of $u^+$ and $\mathbf{1}_{\{u>0\}} D_i u$ follows trivially by pointwise domination $|u^+| \le |u|$ and $|\mathbf{1}_{\{u>0\}} D_i u| \le |D_i u|$).
- **Known traps:** All endpoints $1 \le p \le \infty$ are covered; no representative-dependence bug.
- **Mechanical warnings (`mfg.py coherence`):** None for `Torus-Positive-Part`.

Verdict: PASS
