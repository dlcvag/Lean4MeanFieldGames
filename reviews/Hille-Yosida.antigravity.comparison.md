# Fidelity Audit: `Hille-Yosida`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (Springer, 2011), Chapter 7, §7.1–7.2, Theorem 7.4 (Hille–Yosida), printed p. 185 (PDF p. 200; proof on printed pp. 185–189).

- **Standing assumptions of Chapter 7 (printed p. 181):**
  - $H$ is a real Hilbert space (Brezis works over $\mathbb{R}$ throughout the book), with inner product $(\cdot, \cdot)$ and norm $|\cdot|$.
  - An unbounded linear operator $A : D(A) \subset H \to H$ has a linear subspace $D(A) \subset H$ as its domain and is linear on $D(A)$.
  - $A$ is *monotone* if $(Av, v) \ge 0$ for all $v \in D(A)$, and *maximal monotone* if in addition $R(I + A) = H$, i.e., for every $f \in H$ there exists $u \in D(A)$ such that $u + Au = f$.
- **Explicit premises of Theorem 7.4 (printed p. 185):**
  - $A$ is a maximal monotone (unbounded linear) operator on $H$.
  - $u_0 \in D(A)$.
- **Conclusion of Theorem 7.4 (printed p. 185):**
  - There exists a unique function $u \in C^1([0, +\infty); H) \cap C([0, +\infty); D(A))$ (where $D(A)$ carries the graph norm $|v| + |Av|$ or equivalent Hilbert norm $(|v|^2 + |Av|^2)^{1/2}$, footnote 2) satisfying $\frac{du}{dt} + Au = 0$ on $[0, +\infty)$ and $u(0) = u_0$.
  - Moreover, $|u(t)| \le |u_0|$ and $\left|\frac{du}{dt}(t)\right| = |Au(t)| \le |Au_0|$ for all $t \ge 0$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.Monotone.hilleYosida` uses the project predicate `AnalysisBase.Monotone.IsMaximalMonotoneLinear` (defined in `AnalysisBase.Spec.Monotone.Linear` as `IsMonotoneLinear A ∧ ∀ f : H, ∃ u : A.domain, (u : H) + A u = f`, where `IsMonotoneLinear A` is `∀ v : A.domain, 0 ≤ ⟪A v, (v : H)⟫`) together with Mathlib's `LinearPMap` (`H →ₗ.[ℝ] H`). Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{H : Type*}` | `standing` | Underlying type of the Hilbert space $H$ (Brezis Chapter 7, p. 181). |
| `[NormedAddCommGroup H]` | `standing` | Normed additive group structure of the Hilbert space $H$ (Brezis Chapter 7, p. 181). |
| `[InnerProductSpace ℝ H]` | `standing` | Real inner product space structure on $H$ (Brezis works over $\mathbb{R}$ throughout; Chapter 7, p. 181). |
| `[CompleteSpace H]` | `standing` | Completeness of the Hilbert space $H$ (Brezis Chapter 7, p. 181). |
| `{A : H →ₗ.[ℝ] H}` | `source` | Unbounded linear operator $A : D(A) \subset H \to H$ (Mathlib `LinearPMap`, with linear subspace `A.domain` and linear map `A.toFun`). |
| `(hA : IsMaximalMonotoneLinear A)` | `source` | Hypothesis that $A$ is maximal monotone: `∀ v : A.domain, 0 ≤ ⟪A v, (v : H)⟫` and `∀ f : H, ∃ u : A.domain, (u : H) + A u = f` (Brezis §7.1, p. 181, and Theorem 7.4, p. 185). |
| `(u₀ : A.domain)` | `source` | Initial datum $u_0 \in D(A)$ (Brezis Theorem 7.4, p. 185). |

## 3. Constants and witnesses in the conclusion

The conclusion introduces no unspecified constants: both norm estimates have exact coefficient $1$ ($\|u(t)\| \le \|u_0\|$ and $\|w(t)\| \le \|Au_0\|$), matching Brezis Theorem 7.4. The witnesses $u, w : \mathbb{R} \to H$ are uniquely determined on $[0, \infty)$ by $A$ and $u_0$ (with $w(t) = Au(t)$ and $u'(t) = -w(t)$ for $t \ge 0$).

## 4. Source against note

- **Setting and premises:** Real Hilbert space $H$, maximal monotone unbounded linear operator $A : D(A) \subseteq H \to H$, and $u_0 \in D(A)$. Matches Brezis §7.1 and Theorem 7.4 without any extra hypothesis (density of $D(A)$ is not assumed, matching Brezis).
- **Regularity and equation:** Existence of $u, w : \mathbb{R} \to H$ with $u(0) = u_0$, $u(t) \in D(A)$, $w(t) = Au(t)$, $u$ and $w$ continuous on $[0, \infty)$, and `HasDerivWithinAt u (-w t) (Set.Ici 0) t` for all $t \ge 0$. For $t > 0$, `[0, ∞)` is a neighborhood of $t$ so the derivative within `[0, ∞)` is the two-sided derivative; at $t = 0$, it is the right derivative. Continuity of $u$ and $w = Au$ on $[0, \infty)$ is exact equivalence with $u \in C([0, \infty); D(A))$ for the graph norm, and continuity of $-w$ gives $u \in C^1([0, \infty); H)$ solving $u' + Au = 0$ on $[0, \infty)$.
- **Norm bounds:** $\|u(t)\| \le \|u_0\|$ and $\|w(t)\| \le \|Au_0\|$ for $t \ge 0$; since $u'(t) = -w(t) = -Au(t)$, $\|u'(t)\| = \|Au(t)\| \le \|Au_0\|$ follows immediately.
- **Uniqueness:** The uniqueness clause applies to every $v : \mathbb{R} \to H$ with $v(t) \in D(A)$ for $t \ge 0$, $v(0) = u_0$, and `HasDerivWithinAt v (-(A ⟨v t, hv_dom ht⟩)) (Set.Ici 0) t` for $t \ge 0$, concluding $v(t) = u(t)$ for all $t \ge 0$. Every $v \in C^1([0, \infty); H) \cap C([0, \infty); D(A))$ solving $v' + Av = 0$ satisfies these hypotheses, so uniqueness is at least as strong as Brezis's (and remains true by Brezis Step 1, which uses only differentiability of $v - u$ and monotonicity of $A$).

## 5. Note against Lean

The prose Statement in `vault/AnalysisBase/Monotone/Hille-Yosida.md`, the challenge signature in `Challenges/AnalysisBase/Monotone/HilleYosida.lean`, and the proved theorem signature `AnalysisBase.Monotone.hilleYosida` in `lean/AnalysisBase/Monotone/HilleYosida.lean` agree on every binder, hypothesis, and conjunct of the conclusion.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous on every real Hilbert space: e.g., $A = 0$ or $A = I$ on $D(A) = H$ (maximal monotone, yielding $u(t) = u_0$ or $u(t) = e^{-t} u_0$), or $A = -\Delta$ on $H^2 \cap H^1_0(0,1) \subset L^2(0,1)$.
- **Junk values:** No junk values enter the statement. `LinearPMap` is only evaluated on elements of `A.domain`, and `HasDerivWithinAt` is a genuine differentiability relation rather than the junk-valued `deriv` function. The junk-valued `monotoneResolvent` and `yosidaApprox` appear only in the proof.
- **Definitions:** `IsMonotoneLinear` and `IsMaximalMonotoneLinear` in `AnalysisBase.Spec.Monotone.Linear` exactly match Brezis §7.1 (p. 181).
- **Readability:** Clear and idiomatic statement.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1072 notes, 0 problems` and no warnings for `Hille-Yosida` / `hilleYosida`.
