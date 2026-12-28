# Fidelity Audit Comparison: `Infimal-Convolution`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §3.3 ("Inf-convolution"), Equation (3.9), p. 16, and §2.1, p. 8 (extended-real addition convention).
- **Standing assumptions**:
  - $E$ is a vector space (or additive commutative group), and in $\overline{\mathbb{R}} = [-\infty, +\infty]$ addition uses the upper-addition convention $(+\infty) + (-\infty) = (-\infty) + (+\infty) = +\infty$.
- **Source definition and quantifiers**:
  - Given $f, g : E \to [-\infty, +\infty]$ and $x \in E$, the infimal convolution $(f \mathbin{\square} g)(x) \in [-\infty, +\infty]$ is defined by
    $$
    (f \mathbin{\square} g)(x) = \inf_{y \in E} \bigl( f(y) + g(x - y) \bigr),
    $$
    where any pair $(y, x - y)$ with $f(y) = +\infty$ or $g(x - y) = +\infty$ contributes $+\infty$ to the infimum.

---

## 2. Comparison: Source vs. Note vs. Lean (`Spec`)

- **Vault Note (`vault/AnalysisBase/Convex/Infimal-Convolution.md`)**:
  Defines $(f \mathbin{\square} g)(x) = \inf_{y \in E} (f(y) + g(x - y))$ for $f, g : E \to [-\infty, +\infty]$ with the convention $(+\infty) + (-\infty) = +\infty$.
- **Lean Definition (`lean/AnalysisBase/Spec/Convex/Basic.lean`)**:
  ```lean
  noncomputable def infConvolution {E : Type*} [AddCommGroup E]
      (f g : E → EReal) (x : E) : EReal :=
    ⨅ y, if f y = ⊤ ∨ g (x - y) = ⊤ then ⊤ else f y + g (x - y)
  ```

---

## 3. Five Separate Verdicts for the Definition

1. **Body (`PASS`)**:
   `⨅ y, if f y = ⊤ ∨ g (x - y) = ⊤ then ⊤ else f y + g (x - y)` explicitly enforces Ekeland & Temam's convention $(+\infty) + (-\infty) = +\infty$ (`⊤` whenever either summand is `⊤`, as recorded in `docs/SPEC_CHANGES.md` on 3 November 2026), overriding Mathlib's `EReal` default `⊤ + ⊥ = ⊥`. When neither `f y` nor `g (x - y)` is `⊤`, both lie in $[-\infty, +\infty)$ where `EReal` addition agrees with standard extended-real addition.
2. **Carrier or type (`PASS`)**:
   `E` is an additive commutative group (`[AddCommGroup E]`, generalizing vector spaces since only subtraction `x - y` enters), `f, g : E → EReal` take values in $[-\infty, +\infty]$, `x : E`, and the return type is `EReal`.
3. **Well-definedness independently of representatives (`PASS`)**:
   `infConvolution` is defined on pointwise functions `f, g : E → EReal` and points `x : E`; no equivalence classes or quotient representatives are involved.
4. **Characterizes what the source means (`PASS`)**:
   Exact formalization of Ekeland & Temam's Equation (3.9) with their extended-real addition convention.
5. **Independence from arbitrary choice (`Classical.choose` or junk values) (`PASS`)**:
   `⨅` (`iInf`) on the complete linear order `EReal` is canonical, and the explicit `if f y = ⊤ ∨ g (x - y) = ⊤ then ⊤` guard eliminates `EReal`'s `⊤ + ⊥ = ⊥` convention mismatch.

---

## 4. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient space $E$. |
| `[AddCommGroup E]` | `ruled` | Generalization from a real vector space to an additive commutative group under `plan.md` section 14 (no scalar multiplication or geometry enters `inf_{y ∈ E} (f(y) + g(x - y))`, and the change of variables $z = x - y$ requires only `AddCommGroup E`). |
| `(f : E → EReal)` | `source` | First extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(g : E → EReal)` | `source` | Second extended-real-valued function $g : E \to [-\infty, +\infty]$. |
| `(x : E)` | `source` | Point $x \in E$ at which $(f \mathbin{\square} g)(x)$ is evaluated. |

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this definition.
