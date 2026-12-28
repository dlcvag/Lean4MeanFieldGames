# Fidelity Audit Comparison: `Biconjugate-Greatest-Minorant`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §4.2, Corollary 4.1 (p. 18) and §3.1, Proposition 3.2 (p. 15).
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4, Remark 13 and Exercise 1.8.
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$ and bidual $E^{**}$, and $J : E \to E^{**}$ is the canonical evaluation map $J(x)(p) = \langle p, x \rangle$.
- **Source premises and quantifiers**:
  - Let $f : E \to [-\infty, +\infty]$ be proper ($\forall x,\, f(x) \ne -\infty$ and $\operatorname{dom}(f) \ne \emptyset$) and admit a continuous affine minorant ($\exists p \in E^*,\, \exists c \in \mathbb{R},\, \forall x \in E,\, \langle p, x \rangle - c \le f(x)$).
- **Source conclusion**:
  - The restricted biconjugate $b(x) = f^{**}(Jx)$ belongs to $\Gamma_0(E)$ (it is proper, convex on $\operatorname{dom}(b)$, and lower semicontinuous on $E$), satisfies $b(x) \le f(x)$ for all $x \in E$, and is the greatest minorant of $f$ in $\Gamma_0(E)$: for every $k \in \Gamma_0(E)$ with $k \le f$, we have $k \le b$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Biconjugate-Greatest-Minorant.md`)**:
  States that if a proper function $f$ on a real normed space $E$ has a continuous affine minorant, then its restricted biconjugate $b(x) = f^{**}(Jx)$ belongs to $\Gamma_0$, lies below $f$, and dominates every $\Gamma_0$ minorant of $f$.
- **Challenge (`Challenges/AnalysisBase/Convex/Biconjugation.lean`)**:
  ```lean
  theorem biconjugate_greatest_minorant {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x) :
      let b := fun x => conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)
      IsProper b ∧ ConvexOn ℝ {x | b x < ⊤} (fun x => (b x).toReal) ∧
        LowerSemicontinuous b ∧ (∀ x, b x ≤ f x) ∧
        ∀ k : E → EReal, IsProper k →
          ConvexOn ℝ {x | k x < ⊤} (fun x => (k x).toReal) → LowerSemicontinuous k →
          (∀ x, k x ≤ f x) → ∀ x, k x ≤ b x
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match with Corollary 4.1 and Proposition 3.2 in Ekeland & Temam (Ch. I, pp. 15, 18), and proved in `lean/AnalysisBase/Convex/Biconjugation.lean`.
  - Both `b` and `k` satisfy `IsProper`, so neither takes `⊥`, and `(b x).toReal` / `(k x).toReal` on `{x | b x < ⊤}` / `{x | k x < ⊤}` never evaluate `toReal` at `⊤` or `⊥`.
  - Non-vacuity: $f = 0$ on $E = \mathbb{R}$ is proper and minorized by $0$.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` — `∀ x, f x ≠ ⊥` | `source` | Properness of $f$: never $-\infty$ (Ekeland & Temam Ch. I, Prop. 3.2 and Cor. 4.1). |
| `(hf : IsProper f)` — `∃ x, f x ≠ ⊤` | `source` | Properness of $f$: nonempty effective domain (Ekeland & Temam Ch. I, Prop. 3.2 and Cor. 4.1). |
| `(ha : ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x)` | `source` | Existence of a continuous affine minorant of $f$ (Ekeland & Temam Ch. I, Prop. 3.2 and Cor. 4.1). |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is a conjunction of five properties of $b(x) = f^{**}(Jx)$ depending on `E` and `f`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` and `AnalysisBase.Convex.conjugate` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Proper-Function` and `Fenchel-Conjugate`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `StrongDual`, `NormedSpace.inclusionInDoubleDual`, `EReal`, `EReal.toReal`, `ConvexOn`, `LowerSemicontinuous`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
