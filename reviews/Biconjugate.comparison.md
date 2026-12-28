# Fidelity Audit Comparison: `Biconjugate`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4, Theorem 1.10 (Fenchel–Moreau, pp. 12–13).
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §4.2, Proposition 4.1 (p. 18).
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$ and bidual $E^{**}$, and $J : E \to E^{**}$ is the canonical evaluation map $J(x)(p) = \langle p, x \rangle$.
- **Source premises and quantifiers**:
  - Let $f : E \to [-\infty, +\infty]$ be proper ($\forall x,\, f(x) \ne -\infty$ and $\operatorname{dom}(f) \ne \emptyset$), convex, and lower semicontinuous on $E$ ($f \in \Gamma_0(E)$), and let $x \in E$.
- **Source conclusion**:
  - $f^{**}(Jx) = \sup_{p \in E^*} (\langle p, x \rangle - f^*(p)) = f(x)$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Biconjugate.md`)**:
  States that for $f \in \Gamma_0$ on a real normed space $E$, $f^{**}(Jx) = f(x)$ for every $x \in E$, without completeness or reflexivity.
- **Challenge (`Challenges/AnalysisBase/Convex/Biconjugation.lean`)**:
  ```lean
  theorem fenchel_moreau {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) (x : E) :
      conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x) = f x
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match with Theorem 1.10 of Brezis (§1.4, p. 12) and Proposition 4.1 of Ekeland & Temam (Ch. I, §4.2, p. 18), and proved in `lean/AnalysisBase/Convex/Biconjugation.lean`.
  - `NormedSpace.inclusionInDoubleDual ℝ E x` is the canonical evaluation functional $p \mapsto p(x)$ in `StrongDual ℝ (StrongDual ℝ E)`, so `conjugate (conjugate f) (NormedSpace.inclusionInDoubleDual ℝ E x)` is $\sup_{p \in E^*} (p(x) - f^*(p))$.
  - Because `hf : IsProper f` ensures $f(y) \ne \bot$ everywhere, on the set `{x | f x < ⊤}` the function $f$ is finite real, so `(f x).toReal` in `hc` never evaluates `toReal` at `⊤` or `⊥`.
  - Non-vacuity: $f = 0$ on $E = \mathbb{R}$ satisfies all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` — `∀ x, f x ≠ ⊥` | `source` | Properness of $f$: never $-\infty$ (Brezis Theorem 1.10; Ekeland & Temam Ch. I, Prop. 4.1). |
| `(hf : IsProper f)` — `∃ x, f x ≠ ⊤` | `source` | Properness of $f$: nonempty effective domain (Brezis Theorem 1.10; Ekeland & Temam Ch. I, Prop. 4.1). |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain. |
| `(hl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$. |
| `(x : E)` | `source` | Point $x \in E$ at which the biconjugate is evaluated. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Conclusion dependencies**:
  - The conclusion is an equality in `EReal` depending on `E`, `f`, and `x`, with no existential witnesses or unspecified constants.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` and `AnalysisBase.Convex.conjugate` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Proper-Function` and `Fenchel-Conjugate`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `NormedSpace.inclusionInDoubleDual`, `EReal`, `EReal.toReal`, `ConvexOn`, `LowerSemicontinuous`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
