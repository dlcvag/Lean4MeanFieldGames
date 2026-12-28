# Fidelity Audit Comparison: `Affine-Minorant-Exists`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Sources**:
  - Brezis (`brezisFunctionalAnalysisSobolev2010`), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, §1.4, Lemma 1.1 (pp. 12–13).
  - Ekeland & Temam (`Ekeland`), *Convex Analysis and Variational Problems*, Chapter I, §3.1, Proposition 3.1 (pp. 14–15).
- **Standing assumptions**:
  - $E$ is a real normed vector space with continuous dual $E^*$.
- **Source premises and quantifiers**:
  - Let $f : E \to [-\infty, +\infty]$ be proper ($\forall x,\, f(x) \ne -\infty$ and $\operatorname{dom}(f) \ne \emptyset$), convex, and lower semicontinuous on $E$ ($f \in \Gamma_0(E)$).
- **Source conclusion**:
  - $f$ is bounded from below by a continuous affine function: there exist $p \in E^*$ and $c \in \mathbb{R}$ such that $\langle p, x \rangle - c \le f(x)$ for all $x \in E$.

---

## 2. Comparison: Source vs. Note vs. Lean (`Challenges` / `lean`)

- **Vault Note (`vault/AnalysisBase/Convex/Affine-Minorant-Exists.md`)**:
  States that every $f \in \Gamma_0$ (proper, convex on $\operatorname{dom}(f)$, and lower semicontinuous) on a real normed space has a continuous real affine minorant.
- **Challenge (`Challenges/AnalysisBase/Convex/Biconjugation.lean`)**:
  ```lean
  theorem exists_affine_minorant {E : Type*}
      [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → EReal) (hf : IsProper f)
      (hc : ConvexOn ℝ {x | f x < ⊤} (fun x => (f x).toReal))
      (hl : LowerSemicontinuous f) :
      ∃ p : StrongDual ℝ E, ∃ c : ℝ, ∀ x, ((p x - c : ℝ) : EReal) ≤ f x
  ```
- **Mathematical Fidelity & Edge Cases**:
  - Exact match with Lemma 1.1 in Brezis (§1.4, p. 12) and the first step of Proposition 3.1 in Ekeland & Temam (Ch. I, §3.1, p. 14), while the full supremum representation and Fenchel–Moreau theorem are stated right alongside it in `Challenges/AnalysisBase/Convex/Biconjugation.lean` (`affine_minorant_representation` and `fenchel_moreau`).
  - Because `hf : IsProper f` ensures $f(x) \ne \bot$ for all $x \in E$, the set `{x | f x < ⊤}` consists solely of points where $f(x)$ is finite real, so `(f x).toReal` in `hc` never evaluates `toReal` at `⊤` or `⊥`.
  - Non-vacuity: $f = 0$ on $E = \mathbb{R}$ satisfies all hypotheses.

---

## 3. Binder and Hypothesis Classification

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{E : Type*}` | `source` | Ambient real normed space $E$. |
| `[NormedAddCommGroup E]` | `standing` | Normed additive group structure on $E$. |
| `[NormedSpace ℝ E]` | `standing` | Real normed vector space structure on $E$. |
| `(f : E → EReal)` | `source` | Extended-real-valued function $f : E \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` — `∀ x, f x ≠ ⊥` | `source` | Properness of $f$: never $-\infty$ (Brezis §1.4, Lemma 1.1; Ekeland & Temam Ch. I, Prop. 3.1). |
| `(hf : IsProper f)` — `∃ x, f x ≠ ⊤` | `source` | Properness of $f$: nonempty effective domain (Brezis §1.4, Lemma 1.1; Ekeland & Temam Ch. I, Prop. 3.1). |
| `(hc : ConvexOn ℝ (setOf fun x => f x < ⊤) (fun x => (f x).toReal))` | `source` | Convexity of $f$ on its effective domain. |
| `(hl : LowerSemicontinuous f)` | `source` | Lower semicontinuity of $f$. |

---

## 4. Conclusion Dependencies and Definition Closure Check

- **Witness dependencies**:
  - The existential witnesses `p : StrongDual ℝ E` and `c : ℝ` depend on `E` and `f` (and `hf`, `hc`, `hl`), matching the source.
- **Definitions in closure**:
  - `AnalysisBase.Convex.IsProper` (in `lean/AnalysisBase/Spec/Convex/Basic.lean`), audited in `Proper-Function`.
  - Mathlib definitions: `NormedAddCommGroup`, `NormedSpace`, `StrongDual`, `EReal`, `EReal.toReal`, `ConvexOn`, `LowerSemicontinuous`.

---

## 5. Mechanical Checks (`mfg.py coherence`)

- `python3 tools/mfg.py coherence` reports `coherence: 244 notes, 0 problems` with no warnings for this statement.
