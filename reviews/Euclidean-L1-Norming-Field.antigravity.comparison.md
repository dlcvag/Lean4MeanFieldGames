# Fidelity comparison: `Euclidean-L1-Norming-Field`

Rechecked on 11 December 2026; the statement is unchanged.

- **Note:** `vault/AnalysisBase/Lp/Euclidean-L1-Norming-Field.md`
- **Lean declaration:** `AnalysisBase.Lp.exists_norming_field` in `Challenges/AnalysisBase/Lp/NormingField.lean` (lines 30–36)
- **Challenge config:** `Challenges/AnalysisBase/Lp/NormingField.json`
- **Source:** Project lemma (`project-lemma`, `plan.md` section 7, decision of 22 November 2026); background `brezisFunctionalAnalysisSobolev2010` (`literature/books/foundations/Brezis2011.pdf`, Chapter 1 Hahn–Banach and Theorem 4.14, printed p. 99)
- **Fingerprint:** `1bc31b8d45fae9f0d15db40b6f2e07aaf55ce6dbed7809b1a88b28ee626186ed`

## Premises reconstructed from the source and setting

As Fidelity states plainly, this is a project lemma not printed as a standalone theorem in Brezis (2011); Brezis Chapter 1 (Hahn–Banach, Corollaries 1.2–1.4, pp. 3–4) and Theorem 4.14 ($(L^1)^* = L^\infty$ on a $\sigma$-finite measure space, printed p. 99) provide the scalar ingredients:

- Let $(X, \mu)$ be a $\sigma$-finite measure space (matching `plan.md` section 14's default general-measure setting for $L^p$ estimates).
- Equip $L^1(\mu)^2$ with the Euclidean $L^1$ norm $\|f\| := \int \sqrt{f_1^2 + f_2^2}\,d\mu$.
- Let $S \subseteq L^1(\mu)^2$ be a real linear subspace and let $G = (G_1, G_2) \in L^1(\mu)^2$.
- **Conclusion:** There exist measurable functions $Z_1, Z_2 : X \to \mathbb{R}$ with $Z_1^2 + Z_2^2 \le 1$ $\mu$-a.e. such that $\int (Z_1 s_1 + Z_2 s_2)\,d\mu = 0$ for all $s \in S$, and for every $\varepsilon > 0$ there exists $s \in S$ satisfying $\int \sqrt{(G_1 + s_1)^2 + (G_2 + s_2)^2}\,d\mu \le \int (Z_1 G_1 + Z_2 G_2)\,d\mu + \varepsilon$ (so $\int (Z_1 G_1 + Z_2 G_2)\,d\mu$ equals the Euclidean $L^1$ distance from $G$ to $S$).

## Lean statement

```lean
theorem exists_norming_field (S : Submodule ℝ (Lp ℝ 1 μ × Lp ℝ 1 μ)) (G : Lp ℝ 1 μ × Lp ℝ 1 μ) :
    ∃ Z₁ Z₂ : α → ℝ, AEStronglyMeasurable Z₁ μ ∧ AEStronglyMeasurable Z₂ μ ∧
      (∀ᵐ x ∂μ, Z₁ x ^ 2 + Z₂ x ^ 2 ≤ 1) ∧
      (∀ s ∈ S, ∫ x, (Z₁ x * s.1 x + Z₂ x * s.2 x) ∂μ = 0) ∧
      ∀ ε > 0, ∃ s ∈ S, ∫ x, √(((G + s).1 x) ^ 2 + ((G + s).2 x) ^ 2) ∂μ ≤
        ∫ x, (Z₁ x * G.1 x + Z₂ x * G.2 x) ∂μ + ε := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{α : Type*}` | typing | Underlying carrier of the measure space (`plan.md` section 14: general measures for $L^p$ estimates). |
| `[MeasurableSpace α]` | typing | $\sigma$-algebra on $\alpha$. |
| `{μ : Measure α}` | typing | Measure $\mu$ on $\alpha$. |
| `[SigmaFinite μ]` | source | $\sigma$-finiteness of $\mu$, required for $(L^1(\mu))^* = L^\infty(\mu)$ (Brezis, Theorem 4.14, p. 99) and for constructing a strictly positive $w \in L^1(\mu)$ in the Euclidean bound (`plan.md` section 7, `project-lemma`). |
| `(S : Submodule ℝ (Lp ℝ 1 μ × Lp ℝ 1 μ))` | ruled | Real linear subspace $S \subseteq L^1(\mu)^2$ (`plan.md` section 7, `project-lemma`, decided 22 November 2026). |
| `(G : Lp ℝ 1 μ × Lp ℝ 1 μ)` | ruled | Target pair $G = (G_1, G_2) \in L^1(\mu)^2$ whose Euclidean $L^1$ distance to $S$ is realized (`plan.md` section 7, `project-lemma`, decided 22 November 2026). |

## Proof sketch (`project-lemma`, `plan.md` section 7)

Let $V := L^1(\mu) \times L^1(\mu)$ with the sublinear seminorm $p(f) := \int \sqrt{f_1^2 + f_2^2}\,d\mu$ (finite and well-defined on $L^1$ classes since $\sqrt{f_1^2 + f_2^2} \le |f_1| + |f_2|$). Set $d := \inf_{s \in S} p(G + s) \ge 0$. On $S + \mathbb{R} G$, define $\Lambda_0(s + t G) := t d$. This is well defined (if $G \in S$, then $d = 0$, so $t d = 0$ independently of the decomposition) and satisfies $\Lambda_0(s + t G) \le p(s + t G)$ (clear for $t \le 0$ since $d \ge 0 \le p$; for $t > 0$, $t d \le t p(G + t^{-1} s) = p(s + t G)$). By the real Hahn–Banach theorem, $\Lambda_0$ extends to a linear functional $\Lambda : V \to \mathbb{R}$ with $\Lambda(f) \le p(f)$ for all $f \in V$, vanishing on $S$ and satisfying $\Lambda(G) = d$. Since $|\Lambda(u, 0)| \le \|u\|_{L^1}$ and $|\Lambda(0, v)| \le \|v\|_{L^1}$ and $\mu$ is $\sigma$-finite, $(L^1(\mu))^* = L^\infty(\mu)$ (Brezis, Theorem 4.14) gives a.e. strongly measurable bounded functions $Z_1, Z_2 : \alpha \to \mathbb{R}$ with $\Lambda(f_1, f_2) = \int (Z_1 f_1 + Z_2 f_2)\,d\mu$ for all $(f_1, f_2) \in V$. To establish $r := \sqrt{Z_1^2 + Z_2^2} \le 1$ $\mu$-a.e., pick a strictly positive $w \in L^1(\mu)$ (existing by $\sigma$-finiteness) and set $f_i := w \cdot \frac{(r - 1)^+}{r} Z_i$ (zero where $r = 0$). Since $r \in L^\infty(\mu)$, $|f_i| \le w (r - 1)^+ \in L^1(\mu)$, so $(f_1, f_2) \in V$ with $\sqrt{f_1^2 + f_2^2} = w (r - 1)^+$ and $Z_1 f_1 + Z_2 f_2 = w r (r - 1)^+$. Applying $\Lambda(f) \le p(f)$ gives $\int w ((r - 1)^+)^2 \, d\mu \le 0$, forcing $r \le 1$ $\mu$-a.e. since $w > 0$ everywhere. Finally, $\int (Z_1 s_1 + Z_2 s_2)\,d\mu = \Lambda(s) = 0$ for $s \in S$, and since $\int (Z_1 G_1 + Z_2 G_2)\,d\mu = d = \inf_{s \in S} p(G + s)$, for every $\varepsilon > 0$ some $s \in S$ satisfies $p(G + s) \le \int (Z_1 G_1 + Z_2 G_2)\,d\mu + \varepsilon$.

## Project-lemma criteria, witness dependencies, and edge cases

1. **Project-lemma criteria (`plan.md` section 7, 22 November 2026).** The note carries the `project-lemma` tag, its Fidelity section states plainly that the lemma is not printed in Brezis (which is cited for the scalar Theorem 4.14 on p. 99), its Statement matches the Lean declaration cleanly (with `AEStronglyMeasurable` for $L^\infty$ measurability), and the statement is mathematically true (proved above and verified in Lean).
2. **No junk integrals or representative dependence.** Because `Z₁, Z₂` are `AEStronglyMeasurable` with `Z₁^2 + Z₂^2 ≤ 1` $\mu$-a.e., `|Z₁| ≤ 1` and `|Z₂| ≤ 1` $\mu$-a.e. Since `s.1, s.2, G.1, G.2 ∈ Lp ℝ 1 μ`, all integrands `Z₁ * s.1 + Z₂ * s.2`, `Z₁ * G.1 + Z₂ * G.2`, and `√((G+s).1^2 + (G+s).2^2) ≤ |(G+s).1| + |(G+s).2|` are `Integrable` w.r.t. $\mu$, so no Bochner integral ever takes its non-integrable default `0`. All integrals depend only on `μ`-a.e. equivalence classes of `Lp` elements.
3. **Witness dependencies.** `(Z₁, Z₂)` is introduced after `α`, `μ`, `S`, and `G`, and before `∀ s ∈ S` and `∀ ε > 0`, so `(Z₁, Z₂)` depends only on `(α, μ, S, G)` and is independent of `s` and `ε`. Inside the final conjunct, `s ∈ S` may depend on `ε`, matching the infimum distance characterization.
4. **Non-vacuity.** Satisfied for any $\sigma$-finite measure space (e.g., `μ = 0` or Lebesgue measure on `[0, 1]`), $S = \bot$, and any $G \in L^1(\mu)^2$ (e.g., $G = (1, 0)$ on $[0, 1]$ with $Z = (1, 0)$).
5. **Challenge configuration and mechanical checks.** `AnalysisBase.Lp.exists_norming_field` is listed in `Challenges/AnalysisBase/Lp/NormingField.json` (line 5) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
