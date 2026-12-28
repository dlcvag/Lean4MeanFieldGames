# Fidelity comparison: `Vector-Measure-Fundamental-Lemma`

Rechecked on 11 December 2026; the statement is unchanged.

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Vector-Measure-Fundamental-Lemma.md`
- **Lean declaration:** `AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test` in `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean` (lines 43–48)
- **Challenge config:** `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.json`
- **Source:** Project lemma (`project-lemma`, `plan.md` section 7, decision of 22 November 2026); `evansgariepy2015` (`literature/books/foundations/EvansGariepy2015.pdf`, Theorem 5.1, pp. 194–195) cited as background only
- **Fingerprint:** `99042a830623c419e94194a2b748a50ba6c23c25487daddaa55555ac2405d6c8`

## Premises reconstructed from the mathematical setting

As Fidelity states plainly, this is a project lemma not printed as a standalone theorem in Evans and Gariepy (2015):

- Let $d \in \mathbb{N}$ and let $\Omega \subseteq \mathbb{R}^d$ be an open set.
- Let $\mu$ be an $\mathbb{R}^d$-valued Borel vector measure on $\mathbb{R}^d$ with finite total variation $|\mu|(\mathbb{R}^d) < \infty$ and no mass outside $\Omega$ ($|\mu|(\mathbb{R}^d \setminus \Omega) = 0$).
- Assume $\int_{\mathbb{R}^d} \varphi \, d\mu = 0$ for every $\varphi \in C_c^\infty(\Omega)$ (i.e., smooth, compactly supported, with topological support contained in $\Omega$).
- **Conclusion:** $\mu = 0$.

## Lean statement

```lean
theorem measure_eq_zero_of_test {d : ℕ} {Ω : Set (𝔼 d)}
    (hΩ : IsOpen Ω) (μ : VectorMeasure (𝔼 d) (𝔼 d))
    [IsFiniteMeasure μ.variation] (hsupp : μ.variation Ωᶜ = 0)
    (htest : ∀ φ : 𝔼 d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ᵛ x, φ x ∂•μ) = 0) : μ = 0 := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{d : ℕ}` | typing | Dimension of the Euclidean space $\mathbb{R}^d$ (domain and target of $\mu$). |
| `{Ω : Set (𝔼 d)}` | typing | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | ruled | Openness of $\Omega$, needed for smooth compactly supported Urysohn cutoffs inside $\Omega$ (`plan.md` section 7, `project-lemma`, decided 22 November 2026). |
| `(μ : VectorMeasure (𝔼 d) (𝔼 d))` | typing | Borel $\mathbb{R}^d$-valued vector measure on $\mathbb{R}^d$. |
| `[IsFiniteMeasure μ.variation]` | ruled | Finite total variation of $\mu$, ensuring Borel regularity (Radon property on Polish $\mathbb{R}^d$) and integrability of all test functions $\varphi \in C_c^\infty(\Omega)$ (`plan.md` section 7, `project-lemma`, decided 22 November 2026). |
| `(hsupp : μ.variation Ωᶜ = 0)` | ruled | No mass outside $\Omega$, necessary because test functions supported in $\Omega$ do not see mass on $\Omega^c$ (`plan.md` section 7, `project-lemma`, decided 22 November 2026). |
| `(htest : ∀ φ : 𝔼 d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω → (∫ᵛ x, φ x ∂•μ) = 0)` | ruled | Vanishing of $\int \varphi \, d\mu$ on all $\varphi \in C_c^\infty(\Omega)$, properly encoding compact support inside $\Omega$ via `HasCompactSupport φ ∧ tsupport φ ⊆ Ω` (`plan.md` section 7, `project-lemma`, decided 22 November 2026). |

## Proof sketch (`project-lemma`, `plan.md` section 7)

- **Degenerate cases ($d = 0$ or $\Omega = \emptyset$):** If $d = 0$, the codomain `𝔼 0` is a subsingleton so $\mu = 0$ immediately. If $\Omega = \emptyset$, `hsupp` gives `μ.variation univ = 0`, whence $\|\mu(E)\| \le |\mu|(E) = 0$ for every Borel $E$, so $\mu = 0$.
- **Compact subsets $K \subseteq \Omega$:** Since `μ.variation` is a finite Borel measure on the Polish space $\mathbb{R}^d$, it is outer regular (and inner regular by compact sets). Given $\varepsilon > 0$, choose an open set $U$ with $K \subseteq U \subseteq \Omega$ and $|\mu|(U \setminus K) < \varepsilon$. Using a smooth bump function (e.g., mollifying the indicator of a slightly thickened neighborhood of $K$ inside $U$), obtain $\varphi \in C_c^\infty(\mathbb{R}^d)$ satisfying $0 \le \varphi \le 1$, $\varphi = 1$ on $K$, and $\operatorname{tsupport} \varphi \subseteq U \subseteq \Omega$. By `htest`, $\int \varphi \, d\mu = 0$, so $\mu(K) = \int \mathbf{1}_K \, d\mu = \int (\mathbf{1}_K - \varphi) \, d\mu$. Because $|\mathbf{1}_K - \varphi| \le \mathbf{1}_{U \setminus K}$ everywhere, $\|\mu(K)\| \le |\mu|(U \setminus K) < \varepsilon$. Letting $\varepsilon \downarrow 0$ yields $\mu(K) = 0$.
- **Arbitrary Borel sets $E \subseteq \mathbb{R}^d$:** For any Borel $A \subseteq \Omega$ and $\varepsilon > 0$, inner regularity of `μ.variation` yields a compact $K \subseteq A \subseteq \Omega$ with $|\mu|(A \setminus K) < \varepsilon$, so $\|\mu(A)\| = \|\mu(A \setminus K)\| \le |\mu|(A \setminus K) < \varepsilon$, hence $\mu(A) = 0$. For any Borel $E \subseteq \mathbb{R}^d$, splitting $E = (E \cap \Omega) \sqcup (E \cap \Omega^c)$ gives $\mu(E) = \mu(E \cap \Omega) + \mu(E \cap \Omega^c) = 0 + 0 = 0$ (using `hsupp`), so $\mu = 0$.

## Project-lemma criteria, witness dependencies, and edge cases

1. **Project-lemma criteria (`plan.md` section 7, 22 November 2026).** The note carries the `project-lemma` tag, its Fidelity section states plainly that the lemma is not printed in Evans and Gariepy (which is cited as background only), its Statement matches the Lean declaration word for word, and the statement is mathematically true (proved above and verified in Lean).
2. **No junk integrals.** Every $\varphi$ satisfying `ContDiff ℝ ∞ φ` and `HasCompactSupport φ` is continuous and bounded on $\mathbb{R}^d$, and `[IsFiniteMeasure μ.variation]` guarantees `μ.variation univ < ⊤`, so $\varphi$ is always `μ.Integrable` and `∫ᵛ x, φ x ∂•μ` never takes a default `0` for non-integrability.
3. **Witness dependencies.** There are no existential witnesses or constants in the conclusion.
4. **Non-vacuity.** Satisfied for every $d \in \mathbb{N}$ and open $\Omega \subseteq \mathbb{R}^d$ by $\mu = 0$.
5. **Challenge configuration and mechanical checks.** `AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test` is listed in `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.json` (line 6) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
