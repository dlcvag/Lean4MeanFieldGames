# Fidelity comparison: `Cutoff-Exhaustion`

- **Note:** `vault/AnalysisBase/BoundedVariation/Cutoff-Exhaustion.md`
- **Lean declaration:** `AnalysisBase.BoundedVariation.exists_cutoff_exhaustion` in `Challenges/AnalysisBase/BoundedVariation/CutoffExhaustion.lean` (lines 29–36)
- **Challenge config:** `Challenges/AnalysisBase/BoundedVariation/CutoffExhaustion.json`
- **Source:** Project lemma (`project-lemma`, `plan.md` section 7, decision of 22 November 2026); background `evansgariepy2015` (`literature/books/foundations/EvansGariepy2015.pdf`, Section 5.2, proof of Theorem 5.3, printed p. 200)
- **Fingerprint:** `9554e11f61c6080960ecec3665aad75e264507ea656973228c18c449e9e2bc41`

## Premises reconstructed from the source and setting

From Evans and Gariepy (2015), Section 5.2, step 1 of the proof of Theorem 5.3 (p. 200):

- Let $d \in \mathbb{N}$ and let $\Omega \subseteq \mathbb{R}^d$ be an open set (Euclidean space $\mathbb{R}^d$, `AnalysisBase.BoundedVariation.E d = EuclideanSpace ℝ (Fin d)`).
- Step 1 of Theorem 5.3 constructs an exhaustion of $\Omega$ by precompact open sets and a locally finite smooth partition of unity $\{\zeta_i\} \subset C_c^\infty(\Omega)$ with $0 \le \zeta_i \le 1$ and $\sum_i \zeta_i = 1$ on $\Omega$.
- Taking the partial sums $\chi_n := \sum_{i < n} \zeta_i$ produces a sequence $\{\chi_n\}_{n \in \mathbb{N}} \subset C_c^\infty(\Omega)$ such that $\chi_0 = 0$, $0 \le \chi_n \le \chi_{n+1} \le 1$ everywhere, and for every compact $K \subseteq \Omega$ there exist $N \in \mathbb{N}$ and an open set $W \supseteq K$ such that $\chi_n = 1$ on $W$ for every $n \ge N$. (Conversely, $\zeta_n := \chi_{n+1} - \chi_n$ recovers a locally finite smooth partition of unity on $\Omega$.)

## Lean statement

```lean
theorem exists_cutoff_exhaustion {d : ℕ} {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    ∃ χ : ℕ → E d → ℝ,
      (∀ n, ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ Ω) ∧
      (∀ x, χ 0 x = 0) ∧ (∀ n x, 0 ≤ χ n x) ∧ (∀ n x, χ n x ≤ 1) ∧
      (∀ n x, χ n x ≤ χ (n + 1) x) ∧
      ∀ K : Set (E d), IsCompact K → K ⊆ Ω →
        ∃ N : ℕ, ∃ W : Set (E d), IsOpen W ∧ K ⊆ W ∧ ∀ n ≥ N, ∀ x ∈ W, χ n x = 1 := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{d : ℕ}` | typing | Dimension of Euclidean space $\mathbb{R}^d$ (`AnalysisBase.BoundedVariation.E d := EuclideanSpace ℝ (Fin d)`). |
| `{Ω : Set (E d)}` | typing | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (Evans–Gariepy §5.2, Theorem 5.3, p. 200; `plan.md` section 7, `project-lemma`, decided 22 November 2026). |

## Proof sketch (`project-lemma`, `plan.md` section 7)

- **Degenerate cases:**
  - If $\Omega = \emptyset$, take $\chi_n \equiv 0$: $\operatorname{tsupport}(0) = \emptyset \subseteq \emptyset$, and for any compact $K \subseteq \emptyset$ we have $K = \emptyset$, so $N = 0$ and $W = \emptyset$ work.
  - If $d = 0$ and $\Omega = \mathrm{univ}$, `E 0` is a compact one-point space; take $\chi_0 \equiv 0$ and $\chi_{n+1} \equiv 1$ for all $n$, with $N = 1$ and $W = \mathrm{univ}$.
- **General case ($\Omega \subseteq \mathbb{R}^d$ open):** Since $\Omega$ is a second-countable locally compact smooth manifold, it admits a countable locally finite smooth partition of unity $\{\zeta_i\}_{i \in \mathbb{N}} \subset C_c^\infty(\mathbb{R}^d)$ with $\operatorname{tsupport}(\zeta_i) \subseteq \Omega$, $0 \le \zeta_i \le 1$, and $\sum_{i=0}^\infty \zeta_i(x) = 1$ for all $x \in \Omega$ (and $0$ outside $\Omega$). Define $\chi_n(x) := \sum_{i < n} \zeta_i(x)$. Then $\chi_0 \equiv 0$, each $\chi_n$ is a finite sum of $C_c^\infty(\Omega)$ functions so `ContDiff ℝ ∞ (χ n)`, `HasCompactSupport (χ n)`, and `tsupport (χ n) ⊆ Ω` hold, and nonnegativity of $\zeta_i$ with $\sum_i \zeta_i \le 1$ gives $0 \le \chi_n \le \chi_{n+1} \le 1$ everywhere. Given any compact $K \subseteq \Omega$: by local finiteness of $\{\operatorname{tsupport}(\zeta_i)\}$ on $\Omega$, each $x \in K$ has an open neighborhood $V_x \subseteq \Omega$ and an index $N_x \in \mathbb{N}$ such that $\zeta_i = 0$ on $V_x$ for all $i \ge N_x$, whence $\chi_n = 1$ on $V_x$ for all $n \ge N_x$. By compactness of $K$, finitely many $V_{x_1}, \dots, V_{x_m}$ cover $K$; setting $W := \bigcup_{j=1}^m V_{x_j}$ (open, $K \subseteq W$) and $N := \max_j N_{x_j}$ (or $N = 0$, $W = \emptyset$ if $K = \emptyset$) gives $\chi_n(x) = 1$ for all $n \ge N$ and $x \in W$.

## Project-lemma criteria, witness dependencies, and edge cases

1. **Project-lemma criteria (`plan.md` section 7, 22 November 2026).** The note carries the `project-lemma` tag, its Statement matches the Lean declaration word for word, its Fidelity section transparently explains that this is the cutoff-partial-sum formulation derived from the partition of unity used in Evans–Gariepy Chapter 5 (Theorem 5.3, p. 200), and the theorem is true for every $d \in \mathbb{N}$ and every open $\Omega \subseteq \mathbb{R}^d$ (proved above and verified in Lean).
2. **No compact-support trap or junk values.** Compact support inside $\Omega$ is properly stated as `ContDiff ℝ ∞ (χ n) ∧ HasCompactSupport (χ n) ∧ tsupport (χ n) ⊆ Ω`. No integrals, derivatives, or partial functions with junk defaults appear in the statement.
3. **Witness dependencies.** The sequence `χ : ℕ → E d → ℝ` is introduced before `∀ K`, so `χ` depends only on `(d, Ω)` and is independent of `K`. The threshold `N` and open neighborhood `W` are introduced after `K`, so they depend on `(d, Ω, K)`, matching both Statement and Fidelity.
4. **Non-vacuity.** Satisfied for every $d \in \mathbb{N}$ and every open $\Omega \subseteq \mathbb{R}^d$ (e.g., $\Omega = \emptyset$, $\Omega = B_1(0)$, or $\Omega = \mathbb{R}^d$).
5. **Challenge configuration and mechanical checks.** `AnalysisBase.BoundedVariation.exists_cutoff_exhaustion` is listed in `Challenges/AnalysisBase/BoundedVariation/CutoffExhaustion.json` (line 5) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
