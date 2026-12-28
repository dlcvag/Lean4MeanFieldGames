# Fidelity comparison: `Vector-Riesz-Test-Fields`

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Vector-Riesz-Test-Fields.md`
- **Lean declaration:** `AnalysisBase.FunctionalAnalysis.vector_riesz_open` in `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean` (lines 55–66)
- **Challenge config:** `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.json`
- **Source:** `evansgariepy2015` (`literature/books/foundations/EvansGariepy2015.pdf`, Section 1.8 Theorem 1.38, pp. 59–64, and Section 5.1 Theorem 5.1 & Remarks (ii)–(iii), pp. 194–197) — project lemma (`project-lemma`, `plan.md` section 7, decision of 22 November 2026)
- **Fingerprint:** `92e08d6ff40c6356ba539e1e6e12531d7fea3d5817822a7fed858e269654d003`

## Premises reconstructed from the source

From Evans and Gariepy (2015), Section 1.8 (Theorem 1.38, pp. 59–64) and Section 5.1 (Theorem 5.1, pp. 194–195, and Remarks (ii)–(iii), p. 197):

- **Source theorems:**
  - Theorem 1.38 represents a locally bounded linear functional on $C_c(\mathbb{R}^n; \mathbb{R}^m)$ by a Radon measure $\mu$ (possibly infinite mass) and unit vector density $\sigma : \mathbb{R}^n \to \mathbb{R}^m$.
  - Theorem 5.1 (pp. 194–195) applies Theorem 1.38 on an open set $U \subseteq \mathbb{R}^n$ to the functional $L(\varphi) = -\int_U f \operatorname{div}\varphi \, dx$ defined on $C_c^1(U; \mathbb{R}^n)$ by extending $L$ to $C_c(U; \mathbb{R}^n)$; in the globally bounded case $f \in BV(U)$ (Remarks (ii)–(iii), p. 197), the representing $\mathbb{R}^n$-valued Radon measure $[Df]$ on $U$ is finite with total variation $\|Df\|(U) = \sup\{L(\varphi) : \varphi \in C_c^1(U; \mathbb{R}^n), |\varphi| \le 1\} < \infty$.
- **Project lemma abstraction:** Abstracting the Riesz step of Theorem 5.1 for globally bounded functionals on an open set $\Omega \subseteq \mathbb{R}^d$, take any subspace $T \subseteq C_b(\mathbb{R}^d; \mathbb{R}^d)$ satisfying $C_c^\infty(\Omega; \mathbb{R}^d) \subseteq T \subseteq C_c(\Omega; \mathbb{R}^d)$ and any continuous linear functional $\Lambda : T \to \mathbb{R}$ for the sup norm (of Euclidean norms). Then there exists a unique finite $\mathbb{R}^d$-valued Borel measure $D$ on $\mathbb{R}^d$ with $|D|(\mathbb{R}^d \setminus \Omega) = 0$ representing $\Lambda$ on $T$, and its total variation equals $\|\Lambda\|$.

## Lean statement

```lean
theorem vector_riesz_open {d : ℕ} {Ω : Set (𝔼 d)} (hΩ : IsOpen Ω)
    (T : Submodule ℝ (𝔼 d →ᵇ 𝔼 d))
    (hTΩ : ∀ f ∈ T, HasCompactSupport (f : 𝔼 d → 𝔼 d) ∧ tsupport (f : 𝔼 d → 𝔼 d) ⊆ Ω)
    (hT : ∀ g : 𝔼 d →ᵇ 𝔼 d, ContDiff ℝ ∞ (g : 𝔼 d → 𝔼 d) → HasCompactSupport (g : 𝔼 d → 𝔼 d) →
      tsupport (g : 𝔼 d → 𝔼 d) ⊆ Ω → g ∈ T)
    (Λ : T →L[ℝ] ℝ) :
    ∃ D : VectorMeasure (𝔼 d) (𝔼 d),
      D.variation univ = ENNReal.ofReal ‖Λ‖ ∧ D.variation Ωᶜ = 0 ∧
      (∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D) i) ∧
      ∀ D' : VectorMeasure (𝔼 d) (𝔼 d), D'.variation univ < ⊤ → D'.variation Ωᶜ = 0 →
        (∀ f : T, Λ f = ∑ i, (∫ᵛ x, (f : 𝔼 d →ᵇ 𝔼 d) x i ∂•D') i) → D' = D := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{d : ℕ}` | ruled | Ambient dimension $d$ of both $\Omega \subseteq \mathbb{R}^d$ and the $\mathbb{R}^d$-valued fields/measures; matches Evans–Gariepy §5.1 ($U \subseteq \mathbb{R}^n$, $\mathbb{R}^n$-valued fields) and restricts Theorem 1.38's $(n, m)$ to $m = d$ (`plan.md` section 7, `project-lemma` / restricted statements, decided 22 November 2026). |
| `{Ω : Set (𝔼 d)}` | typing | Subset $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is open, matching $U \subseteq \mathbb{R}^n$ open in Evans–Gariepy §5.1 (pp. 194–195). |
| `(T : Submodule ℝ (𝔼 d →ᵇ 𝔼 d))` | ruled | Linear subspace of $C_b(\mathbb{R}^d; \mathbb{R}^d)$ carrying the induced sup norm; abstracts Theorem 5.1's $C_c^1(\Omega; \mathbb{R}^d)$ to any intermediate test space (`plan.md` section 7, `project-lemma`, decided 22 November 2026, and `plan.md` section 14). |
| `(hTΩ : ∀ f ∈ T, HasCompactSupport (f : 𝔼 d → 𝔼 d) ∧ tsupport (f : 𝔼 d → 𝔼 d) ⊆ Ω)` | source | Every field in $T$ is compactly supported inside $\Omega$ (properly requiring `tsupport f ⊆ Ω`, matching $C_c(\Omega; \mathbb{R}^d)$). |
| `(hT : ∀ g : 𝔼 d →ᵇ 𝔼 d, ContDiff ℝ ∞ (g : 𝔼 d → 𝔼 d) → HasCompactSupport (g : 𝔼 d → 𝔼 d) → tsupport (g : 𝔼 d → 𝔼 d) ⊆ Ω → g ∈ T)` | ruled | $T$ contains $C_c^\infty(\Omega; \mathbb{R}^d)$, generalizing Theorem 5.1's $C_c^1(\Omega; \mathbb{R}^d)$ while preserving density in $C_c(\Omega; \mathbb{R}^d)$ and uniqueness of $D$ (`plan.md` section 7, `project-lemma`, and `plan.md` section 14). |
| `(Λ : T →L[ℝ] ℝ)` | ruled | Globally bounded real linear functional on $T$ for the sup norm (Euclidean norm on $\mathbb{R}^d$); corresponds to the globally bounded / finite-mass case of Evans–Gariepy §1.8 and §5.1 Remarks (ii)–(iii), p. 197 (`plan.md` section 7, decided 22 November 2026). |

## Proof sketch (`project-lemma` / `plan.md` section 7 and section 14)

- **Degenerate cases ($d = 0$ or $\Omega = \emptyset$):** If $d = 0$, `𝔼 0` is trivial, so $T = \{0\}$, $\Lambda = 0$, $\|\Lambda\| = 0$, and $D = 0$ is the unique vector measure `VectorMeasure (𝔼 0) (𝔼 0)`. If $\Omega = \emptyset$, `hTΩ` forces `tsupport f ⊆ ∅`, hence $T = \{0\}$, $\Lambda = 0$, $\|\Lambda\| = 0$, $D = 0$ works, and any $D'$ with $D'.\text{variation}\,\emptyset^c = D'.\text{variation}\,\text{univ} = 0$ equals $0$.
- **General case ($d \ge 1$, nonempty open $\Omega$):**
  1. *Existence and upper variation bound:* By Hahn–Banach, extend $\Lambda : T \to \mathbb{R}$ to $L : C_b(\mathbb{R}^d; \mathbb{R}^d) \to \mathbb{R}$ with $\|L\| = \|\Lambda\|$. By `vector_riesz_representation` with $C = \|\Lambda\|$, there is a finite Borel vector measure $D_0$ on $\mathbb{R}^d$ with $|D_0|(\mathbb{R}^d) \le \|\Lambda\|$ representing $L$ on compactly supported coordinate fields $\varphi e_i$. Set $D := D_0|_{\Omega}$ (restriction to the open, hence Borel, set $\Omega$). Then $|D|(\Omega^c) = 0$ and $|D|(\mathbb{R}^d) = |D_0|(\Omega) \le |D_0|(\mathbb{R}^d) \le \|\Lambda\| < \infty$. For every $f \in T$, each coordinate $f_i \in C_b(\mathbb{R}^d; \mathbb{R})$ has compact support contained in $\Omega$ (vanishing on $\Omega^c$) and $f = \sum_i f_i e_i$, so $\Lambda(f) = L(f) = \sum_i L(f_i e_i) = \sum_i (\int f_i \, dD_0)_i = \sum_i (\int f_i \, dD)_i$.
  2. *Lower variation bound (`ENNReal.ofReal ‖Λ‖ ≤ D.variation univ`):* Writing $dD = \sigma \, d|D|$ with $|\sigma(x)|_2 = 1$ for $|D|$-a.e. $x$ (Radon–Nikodym for finite $\mathbb{R}^d$-valued measures), for every $f \in T$ we have $|\Lambda(f)| = |\int \langle f, \sigma \rangle \, d|D|| \le \int |f|_2 |\sigma|_2 \, d|D| \le \|f\|_\infty |D|(\mathbb{R}^d)$. Taking the supremum over $\|f\|_\infty \le 1$ gives $\|\Lambda\| \le |D|(\mathbb{R}^d)$, hence $|D|(\mathbb{R}^d) = \|\Lambda\|$.
  3. *Uniqueness:* If $D'$ has $|D'|(\mathbb{R}^d) < \infty$, $|D'|(\Omega^c) = 0$, and represents $\Lambda$ on $T$, then $\mu := D' - D$ has finite variation, $|\mu|(\Omega^c) = 0$, and for every $\varphi \in C_c^\infty(\Omega)$ and every $i \in \operatorname{Fin} d$, $\varphi e_i \in T$ by `hT`, giving $(\int \varphi \, d\mu)_i = \Lambda(\varphi e_i) - \Lambda(\varphi e_i) = 0$, hence $\int \varphi \, d\mu = 0$. By the fundamental lemma for vector measures (`measure_eq_zero_of_test`), $\mu = 0$, so $D' = D$.

## Conclusion, witness dependencies, and edge cases

1. **Exact Statement-to-Lean match and `project-lemma` criteria.**
   - Statement (lines 16–20) matches every hypothesis and conclusion of `vector_riesz_open` verbatim, including $C_c^\infty(\Omega; \mathbb{R}^d) \subseteq T \subseteq C_c(\Omega; \mathbb{R}^d)$, sup norm, finite Borel measure $D$, $|D|(\mathbb{R}^d) = \|\Lambda\|$, $|D|(\Omega^c) = 0$, coordinatewise pairing, and uniqueness among finite measures with no mass outside $\Omega$.
   - Note for Fidelity clarity (non-blocking): Fidelity cites Evans–Gariepy §1.8 and Theorem 5.1 (pp. 194–195), which state locally bounded / possibly infinite-mass forms (and arbitrary codomain $\mathbb{R}^m$ in Theorem 1.38); `vector_riesz_open` states the globally bounded, finite-mass, $m = d$ case (matching the $BV(\Omega)$ case of §5.1 Remarks (ii)–(iii), p. 197), which is stated plainly in the Summary and Statement and marked `project-lemma`.
2. **No junk integrals or clipping.** Both `D` (`D.variation univ = ENNReal.ofReal ‖Λ‖ < ⊤`) and `D'` (`D'.variation univ < ⊤` explicitly assumed) have finite total variation, and every `f : T` is a `BoundedContinuousFunction`, so each coordinate `x ↦ (f : 𝔼 d →ᵇ 𝔼 d) x i` is continuous and bounded, hence always integrable against `D` and `D'`. Since `0 ≤ ‖Λ‖`, `ENNReal.ofReal ‖Λ‖` is exact.
3. **Witness dependencies.** `D` is introduced after all hypotheses and is uniquely determined by `(Ω, T, Λ)` (in fact, by `(Ω, Λ|_{C_c^\infty(Ω; ℝ^d)})`).
4. **Non-vacuity.** Satisfied for every $d \in \mathbb{N}$ and open $\Omega \subseteq \mathbb{R}^d$ by taking $T = \{f \in C_b(\mathbb{R}^d; \mathbb{R}^d) : \operatorname{HasCompactSupport} f \land \operatorname{tsupport} f \subseteq \Omega\}$ and $\Lambda = 0$ (or, for $d \ge 1$ and $x_0 \in \Omega$, $\Lambda(f) = f(x_0)_0$, represented uniquely by $D = \delta_{x_0} e_0$).
5. **Challenge configuration and mechanical checks.** `AnalysisBase.FunctionalAnalysis.vector_riesz_open` is listed in `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.json` (line 7) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
