# Fidelity comparison: `Vector-Riesz-Representation`

Rechecked on 11 December 2026; the statement is unchanged.

- **Note:** `vault/AnalysisBase/FunctionalAnalysis/Vector-Riesz-Representation.md`
- **Lean declaration:** `AnalysisBase.FunctionalAnalysis.vector_riesz_representation` in `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.lean` (lines 33–39)
- **Challenge config:** `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.json`
- **Source:** `evansgariepy2015` (`literature/books/foundations/EvansGariepy2015.pdf`, Section 1.8, Theorem 1.38, printed pp. 59–64) — restricted stepping-stone form (`project-lemma`, `plan.md` section 7, decision of 22 November 2026)
- **Fingerprint:** `0fff67ebcbbe2ccc2bf1f8283fbd1f585406a69f430c6b0adfdd3ba914f94748`

## Premises reconstructed from the source

From Evans and Gariepy (2015), Section 1.8, Theorem 1.38 (pp. 59–64):

- **Source theorem (full local form):** Let $L : C_c(\mathbb{R}^n; \mathbb{R}^m) \to \mathbb{R}$ be a linear functional satisfying, for every compact $K \subset \mathbb{R}^n$,
  $$\sup\{L(f) : f \in C_c(\mathbb{R}^n; \mathbb{R}^m),\ |f| \le 1,\ \operatorname{spt}(f) \subseteq K\} < \infty,$$
  where $|\cdot|$ is the Euclidean norm on $\mathbb{R}^m$. Then there exist a Radon measure $\mu$ on $\mathbb{R}^n$ (the variation measure, possibly of infinite total mass) and a $\mu$-measurable function $\sigma : \mathbb{R}^n \to \mathbb{R}^m$ with $|\sigma(x)| = 1$ for $\mu$-a.e. $x$ such that $L(f) = \int_{\mathbb{R}^n} f \cdot \sigma \, d\mu$ for all $f \in C_c(\mathbb{R}^n; \mathbb{R}^m)$.
- **Restricted stepping-stone form (`plan.md` section 7):** Restricting to equal dimensions $m = d$ and a globally bounded functional $L \in (C_b(\mathbb{R}^d; \mathbb{R}^d))^*$ with $\|L\| \le C$ ($C \ge 0$) produces a finite $\mathbb{R}^d$-valued Borel (hence Radon on Polish $\mathbb{R}^d$) vector measure $D$ with Euclidean total variation $|D|(\mathbb{R}^d) \le C$ representing $L$ on compactly supported coordinate fields $f = \varphi e_i$ (and by linearity on all of $C_c(\mathbb{R}^d; \mathbb{R}^d)$).

## Lean statement

```lean
theorem vector_riesz_representation {d : ℕ}
    (L : (𝔼 d →ᵇ 𝔼 d) →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) (hL : ‖L‖ ≤ C) :
    ∃ D : VectorMeasure (𝔼 d) (𝔼 d), D.variation univ ≤ ENNReal.ofReal C ∧
      ∀ (φ : 𝔼 d →ᵇ ℝ) (f : 𝔼 d →ᵇ 𝔼 d) (i : Fin d),
        HasCompactSupport f → (∀ x, f x = φ x • EuclideanSpace.single i 1) →
          (∫ᵛ x, φ x ∂•D) i = L f := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{d : ℕ}` | ruled | Dimension of both domain $\mathbb{R}^d$ and codomain $\mathbb{R}^d$; restricts Evans–Gariepy Theorem 1.38's independent $(n, m)$ to $m = d$, allowed as a stepping-stone / `project-lemma` under `plan.md` section 7 (decided 22 November 2026) and stated explicitly in Statement (`C_b(ℝ^d; ℝ^d)`). |
| `(L : (𝔼 d →ᵇ 𝔼 d) →L[ℝ] ℝ)` | ruled | Globally bounded continuous linear functional on $C_b(\mathbb{R}^d; \mathbb{R}^d)$ (sup norm over Euclidean norm on $\mathbb{R}^d$), restricting Theorem 1.38's locally bounded functional on $C_c(\mathbb{R}^n; \mathbb{R}^m)$; allowed as a stepping-stone / `project-lemma` under `plan.md` section 7 (decided 22 November 2026) and named in Title, Statement, and Fidelity. |
| `{C : ℝ}` | typing | Real constant bounding the operator norm of $L$. |
| `(hC : 0 ≤ C)` | ruled | Nonnegativity of $C$, matching Statement ("for a constant $C \ge 0$") and implied by `hL : ‖L‖ ≤ C` since `0 ≤ ‖L‖`; ensures `ENNReal.ofReal C` is non-clipping (`plan.md` section 7, decided 22 November 2026). |
| `(hL : ‖L‖ ≤ C)` | ruled | Global norm bound replacing the compact-set-dependent local bound $(\star)$ of Evans–Gariepy Theorem 1.38; allowed as a stepping-stone / `project-lemma` under `plan.md` section 7 (decided 22 November 2026) and stated explicitly in Statement and Fidelity. |

## Proof sketch (`project-lemma` / `plan.md` section 7)

- **Case $d = 0$:** `Fin 0` is empty, so $D = 0$ satisfies $|D|(\mathbb{R}^0) = 0 \le \mathrm{ofReal}(C)$ and the coordinate identity holds vacuously.
- **Case $d \ge 1$:** Let $B := \{w \in \mathbb{R}^d : |w|_2 \le 1\}$ be the compact closed Euclidean unit ball. Embed $C_b(\mathbb{R}^d; \mathbb{R}^d)$ isometrically into $C_b(\mathbb{R}^d \times B; \mathbb{R})$ via $\iota(f)(x, w) := \langle f(x), w \rangle$, since $\sup_{w \in B} |\langle f(x), w \rangle| = |f(x)|_2$. On the subspace $\operatorname{im}(\iota) + \mathbb{R}\cdot 1$, define $\widetilde{L}(\iota(f) + t\cdot 1) := L(f) + t C$. If $\iota(f) + t \ge 0$ everywhere, taking $w = 0$ gives $t \ge 0$ and taking $w$ opposite to $f(x)$ gives $\|f\|_\infty \le t$, so $L(f) + t C \ge -\|L\| \|f\|_\infty + t C \ge (C - \|L\|) t \ge 0$. Since $\operatorname{im}(\iota) + \mathbb{R}\cdot 1$ contains the constant function $1$ and hence majorizes $C_b(\mathbb{R}^d \times B; \mathbb{R})$, M. Riesz's positive extension theorem extends $\widetilde{L}$ to a positive linear functional $\Lambda$ on $C_b(\mathbb{R}^d \times B; \mathbb{R})$ with $\Lambda(1) = C$. Restricting $\Lambda$ to $C_c(\mathbb{R}^d \times B; \mathbb{R})$ and applying the scalar Riesz–Markov representation theorem produces a finite Radon measure $\mu$ on $\mathbb{R}^d \times B$ with $\mu(\mathbb{R}^d \times B) \le C$ representing $\Lambda$ on $C_c(\mathbb{R}^d \times B; \mathbb{R})$. Define the Borel vector measure $D(A) := \int_{\pi_1^{-1}(A)} w \, d\mu(x, w)$ on $\mathbb{R}^d$. Since $|w|_2 \le 1$ on $B$, $|D|(A) \le \mu(\pi_1^{-1}(A))$, giving $|D|(\mathbb{R}^d) \le \mu(\mathbb{R}^d \times B) \le C$. For any $\varphi \in C_b(\mathbb{R}^d; \mathbb{R})$ and compactly supported $f = \varphi e_i \in C_b(\mathbb{R}^d; \mathbb{R}^d)$, $\iota(f)(x, w) = \varphi(x) w_i$ has compact support in $\mathbb{R}^d \times B$ (as $B$ is compact), so $L(f) = \Lambda(\iota(f)) = \int \varphi(x) w_i \, d\mu(x, w) = (\int \varphi \, dD)_i$.

## Stepping-stone criteria, witness dependencies, and edge cases

1. **Stepping-stone rules (`plan.md` section 7, 22 November 2026).**
   - *Title / Statement names the restriction:* Title specifies bounded continuous vector fields, and Statement specifies $C_b(\mathbb{R}^d; \mathbb{R}^d)$, the global norm bound $\|L\| \le C$, a finite $\mathbb{R}^d$-valued Borel measure with $|D|(\mathbb{R}^d) \le C$, and representation on compactly supported $f = \varphi e_i$. The note carries the `project-lemma` tag.
   - *Statement is true as written:* Verified in the proof sketch above (including $d = 0$ and integrability of bounded continuous $\varphi$ against finite $D$).
   - *Fidelity section states what the source says and that this note proves less:* Fidelity explicitly contrasts Evans–Gariepy Theorem 1.38 (local compact-set bounds on $C_c(\mathbb{R}^d; \mathbb{R}^m)$, Radon measure of possibly infinite mass) with this restricted globally bounded, finite-mass case.
   - *Minor prose remarks for Fidelity (non-blocking):* (i) Fidelity cites pp. 60–63, whereas Theorem 1.38 is stated on p. 59 and its proof runs pp. 60–64; (ii) Fidelity mentions $C_c(\mathbb{R}^d; \mathbb{R}^m)$ in the book without explicitly noting that Lean restricts $m = d$ (though Statement writes $C_b(\mathbb{R}^d; \mathbb{R}^d)$); (iii) Fidelity says "assumes a single bound $C$ for all compactly supported fields", whereas Lean takes $L$ on all of $C_b(\mathbb{R}^d; \mathbb{R}^d)$ with `‖L‖ ≤ C` (mathematically equivalent via Hahn–Banach extension from $C_c$ to $C_b$).
2. **No junk integrals or clipping.** Since `D.variation univ ≤ ENNReal.ofReal C < ⊤` and `φ : 𝔼 d →ᵇ ℝ` is continuous and bounded, `φ` is always `D.Integrable`, so `∫ᵛ x, φ x ∂•D` never takes its default `0` for non-integrability. Since `hC : 0 ≤ C`, `ENNReal.ofReal C` is exact.
3. **Witness dependencies.** The measure `D : VectorMeasure (𝔼 d) (𝔼 d)` is introduced after `d`, `L`, `C`, `hC`, `hL`, and before `φ`, `f`, `i`, so `D` depends only on `(d, L, C)` and is independent of the test fields `(φ, f, i)`.
4. **Non-vacuity.** Satisfied for every $d \in \mathbb{N}$ by $L = 0, C = 0, D = 0$, and for $d \ge 1$ by point evaluation $L(f) = f(0)_0, C = 1, D = \delta_0 e_0$.
5. **Challenge configuration and mechanical checks.** `AnalysisBase.FunctionalAnalysis.vector_riesz_representation` is listed in `Challenges/AnalysisBase/FunctionalAnalysis/VectorRiesz.json` (line 5) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
