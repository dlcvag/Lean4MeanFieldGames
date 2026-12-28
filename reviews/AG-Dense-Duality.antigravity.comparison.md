# Fidelity comparison: `AG-Dense-Duality`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.dense_duality_optimality` (`MainTheorems.lean:485-501`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the three previously audited targets `dense_duality`, `isMinOn_energyA_iff`, and `dualMaximizer_certificate` verbatim as one conjunction with no change in hypotheses or conclusions.
Rechecked on 11 December 2026; the statement is unchanged. (Updated fingerprint `fb611879bc60532c095bb0cbc7cd613ad73adeeec715454560c05ccd85bb3476`; `git diff f6c1f8bb HEAD` confirms that only unrelated Proposition 5.8 definitions/targets and a finiteness hypothesis on Corollary 5.3 were added to `MainTheorems.lean`, leaving `dense_duality`, `isMinOn_energyA_iff`, `dualMaximizer_certificate`, their dependencies, and the note's statement unchanged, with `coherence: 1171 notes, 0 problems`.)

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Dense-Duality.md`
- **Lean declaration:** `CrowdCollision.dense_duality_optimality` (`MainTheorems.lean:485-501`, proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean` from `dense_duality`, `isMinOn_energyA_iff`, and `dualMaximizer_certificate`)
- **Challenge config:** `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json`
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026` (`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Proposition 5.7, `prop:dense_duality`, lines 1801–1924)
- **Fingerprint:** `fc6d07d406e6db4aaa00f607d97d6df026cecc37bcfac68eddfe18d09862af33`

## Premises reconstructed from the source

From Section 5.5 and Proposition 5.7 (`prop:dense_duality`, lines 1801–1845):

- **Admissible variations and dual fields (lines 1803–1816):**
  - $\mathcal{V}_0 := \{h \in W^{1,1}_0(\Omega) : TD^2 h \in L^1(\Omega; \mathbb{R}^2)\}$, so $\mathcal{A} = \psi_b + \mathcal{V}_0$.
  - $\mathcal{Z} := \{Z \in L^\infty(\Omega; \mathbb{R}^2) : |Z| \le 1 \text{ a.e. in } \Omega,\ \int_\Omega Z \cdot TD^2 h\,dx\,dy = 0 \text{ for every } h \in \mathcal{V}_0\}$.
- **Stated hypotheses of Proposition 5.7 (lines 1823–1824):** Assumptions A2 (`ass:dense_boundary`) and A3 (`ass:dense_lifting`: $\psi_b \in \mathcal{A}$).
- **Conclusions (lines 1825–1845):**
  1. **Dual representation and attainment:** $\min_{\psi \in \mathcal{B}} \mathcal{J}[\psi] = \inf_{\psi \in \mathcal{A}} J[\psi] = \pi^{-1} \max_{Z \in \mathcal{Z}} \int_\Omega Z \cdot TD^2\psi_b\,dx\,dy$, and the dual maximum is attained (the first equality is cited from Theorem 5.6 at line 1895).
  2. **Characterization of minimizers in $\mathcal{A}$ (`eq:weak_EL_certificate`):** A function $\psi \in \mathcal{A}$ minimizes $J$ on $\mathcal{A}$ if and only if there is a field $Z \in \mathcal{Z}$ ($Z \in L^\infty(\Omega; \mathbb{R}^2)$, $|Z| \le 1$ a.e. in $\Omega$, $\int_\Omega Z \cdot TD^2 h = 0$ for every $h \in \mathcal{V}_0$) such that $Z \cdot TD^2\psi = |TD^2\psi|$ a.e. in $\Omega$.
  3. **Universal optimality certificate for dual maximizers:** Every dual maximizer $Z \in \mathcal{Z}$ satisfies $Z \cdot TD^2\psi = |TD^2\psi|$ a.e. in $\Omega$ at every minimizer $\psi \in \mathcal{A}$.

## Lean statements

```lean
theorem dense_duality {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) {g₁ g₂ : ℝ × ℝ → ℝ} (hg : HasTD2Density Ω ψb g₁ g₂) :
    ∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧
      (∀ W₁ W₂, IsDualField Ω W₁ W₂ →
        ∫ p in Ω, (W₁ p * g₁ p + W₂ p * g₂ p) ≤ ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) ∧
      ⨅ ψ ∈ classA Ω ψb, ENNReal.ofReal (energyA Ω ψ) =
        ENNReal.ofReal (π⁻¹ * ∫ p in Ω, (Z₁ p * g₁ p + Z₂ p * g₂ p)) := by
  sorry

theorem isMinOn_energyA_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) (hψ : ψ ∈ classA Ω ψb) {g₁ g₂ : ℝ × ℝ → ℝ}
    (hg : HasTD2Density Ω ψ g₁ g₂) :
    (∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ) ↔
      ∃ Z₁ Z₂, IsDualField Ω Z₁ Z₂ ∧
        ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2) := by
  sorry

theorem dualMaximizer_certificate {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {ψb ψ : ℝ × ℝ → ℝ}
    (hψb : ψb ∈ classA Ω ψb) {gb₁ gb₂ : ℝ × ℝ → ℝ} (hgb : HasTD2Density Ω ψb gb₁ gb₂)
    {Z₁ Z₂ : ℝ × ℝ → ℝ} (hZ : IsDualField Ω Z₁ Z₂)
    (hmax : ∀ W₁ W₂, IsDualField Ω W₁ W₂ →
      ∫ p in Ω, (W₁ p * gb₁ p + W₂ p * gb₂ p) ≤ ∫ p in Ω, (Z₁ p * gb₁ p + Z₂ p * gb₂ p))
    (hψ : ψ ∈ classA Ω ψb) (hmin : ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ)
    {g₁ g₂ : ℝ × ℝ → ℝ} (hg : HasTD2Density Ω ψ g₁ g₂) :
    ∀ᵐ p ∂(volume.restrict Ω), Z₁ p * g₁ p + Z₂ p * g₂ p = √(g₁ p ^ 2 + g₂ p ^ 2) := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `dense_duality`: `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Proposition 5.7, line 1823). |
| `dense_duality`: `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (part of Assumption A2, line 615; remaining geometric hypotheses of A2 are omitted, strictly strengthening the theorem — verified below per `plan.md` section 14). |
| `dense_duality`: `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ (Proposition 5.7, line 1824; `CONVENTIONS.md`). |
| `dense_duality`: `(hψb : ψb ∈ classA Ω ψb)` | source | Assumption A3 (`ass:dense_lifting`, line 726, cited at line 1824): $\psi_b \in \mathcal{A}$. |
| `dense_duality`: `{g₁ g₂ : ℝ × ℝ → ℝ}` | typing | Component functions representing the $L^1$ density of $TD^2\psi_b$. |
| `dense_duality`: `(hg : HasTD2Density Ω ψb g₁ g₂)` | source | Names the $L^1$ density $g = TD^2\psi_b$ appearing in $\int_\Omega Z \cdot TD^2\psi_b$ (Proposition 5.7, line 1828; guaranteed to exist by `hψb` and unique a.e. on open $\Omega$). |
| `isMinOn_energyA_iff`: `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Proposition 5.7, line 1823). |
| `isMinOn_energyA_iff`: `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (part of Assumption A2, line 615; remaining A2 hypotheses omitted, verified below per `plan.md` section 14). |
| `isMinOn_energyA_iff`: `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ (Proposition 5.7, line 1824). |
| `isMinOn_energyA_iff`: `{ψ : ℝ × ℝ → ℝ}` | typing | Competitor $\psi$ in $\mathcal{A}$ (Proposition 5.7, line 1831). |
| `isMinOn_energyA_iff`: `(hψb : ψb ∈ classA Ω ψb)` | source | Assumption A3 (`ass:dense_lifting`, line 1824). |
| `isMinOn_energyA_iff`: `(hψ : ψ ∈ classA Ω ψb)` | source | Stated verbatim in Proposition 5.7 (line 1831): "A function $\psi \in \mathcal{A}$". |
| `isMinOn_energyA_iff`: `{g₁ g₂ : ℝ × ℝ → ℝ}` | typing | Component functions representing the $L^1$ density of $TD^2\psi$. |
| `isMinOn_energyA_iff`: `(hg : HasTD2Density Ω ψ g₁ g₂)` | source | Names the $L^1$ density of $TD^2\psi$ appearing in `eq:weak_EL_certificate` (line 1836; exists by `hψ` and unique a.e. on open $\Omega$). |
| `dualMaximizer_certificate`: `{Ω : Set (ℝ × ℝ)}` | typing | Planar domain $\Omega \subset \mathbb{R}^2$ (Proposition 5.7, line 1823). |
| `dualMaximizer_certificate`: `(hΩ : IsOpen Ω)` | source | $\Omega$ is open (part of Assumption A2, line 615; remaining A2 hypotheses omitted, verified below per `plan.md` section 14). |
| `dualMaximizer_certificate`: `{ψb : ℝ × ℝ → ℝ}` | typing | Boundary lifting $\psi_b$ (Proposition 5.7, line 1824). |
| `dualMaximizer_certificate`: `{ψ : ℝ × ℝ → ℝ}` | typing | Minimizer $\psi$ in $\mathcal{A}$ (Proposition 5.7, lines 1843–1844). |
| `dualMaximizer_certificate`: `(hψb : ψb ∈ classA Ω ψb)` | source | Assumption A3 (`ass:dense_lifting`, line 1824). |
| `dualMaximizer_certificate`: `{gb₁ gb₂ : ℝ × ℝ → ℝ}` | typing | Component functions representing the $L^1$ density of $TD^2\psi_b$. |
| `dualMaximizer_certificate`: `(hgb : HasTD2Density Ω ψb gb₁ gb₂)` | source | Names the $L^1$ density $TD^2\psi_b$ in the dual objective (line 1828). |
| `dualMaximizer_certificate`: `{Z₁ Z₂ : ℝ × ℝ → ℝ}` | typing | Component functions of the dual field $Z = (Z_1, Z_2)$. |
| `dualMaximizer_certificate`: `(hZ : IsDualField Ω Z₁ Z₂)` | source | $Z \in \mathcal{Z}$ (Proposition 5.7, lines 1827 and 1843). |
| `dualMaximizer_certificate`: `(hmax : ∀ W₁ W₂, IsDualField Ω W₁ W₂ → ...)` | source | "$Z$ is a dual maximizer" of $\int_\Omega W \cdot TD^2\psi_b$ over $W \in \mathcal{Z}$ (Proposition 5.7, line 1843). |
| `dualMaximizer_certificate`: `(hψ : ψ ∈ classA Ω ψb)` | source | $\psi \in \mathcal{A}$ (Proposition 5.7, line 1844). |
| `dualMaximizer_certificate`: `(hmin : ∀ χ ∈ classA Ω ψb, energyA Ω ψ ≤ energyA Ω χ)` | source | "$\psi$ is a minimizer in $\mathcal{A}$" (Proposition 5.7, line 1843). |
| `dualMaximizer_certificate`: `{g₁ g₂ : ℝ × ℝ → ℝ}` | typing | Component functions representing the $L^1$ density of $TD^2\psi$. |
| `dualMaximizer_certificate`: `(hg : HasTD2Density Ω ψ g₁ g₂)` | source | Names the $L^1$ density of $TD^2\psi$ appearing in `eq:weak_EL_certificate` (lines 1836 and 1843). |

## Generalization check (`plan.md` section 14)

All three targets drop boundedness, connectedness, simple connectedness, and Lipschitz boundary (the geometric parts of Assumption A2 beyond `IsOpen Ω`) while retaining `hψb : ψb ∈ classA Ω ψb` (Assumption A3). All three generalized statements hold on every open set $\Omega \subseteq \mathbb{R}^2$:

- **Proof sketch on arbitrary open $\Omega \subseteq \mathbb{R}^2$:**
  - *`dense_duality`:* Equip $X := L^1(\Omega; \mathbb{R}^2)$ with the Euclidean $L^1$ norm $\|f\|_X = \int_\Omega \sqrt{f_1^2 + f_2^2}$. Because Lebesgue measure restricted to any open $\Omega \subseteq \mathbb{R}^2$ is $\sigma$-finite, $X^* \cong L^\infty(\Omega; \mathbb{R}^2)$ with dual norm $\|Z\|_{X^*} = \operatorname{ess\,sup}_\Omega \sqrt{Z_1^2 + Z_2^2}$. Setting $M := \overline{\{TD^2 h : h \in \mathcal{V}_0\}} \subset X$ and $g = (g_1, g_2) \in X$, `hψb` gives $\mathcal{A} = \psi_b + \mathcal{V}_0$ (since $W^{1,1}_0(\Omega)$ and $L^1$-`HasTD2Density` are linear subspaces), so $\pi \inf_{\mathcal{A}} J = \inf_{h \in \mathcal{V}_0} \|g + TD^2 h\|_X = \operatorname{dist}_X(g, M)$. By Hahn–Banach on $X / M$ (taking $Z = 0$ if $g \in M$), there exists $Z \in \mathcal{Z}$ with $\int_\Omega Z \cdot g = \operatorname{dist}_X(g, M)$; conversely, for every $W \in \mathcal{Z}$ and $h \in \mathcal{V}_0$, $\int_\Omega W \cdot g = \int_\Omega W \cdot (g + TD^2 h) \le \|g + TD^2 h\|_X$, giving $\int_\Omega W \cdot g \le \operatorname{dist}_X(g, M) = \int_\Omega Z \cdot g$. Note $0 \in \mathcal{Z}$ ensures $\int_\Omega Z \cdot g \ge 0$, so `ENNReal.ofReal` is faithful. On $\Omega = \emptyset$, $Z = 0$ makes all integrals $0$.
  - *`isMinOn_energyA_iff` and `dualMaximizer_certificate`:* For any $\psi \in \mathcal{A}$ with density $g$ and any $Z \in \mathcal{Z}$, $\psi - \psi_b \in \mathcal{V}_0$ gives $\int_\Omega Z \cdot g = \int_\Omega Z \cdot g_b$. Hence for any dual maximizer $Z$ and minimizer $\psi \in \mathcal{A}$, `dense_duality` gives $\int_\Omega (|g| - Z \cdot g) = \pi J[\psi] - \int_\Omega Z \cdot g_b = 0$. Since $|Z| \le 1$ a.e. implies $|g| - Z \cdot g \ge 0$ a.e. (Cauchy–Schwarz) and the integrand is in $L^1(\Omega)$, $Z \cdot g = |g|$ a.e. in $\Omega$, proving `dualMaximizer_certificate` and the `→` direction of `isMinOn_energyA_iff`. Conversely, if $Z \in \mathcal{Z}$ satisfies $Z \cdot g = |g|$ a.e., then for any $\chi \in \mathcal{A}$ with density $g_\chi$, $\chi - \psi \in \mathcal{V}_0$ gives $\int_\Omega |g| = \int_\Omega Z \cdot g = \int_\Omega Z \cdot g_\chi \le \int_\Omega |g_\chi|$, proving `energyA Ω ψ ≤ energyA Ω χ`.

*(Minor note on prose: `AG-Dense-Duality.md` line 35 says "with no A2 or A3", whereas `hψb : ψb ∈ classA Ω ψb` is Assumption A3; only the geometric hypotheses of A2 beyond `IsOpen Ω` are omitted.)*

## Conclusion, definitions, witness dependencies, and edge cases

1. **Exact match to all parts of Proposition 5.7.**
   - `dense_duality` matches the dual attainment and strong duality $\inf_{\mathcal{A}} J = \pi^{-1} \max_{\mathcal{Z}} \int_\Omega Z \cdot TD^2\psi_b$. The additional equality with $\min_{\mathcal{B}} \mathcal{J}$ follows directly from `relaxed_existence` (Theorem 5.4) and `iInf_energyB_eq_iInf_energyA` (Theorem 5.6), matching line 1895 of the paper's proof.
   - `isMinOn_energyA_iff` matches the equivalence between minimizing $J$ on $\mathcal{A}$ and the existence of a dual certificate $Z \in \mathcal{Z}$ satisfying `eq:weak_EL_certificate` with the Euclidean norm `√(g₁ p ^ 2 + g₂ p ^ 2)`.
   - `dualMaximizer_certificate` matches the final sentence of Proposition 5.7 (lines 1843–1844).
2. **No junk integrals or clipping.** For every `W` with `IsDualField Ω W₁ W₂` (`|W| ≤ 1` a.e., a.e. strongly measurable) and every `g` with `HasTD2Density` (`g₁, g₂ ∈ L¹(Ω)`), the product `W₁ * g₁ + W₂ * g₂` is integrable on `Ω`, so the Bochner integral never hits its default `0`. Because `0 ∈ 𝒵`, the maximum $\int_\Omega Z \cdot g$ is nonnegative, so `ENNReal.ofReal` on the RHS of `dense_duality` is faithful. Because `ψ, χ ∈ classA Ω ψb`, `energyA` is evaluated only on its non-junk branch.
3. **Witness dependencies.**
   - In `dense_duality`, the dual maximizer `(Z₁, Z₂)` is introduced after `Ω`, `hΩ`, `ψb`, `hψb`, `g₁`, `g₂`, `hg`, and before `∀ W₁ W₂`, so it depends on `(Ω, ψb)` and is independent of competitors `W`.
   - In `isMinOn_energyA_iff`, `(Z₁, Z₂)` is introduced inside the RHS of `↔` after `Ω`, `ψb`, `ψ`, and `(g₁, g₂)`, matching "there is a field $Z \in \mathcal{Z}$ such that..." for the given minimizer $\psi$.
   - `dualMaximizer_certificate` has no existential witnesses.
4. **Non-vacuity and dependency check.** Concrete instances such as $\Omega = (0,1)^2$, $\psi_b = \psi = 0$, $g = g_b = 0$, $Z = 0$ satisfy all hypotheses of all three theorems. None of the three declarations depend on `TD2WeakStar`.
5. **Challenge configuration and mechanical checks.** `CrowdCollision.dense_duality_optimality` is listed in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.json` with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports `1859 notes, 0 problems` on this branch and no 0-argument `Prop` declarations are involved.
