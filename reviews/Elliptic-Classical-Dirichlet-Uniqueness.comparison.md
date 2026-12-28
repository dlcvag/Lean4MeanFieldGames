Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## 1. Source premises and quantifiers (reconstructed before reading note or Lean)

- **Evans (2010), *Partial Differential Equations*, 2nd ed., §6.4.1, Remark after Theorem 2 (pp. 346–347), with standing assumptions of §6.1.1 (pp. 312–313) and §6.4 (p. 344):**
  - **Standing context:**
    - Ambient space $\mathbb{R}^n$ ($n \ge 1$); $U \subset \mathbb{R}^n$ is a nonempty, open, bounded set.
    - Nondivergence second-order elliptic operator $Lu = -\sum_{i,j=1}^n a^{ij}(x) u_{x_i x_j} + \sum_{i=1}^n b^i(x) u_{x_i} + c(x) u$, with symmetric principal matrix $a^{ij} = a^{ji}$, continuous and bounded coefficients $a^{ij}, b^i, c$ on $U$ (§6.1.1 $L^\infty(U)$ standing assumption + §6.4 continuity assumption), and uniform ellipticity $\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j \ge \theta |\xi|^2$ for some $\theta > 0$.
  - **Premises and quantifiers:**
    - Assume $c \ge 0$ in $U$. Then there exists at most one classical solution $u \in C^2(U) \cap C(\overline{U})$ of the boundary-value problem $Lu = f$ in $U$, $u = g$ on $\partial U$; equivalently, for any $u_1, u_2 \in C^2(U) \cap C(\overline{U})$ satisfying $Lu_1 = f = Lu_2$ in $U$ and $u_1 = u_2$ on $\partial U$, one has $u_1 = u_2$ throughout $\overline{U}$.
- **Gilbarg & Trudinger (2001), *Elliptic Partial Differential Equations of Second Order*, §3.2, Theorem 3.3 (p. 33):**
  - With opposite operator sign $Lu = a^{ij} D_{ij} u + b^i D_i u + c u$ and $c \le 0$ in bounded $\Omega$, two classical solutions $u_1, u_2 \in C^2(\Omega) \cap C^0(\overline{\Omega})$ with $Lu_1 = Lu_2$ in $\Omega$ and $u_1 = u_2$ on $\partial\Omega$ satisfy $u_1 = u_2$ in $\overline{\Omega}$.

## 2. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{R}^n$. |
| `(hn : 0 < n)` | `standing` | Standing convention $n \ge 1$ in Evans Chapter 6. |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | `source` | Subset $U \subseteq \mathbb{R}^n$. |
| `(hU : IsOpen U)` | `standing` | Standing assumption in Evans §6.1.1 (p. 312) and §6.4 (p. 344) that $U$ is open. |
| `(hUb : Bornology.IsBounded U)` | `standing` | Standing assumption in Evans §6.1.1 (p. 312) and §6.4 (p. 344) that $U$ is bounded. |
| `(hUne : U.Nonempty)` | `standing` | Standing PDE convention that the open region $U$ is nonempty. |
| `{a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}` | `source` | Second-order coefficients $a^{ij}$. |
| `{b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}` | `source` | First-order drift coefficients $b^i$. |
| `{c : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Zeroth-order reaction coefficient $c$. |
| `{f : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Right-hand side datum $f$ of $Lu = f$. |
| `{θ : ℝ}` | `standing` | Uniform ellipticity constant $\theta$ (Evans §6.1.1, p. 313, and §6.4, p. 344). |
| `(hθ : 0 < θ)` | `standing` | Positivity $\theta > 0$ of the ellipticity constant. |
| `(ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)` | `standing` | Continuity of $a^{ij}$ on $U$ (Evans §6.4, p. 344). |
| `(hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)` | `standing` | Continuity of $b^i$ on $U$ (Evans §6.4, p. 344). |
| `(hc_cont : ContinuousOn c U)` | `standing` | Continuity of $c$ on $U$ (Evans §6.4, p. 344). |
| `(ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, abs (a x i j) ≤ A)` | `standing` | Uniform boundedness of $a^{ij}$ on $U$ (Evans §6.1.1 $L^\infty(U)$ standing assumption, equivalent to pointwise boundedness on open $U$ under `ha_cont`). |
| `(hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, abs (b x i) ≤ B)` | `standing` | Uniform boundedness of $b^i$ on $U$ (Evans §6.1.1 $L^\infty(U)$ standing assumption). |
| `(hc_bdd : ∃ C : ℝ, ∀ x ∈ U, abs (c x) ≤ C)` | `standing` | Uniform boundedness of $c$ on $U$ (Evans §6.1.1 $L^\infty(U)$ standing assumption, equivalent to pointwise boundedness on open $U$ under `hc_cont`). |
| `(hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)` | `standing` | Symmetry $a^{ij} = a^{ji}$ on $U$ (Evans §6.1.1, p. 313, and §6.4, p. 344). |
| `(hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)` | `standing` | Uniform ellipticity on $U$ (Evans §6.1.1, p. 313, and §6.4, p. 344). |
| `(hc_nonneg : ∀ x ∈ U, 0 ≤ c x)` | `source` | Sign condition $c \ge 0$ in $U$ in Evans §6.4.1, Theorem 2 / Remark (pp. 346–347). |
| `{u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Two candidate solutions $u_1, u_2 : \mathbb{R}^n \to \mathbb{R}$. |
| `(hu₁ : ContDiffOn ℝ 2 u₁ U)` | `source` | Interior regularity $u_1 \in C^2(U)$. |
| `(hu₂ : ContDiffOn ℝ 2 u₂ U)` | `source` | Interior regularity $u_2 \in C^2(U)$. |
| `(hu₁c : ContinuousOn u₁ (closure U))` | `source` | Continuity up to boundary $u_1 \in C(\overline{U})$. |
| `(hu₂c : ContinuousOn u₂ (closure U))` | `source` | Continuity up to boundary $u_2 \in C(\overline{U})$. |
| `(hsol₁ : ∀ x ∈ U, -(∑ i, ∑ j, ...) + ∑ i, ... + c x * u₁ x = f x)` | `source` | Equation $Lu_1 = f$ in $U$. |
| `(hsol₂ : ∀ x ∈ U, -(∑ i, ∑ j, ...) + ∑ i, ... + c x * u₂ x = f x)` | `source` | Equation $Lu_2 = f$ in $U$. |
| `(hbd : ∀ x ∈ frontier U, u₁ x = u₂ x)` | `source` | Boundary agreement $u_1 = u_2$ on $\partial U$. |
| `(x : EuclideanSpace ℝ (Fin n))` and `x ∈ closure U` | `source` | Arbitrary point $x \in \overline{U}$ where $u_1(x) = u_2(x)$ is concluded. |

No project-defined structures or bundles appear in the statement.

## 3. Source against note and note against Lean

- **Source against note:**
  - The note states uniqueness for the classical Dirichlet problem $Lu = f$ in $U$ with $c \ge 0$, matching Evans §6.4.1 Remark after Theorem 2 (pp. 346–347) and the uniqueness part of Gilbarg–Trudinger Theorem 3.3 (p. 33).
  - Equating $u_1 = u_2$ directly on $\partial U$ avoids introducing a redundant boundary function $g$, and imposing no regularity on $f$ makes the statement slightly more general without extra complexity.
  - The `Fidelity` section accurately documents the comparison with both Evans (2010) and Gilbarg–Trudinger (2001).
- **Note against Lean:**
  - Every quantifier, hypothesis, and operator term in the note matches `PDEBase.Elliptic.classical_dirichlet_uniqueness` one-to-one (`closure U` for $\overline{U}$, `frontier U` for $\partial U$, and coordinate Fréchet derivatives at `EuclideanSpace.single i 1`).
- **Conclusion dependencies:**
  - Universal equality `∀ x ∈ closure U, u₁ x = u₂ x` introduces no existential constants or witnesses.

## 4. Vacuity, junk values, definitions, readability, weak targets, and traps

- **Vacuity:** Non-vacuous; for $n = 1$, $U = (0, 1)$, $a^{11} = 1$, $b^1 = 0$, $c = 0$, $\theta = 1$, $f = 0$, and $u_1(x) = u_2(x) = x_0$, all hypotheses hold.
- **Junk values:**
  - `fderiv ℝ uᵢ x` and `fderiv ℝ (fderiv ℝ uᵢ) x` for $x \in U$ ($i = 1, 2$): guarded by `IsOpen U` and `ContDiffOn ℝ 2 uᵢ U`, so both first and second Fréchet derivatives are genuine at every $x \in U$ and never take their `0` fallback. No integrals, divisions, or suprema appear.
- **Definitions and challenge match:** Uses only standard Mathlib definitions on `EuclideanSpace ℝ (Fin n)`. Signature in `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean` matches `Challenges/PDEBase/Elliptic/WeakMaximumPrinciple.lean` verbatim.
- **Readability, weak targets, and known traps:** Clean classical uniqueness statement on $\overline{U}$; none of the known traps apply.

## 5. Mechanical checks

- `mfg.py coherence`: 0 warnings or problems on `Elliptic-Classical-Dirichlet-Uniqueness` (no zero-argument `Prop` definitions in closure).
