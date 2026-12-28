Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## 1. Source premises and quantifiers (reconstructed before reading note or Lean)

- **Evans (2010), *Partial Differential Equations*, 2nd ed., §6.4.1, Theorem 2 and Remark (pp. 345–347), with standing assumptions of §6.1.1 (pp. 312–313) and §6.4 (p. 344):**
  - **Standing context:**
    - Ambient space $\mathbb{R}^n$ ($n \ge 1$); $U \subset \mathbb{R}^n$ is a nonempty, open, bounded set.
    - Nondivergence second-order elliptic operator $Lu = -\sum_{i,j=1}^n a^{ij}(x) u_{x_i x_j} + \sum_{i=1}^n b^i(x) u_{x_i} + c(x) u$, with symmetric principal matrix $a^{ij} = a^{ji}$, continuous and bounded coefficients $a^{ij}, b^i, c$ on $U$ (§6.1.1 $L^\infty(U)$ standing assumption + §6.4 continuity assumption), and uniform ellipticity $\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j \ge \theta |\xi|^2$ for some $\theta > 0$.
    - Positive and negative parts: $u^+(x) = \max(u(x), 0)$ and $u^-(x) = -\min(u(x), 0) = \max(-u(x), 0)$.
  - **Premises and quantifiers (Theorem 2 and Remark):**
    - Assume $u \in C^2(U) \cap C(\overline{U})$ and $c \ge 0$ in $U$.
    - Subsolution case: if $Lu \le 0$ in $U$, then $\max_{\overline{U}} u \le \max_{\partial U} u^+$.
    - Supersolution case: if $Lu \ge 0$ in $U$, then $\min_{\overline{U}} u \ge -\max_{\partial U} u^-$.
- **Gilbarg & Trudinger (2001), *Elliptic Partial Differential Equations of Second Order*, §3.1, Corollary 3.2 (p. 33):**
  - With opposite operator sign $Lu = a^{ij} D_{ij} u + b^i D_i u + c u$ and $c \le 0$ in bounded $\Omega$, for $u \in C^2(\Omega) \cap C^0(\overline{\Omega})$, $Lu \ge 0$ implies $\sup_\Omega u \le \sup_{\partial\Omega} u^+$ and $Lu \le 0$ implies $\inf_\Omega u \ge \inf_{\partial\Omega} \min(u, 0) = -\sup_{\partial\Omega} \max(-u, 0)$.

## 2. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{R}^n$. |
| `(hn : 0 < n)` | `standing` | Standing convention $n \ge 1$ in Evans Chapter 6 (needed so bounded nonempty open $U \subset \mathbb{R}^n$ has nonempty boundary $\partial U$). |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | `source` | Subset $U \subseteq \mathbb{R}^n$. |
| `(hU : IsOpen U)` | `standing` | Standing assumption in Evans §6.1.1 (p. 312) and §6.4 (p. 344) that $U$ is open. |
| `(hUb : Bornology.IsBounded U)` | `standing` | Standing assumption in Evans §6.1.1 (p. 312) and §6.4 (p. 344) that $U$ is bounded. |
| `(hUne : U.Nonempty)` | `standing` | Standing PDE convention that the open region $U$ is nonempty (needed so $\partial U \ne \emptyset$). |
| `{a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}` | `source` | Second-order coefficients $a^{ij}$. |
| `{b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}` | `source` | First-order drift coefficients $b^i$. |
| `{c : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Zeroth-order reaction coefficient $c$. |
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
| `(hc_nonneg : ∀ x ∈ U, 0 ≤ c x)` | `source` | Sign condition $c \ge 0$ in $U$ in Evans §6.4.1, Theorem 2 (p. 345). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Function $u : \mathbb{R}^n \to \mathbb{R}$. |
| `(hu : ContDiffOn ℝ 2 u U)` | `source` | Interior regularity $u \in C^2(U)$ in Evans §6.4.1, Theorem 2. |
| `(huc : ContinuousOn u (closure U))` | `source` | Continuity up to the boundary $u \in C(\overline{U})$ in Evans §6.4.1, Theorem 2. |
| Subsolution premise `∀ x ∈ U, -(∑ i, ∑ j, ...) + ∑ i, ... + c x * u x ≤ 0` | `source` | Differential inequality $Lu \le 0$ in $U$ (Evans §6.4.1, Theorem 2). |
| Supersolution premise `∀ x ∈ U, 0 ≤ -(∑ i, ∑ j, ...) + ∑ i, ... + c x * u x` | `source` | Differential inequality $Lu \ge 0$ in $U$ (Remark after Theorem 2 in Evans §6.4.1). |

No project-defined structures or bundles appear in the statement.

## 3. Source against note and note against Lean

- **Source against note:**
  - The note faithfully states Evans §6.4.1 Theorem 2 and its supersolution Remark, with $u^+(x) = \max\{u(x), 0\}$ and $u^-(x) = \max\{-u(x), 0\}$, giving both boundary witnesses $y \in \partial U$ ($u(x) \le u^+(y)$ and $-u^-(y) \le u(x)$ for all $x \in \overline{U}$) and the $\sup$/$\inf$ inequalities $\sup_{\overline{U}} u \le \sup_{\partial U} u^+$ and $-\sup_{\partial U} u^- \le \inf_{\overline{U}} u$.
  - The `Fidelity` section accurately explains the sign and $u^-$ conventions relative to both Evans (2010) and Gilbarg–Trudinger (2001, Corollary 3.2), as well as the explicit standing hypotheses.
- **Note against Lean:**
  - Every hypothesis and conclusion in the note matches the Lean declaration exactly (`max (u x) 0` for $u^+(x)$, `max (-u x) 0` for $u^-(x)$, `closure U` for $\overline{U}$, `frontier U` for $\partial U$, and coordinate Fréchet derivatives at `EuclideanSpace.single i 1`).
- **Witness dependencies:**
  - Boundary witness `y ∈ frontier U` in each branch may depend on $U$ and $u$, matching $\max_{\partial U} u^+$ and $-\max_{\partial U} u^-$.

## 4. Vacuity, junk values, definitions, readability, weak targets, and traps

- **Vacuity:** Non-vacuous; for $n = 1$, $U = (0, 1)$, $a^{11} = 1$, $b^1 = 0$, $c = 1 \ge 0$, $\theta = 1$, and $u(x) = e^{x_0}$ (so $-u'' + u = 0$), both the subsolution and supersolution hypotheses hold simultaneously.
- **Junk values:**
  - `fderiv ℝ u x` and `fderiv ℝ (fderiv ℝ u) x` for $x \in U$: guarded by `IsOpen U` and `ContDiffOn ℝ 2 u U`, so both `u` and `fderiv ℝ u` are genuinely Fréchet differentiable at every $x \in U$ (never hitting the `0` fallback).
  - `sSup` and `sInf` on `ℝ`: under `0 < n`, `IsOpen U`, `IsBounded U`, `U.Nonempty`, and `ContinuousOn u (closure U)`, both `closure U` and `frontier U` are nonempty and compact, and the continuous images `u '' closure U`, `(fun x => max (u x) 0) '' frontier U`, and `(fun x => max (-u x) 0) '' frontier U` are nonempty compact subsets of `ℝ` (hence nonempty, `BddAbove`, and `BddBelow`), so `sSup` and `sInf` never evaluate to `ℝ`'s `0` junk value.
- **Definitions and challenge match:** Uses only standard Mathlib definitions on `EuclideanSpace ℝ (Fin n)`. Signature in `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean` matches `Challenges/PDEBase/Elliptic/WeakMaximumPrinciple.lean` verbatim.
- **Readability, weak targets, and known traps:** Clean classical PDE statement; proves both subsolution and supersolution bounds; none of the known traps apply.

## 5. Mechanical checks

- `mfg.py coherence`: 0 warnings or problems on `Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order` (no zero-argument `Prop` definitions in closure).
