Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## 1. Source premises and quantifiers (reconstructed before reading note or Lean)

- **Evans (2010), *Partial Differential Equations*, 2nd ed., §6.4.1, Theorem 1 and Remark (pp. 344–346), with standing assumptions of §6.1.1 (pp. 312–313) and §6.4 (p. 344):**
  - **Standing context:**
    - Ambient space $\mathbb{R}^n$ ($n \ge 1$); $U \subset \mathbb{R}^n$ is a nonempty, open, bounded set.
    - Nondivergence second-order elliptic operator $Lu = -\sum_{i,j=1}^n a^{ij}(x) u_{x_i x_j} + \sum_{i=1}^n b^i(x) u_{x_i} + c(x) u$, with symmetric principal matrix $a^{ij} = a^{ji}$, continuous and bounded coefficients $a^{ij}, b^i, c$ on $U$ (§6.1.1 $L^\infty(U)$ standing assumption + §6.4 continuity assumption), and uniform ellipticity $\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j \ge \theta |\xi|^2$ for some $\theta > 0$.
  - **Premises and quantifiers (Theorem 1 and Remark, $c \equiv 0$):**
    - Assume $u \in C^2(U) \cap C(\overline{U})$ and $c \equiv 0$ in $U$.
    - Subsolution case: if $Lu \le 0$ in $U$, then $\max_{\overline{U}} u = \max_{\partial U} u$.
    - Supersolution case: if $Lu \ge 0$ in $U$, then $\min_{\overline{U}} u = \min_{\partial U} u$.
- **Gilbarg & Trudinger (2001), *Elliptic Partial Differential Equations of Second Order*, §3.1, Theorem 3.1 (pp. 32–33):**
  - On a bounded domain $\Omega \subset \mathbb{R}^n$ with operator $Lu = a^{ij} D_{ij} u + b^i D_i u$ (opposite sign convention to Evans), ellipticity and boundedness of $|b^i|/\lambda$ imply that for $u \in C^2(\Omega) \cap C^0(\overline{\Omega})$ satisfying $Lu \ge 0$ ($\le 0$) in $\Omega$, $\sup_\Omega u = \max_{\partial\Omega} u$ ($\inf_\Omega u = \min_{\partial\Omega} u$).

## 2. Binder and hypothesis classification

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{n : ℕ}` | `source` | Dimension $n$ of $\mathbb{R}^n$. |
| `(hn : 0 < n)` | `standing` | Standing convention $n \ge 1$ in Evans Chapter 6 (necessary so bounded nonempty open $U \subset \mathbb{R}^n$ has nonempty boundary $\partial U$). |
| `{U : Set (EuclideanSpace ℝ (Fin n))}` | `source` | Subset $U \subseteq \mathbb{R}^n$. |
| `(hU : IsOpen U)` | `standing` | Standing assumption in Evans §6.1.1 (p. 312) and §6.4 (p. 344) that $U$ is open. |
| `(hUb : Bornology.IsBounded U)` | `standing` | Standing assumption in Evans §6.1.1 (p. 312) and §6.4 (p. 344) that $U$ is bounded. |
| `(hUne : U.Nonempty)` | `standing` | Standing PDE convention that the open region $U$ is nonempty (needed so $\partial U \ne \emptyset$). |
| `{a : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}` | `source` | Second-order coefficients $a^{ij}$. |
| `{b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ}` | `source` | First-order drift coefficients $b^i$. |
| `{θ : ℝ}` | `standing` | Uniform ellipticity constant $\theta$ (Evans §6.1.1, p. 313, and §6.4, p. 344). |
| `(hθ : 0 < θ)` | `standing` | Positivity $\theta > 0$ of the ellipticity constant. |
| `(ha_cont : ∀ i j, ContinuousOn (fun x => a x i j) U)` | `standing` | Continuity of $a^{ij}$ on $U$ (Evans §6.4, p. 344). |
| `(hb_cont : ∀ i, ContinuousOn (fun x => b x i) U)` | `standing` | Continuity of $b^i$ on $U$ (Evans §6.4, p. 344). |
| `(ha_bdd : ∃ A : ℝ, ∀ x ∈ U, ∀ i j, abs (a x i j) ≤ A)` | `standing` | Uniform boundedness of $a^{ij}$ on $U$ (Evans §6.1.1 $L^\infty(U)$ standing assumption, equivalent to pointwise boundedness on open $U$ under `ha_cont`). |
| `(hb_bdd : ∃ B : ℝ, ∀ x ∈ U, ∀ i, abs (b x i) ≤ B)` | `standing` | Uniform boundedness of $b^i$ on $U$ (Evans §6.1.1 $L^\infty(U)$ standing assumption, used explicitly in Evans's proof on p. 345). |
| `(hsymm : ∀ x ∈ U, ∀ i j, a x i j = a x j i)` | `standing` | Symmetry $a^{ij} = a^{ji}$ on $U$ (Evans §6.1.1, p. 313, and §6.4, p. 344). |
| `(hell : ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)` | `standing` | Uniform ellipticity on $U$ (Evans §6.1.1, p. 313, and §6.4, p. 344; pointwise on open $U$ is equivalent to a.e. under `ha_cont`). |
| `{u : EuclideanSpace ℝ (Fin n) → ℝ}` | `source` | Function $u : \mathbb{R}^n \to \mathbb{R}$. |
| `(hu : ContDiffOn ℝ 2 u U)` | `source` | Interior regularity $u \in C^2(U)$ in Evans §6.4.1, Theorem 1 (p. 344). |
| `(huc : ContinuousOn u (closure U))` | `source` | Continuity up to the boundary $u \in C(\overline{U})$ in Evans §6.4.1, Theorem 1 (p. 344). |
| Subsolution premise `∀ x ∈ U, -(∑ i, ∑ j, ...) + ∑ i, ... ≤ 0` | `source` | Differential inequality $Lu \le 0$ in $U$ ($c \equiv 0$, Evans §6.4.1, Theorem 1). |
| Supersolution premise `∀ x ∈ U, 0 ≤ -(∑ i, ∑ j, ...) + ∑ i, ...` | `source` | Differential inequality $Lu \ge 0$ in $U$ ($c \equiv 0$, Remark after Theorem 1 in Evans §6.4.1, p. 345). |

No project-defined structures or bundles appear in the statement.

## 3. Source against note and note against Lean

- **Source against note:**
  - The note states Evans's §6.4.1 Theorem 1 and its minimum-principle counterpart verbatim in mathematical content, making the standing assumptions ($n \ge 1$, $U$ bounded nonempty open, $a^{ij}, b^i$ continuous and uniformly bounded on $U$, $a^{ij} = a^{ji}$, uniform ellipticity with $\theta > 0$) explicit in the Statement, and giving both boundary-attainment witnesses $y \in \partial U$ and the $\sup$/$\inf$ identities.
  - The `Fidelity` section accurately compares the sign convention, domain connectedness ($U$ need not be connected, $n = 1$ included), and coefficient hypotheses against both Evans (2010) and Gilbarg–Trudinger (2001).
- **Note against Lean:**
  - Every hypothesis in the note's Statement corresponds one-to-one with a Lean hypothesis.
  - Coordinate partial derivatives $\frac{\partial u}{\partial x_i}(x)$ and $\frac{\partial^2 u}{\partial x_i \partial x_j}(x)$ are written as `fderiv ℝ u x (EuclideanSpace.single i 1)` and `fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)`, matching the Euclidean orthonormal basis.
  - `closure U` is $\overline{U}$ and `frontier U` is $\partial U = \overline{U} \setminus U^\circ$.
- **Witness dependencies:**
  - Boundary maximizer/minimizer `y ∈ frontier U` may depend on $U$ and $u$, matching $\max_{\overline{U}} u = \max_{\partial U} u$ and $\min_{\overline{U}} u = \min_{\partial U} u$.

## 4. Vacuity, junk values, definitions, readability, weak targets, and traps

- **Vacuity:** Non-vacuous; for $n = 1$, $U = (0, 1)$, $a^{11} = 1$, $b^1 = 0$, $\theta = 1$, and $u(x) = x_0^2$ (subsolution with $-u'' = -2 \le 0$) or $u(x) = -x_0^2$ (supersolution with $-u'' = 2 \ge 0$), all hypotheses hold.
- **Junk values:**
  - `fderiv ℝ u x` and `fderiv ℝ (fderiv ℝ u) x` for $x \in U$: because `IsOpen U` and `ContDiffOn ℝ 2 u U` hold, `ContDiffAt ℝ 2 u y` holds at every $y \in U$ (and $U \in \mathcal{N}(x)$), so both `u` and `fderiv ℝ u` are genuinely Fréchet differentiable at every $x \in U$; neither `fderiv` ever takes its `0` fallback!
  - `sSup` and `sInf` on `ℝ`: under `0 < n`, `IsOpen U`, `IsBounded U`, and `U.Nonempty`, `closure U` is nonempty and compact, and `frontier U` is ALSO nonempty (since $\mathbb{R}^n$ for $n \ge 1$ is connected and unbounded, so no nonempty bounded open set is clopen) and compact. Under `ContinuousOn u (closure U)`, both `u '' closure U` and `u '' frontier U` are nonempty compact subsets of `ℝ` (hence nonempty, `BddAbove`, and `BddBelow`), so `sSup` and `sInf` are genuine maxima and minima and never return `ℝ`'s `0` junk value!
- **Definitions and challenge match:** Uses only standard Mathlib definitions on `EuclideanSpace ℝ (Fin n)`. Signature in `lean/PDEBase/Elliptic/WeakMaximumPrinciple.lean` matches `Challenges/PDEBase/Elliptic/WeakMaximumPrinciple.lean` verbatim.
- **Readability, weak targets, and known traps:** Clean classical PDE statement on $\mathbb{R}^n$ (`plan.md` §14); proves both subsolution and supersolution cases with attainment and `sSup`/`sInf` identities; none of the known traps apply.

## 5. Mechanical checks

- `mfg.py coherence`: 0 warnings or problems on `Elliptic-Weak-Maximum-Principle` (no zero-argument `Prop` definitions in closure).
