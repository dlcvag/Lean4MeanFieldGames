# Report: `MFG-PORRETTA-CROSS`

## 1. What was stated and proved

In `lean/MFG/Weak/CrossEstimates.lean` (namespace `MFG.Weak`), with matching proposals and exact
signatures in `docs/proposals/MFG-PORRETTA-CROSS.md`, we stated and proved three of the four results
from D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*
(2016), Chapter 6, §§6.7–6.8 (PDF offset = 0):

1. **`MFG.Weak.porretta_cross_identity`** (`Porretta-Cross-Identity`, Lemma 6.15, p. 68):
   Exact cross identity obtained by testing the chain-rule evolution of $\phi(u) - \phi(u_T)$
   against $\psi(m) - \psi(m_0)$ for smooth spatially $\mathbb{Z}^d$-periodic solutions $(u, m)$ of
   the quadratic viscous MFG system ($\epsilon = 1$, $V = 0$) and arbitrary $C^2$ scalar functions
   $\phi, \psi : \mathbb{R} \to \mathbb{R}$.
2. **`MFG.Weak.porretta_polynomial_cross_estimate`** (`Porretta-Polynomial-Cross-Estimate`,
   Corollary 6.16, p. 68):
   For non-decreasing couplings $F$ that are non-negative on $[0, \infty)$, normalized initial
   densities $m_0 \ge \kappa_0 > 0$ bounded in $C^1$ by $M_1$, and terminal data $u_T \ge 1$
   bounded in $C^2$ by $M_2$, there exists $C > 0$ (independent of $r$ and $(u, m)$) such that for
   every $r \ge 1$ there exists $c_r > 0$ (depending only on $r$ and the ambient data bounds) with
   $$
   \int_0^T \int_{(0,1]^d} m\,F(m)\,u^{r-1}\,dx\,dt
     + \int_0^T \int_{(0,1]^d} u^{r-1}\,|Du|^2\,(m + m_0)\,dx\,dt
     \le C \int_0^T \int_{(0,1]^d} u^{r-1}\,dx\,dt + c_r.
   $$
   The proof establishes the periodic backward parabolic minimum principle $u \ge 1$ on
   $[0, T] \times \mathbb{R}^d$, builds a smooth positive extension $\phi \in C^2(\mathbb{R})$
   agreeing with $z \mapsto z^r$ on $[1, M_u]$ via `ContDiffBump`, applies
   `porretta_reorganized_cross_identity` with $\psi = \mathrm{id}$ (first at $r = 1$ to control
   $\iint |Du|^2 (m + m_0)$ and then at general $r \ge 1$), and absorbs lower-order terms via
   weighted Young inequalities and monotonicity of $F$.
3. **`MFG.Weak.porretta_reorganized_cross_identity`** (`Porretta-Reorganized-Cross-Identity`,
   Lemma 6.20, p. 70):
   Exact reorganized cross identity testing $\phi(u)$ against $\psi(m) - \psi(m_0)$ for arbitrary
   $\phi, \psi \in C^2(\mathbb{R})$, isolating the coercive dissipation terms
   $F(m)\phi'(u)\psi(m)$, $\frac{1}{2}\phi'(u)|Du|^2(\psi(m)+\psi(m_0))$, and
   $\psi''(m)|Dm|^2\phi(u)$.

## 2. What Mathlib or the library already had

- Neither Mathlib nor `lean/` contained any Porretta cross identities or cross estimates (`lean/MFG/`
  had no weak-theory modules yet).
- `AnalysisBase.Domains.TorusModel` already provided the hybrid torus representation (`IsPeriodic`,
  `partialDeriv`, `euclideanCell`, `integrableOn_euclideanCell`, `hasDerivAt_line`, and
  `periodic_cell_integration_by_parts` for `ContDiff ℝ ∞`). Because $\phi, \psi$ are only $C^2$,
  composite quantities such as $\phi(u)$ and $\psi(m)$ are $C^2$ rather than $C^\infty$, so a
  private $C^1$ periodic integration-by-parts helper (`periodic_ibp_c1`) was adapted internally
  from the coordinate Fubini argument on `piCell`.
- `PDEBase.Parabolic.WeakMaximumPrinciple` proves maximum principles on open Euclidean cylinders
  $U \times (0, T]$ with spatial boundary data rather than spatially $\mathbb{Z}^d$-periodic
  backward Hamilton–Jacobi equations, so the short periodic backward minimum principle
  (`periodic_hj_ge_one`) was proved privately inside `CrossEstimates.lean`.

## 3. What is left out and why

- **Corollary 6.21 (p. 71, exponential Porretta cross-estimate)** was left out of
  `CrossEstimates.lean` per the "if time allows" scope and size/dependency constraints:
  1. **Missing upstream prerequisites:** The proof on p. 72 invokes **Corollary 6.19** (the
     Gronwall $L^\infty(0, T; L^r(\mathbb{T}^d))$ bound on $u$, specifically $\sup_t \int u\,dx \le C$,
     which is outside this packet) together with a **parabolic Gagliardo–Nirenberg interpolation
     inequality** on $\mathbb{T}^d \times [0, T]$,
     $\iint |v|^{2 + 4/d} \le C (\sup_t \int |v|^2)^{2/d} \iint |Dv|^2$, applied to
     $v = e^{\lambda u / 2}$, neither of which is in `AnalysisBase` or `PDEBase` yet.
  2. **Source-proof gaps that need careful statement check when formalized later:**
     - Display (6.20) on p. 71 flips the sign in front of $\Delta(m_0^{1+\sigma}) e^{\lambda u}$
       relative to Lemma 6.20 (which has $+$). After integrating by parts once on $\mathbb{T}^d$,
       both signs yield an unsigned gradient product $\pm (1+\sigma)\lambda m_0^\sigma Dm_0 \cdot Du\,e^{\lambda u}$
       bounded identically by Cauchy–Schwarz using $m_0 \ge \kappa_0 > 0$.
     - Display (6.21) on p. 71 bounds $\iint F(m) e^{\lambda u} m$ on the left (with a factor of $m$),
       whereas display (6.22) multiplies $m_0 \le C$ into $\iint F(m) e^{\lambda u} m_0$ as
       $C \iint F(m) e^{\lambda u}$ *without* $m$. Closing that step requires splitting into
       $\{m \ge 2 M_1\}$ (absorbed into $\frac{1}{2}\iint F(m) e^{\lambda u} m^{1+\sigma}$ since
       $m_0 \le \frac{1}{2} m \le \frac{1}{2} m^{1+\sigma}$ when $2M_1 \ge 1$, or $\{m \ge (2M_1)^{1/(1+\sigma)}\}$)
       and $\{m < (2M_1)^{1/(1+\sigma)}\}$ (where $F(m) \le F((2M_1)^{1/(1+\sigma)})$ by
       monotonicity of $F$, reducing to $\iint e^{\lambda u}$ controlled via Gagliardo–Nirenberg),
       completely analogous to the threshold split for $F(m)m_0$ in Corollary 6.16.
     - Similarly, for $\psi(m) = m^{1+\sigma}$ near $m = 0$ with $0 < \sigma < 1$, $\psi$ is not
       $C^2$ at $0$ unless either $m > 0$ strictly (by strong parabolic minimum principle from
       $m_0 \ge \kappa_0 > 0$) or $\psi(m) = (m + \delta)^{1+\sigma}$ is passed to the limit
       $\delta \downarrow 0$.

## 4. New public definitions

- **None.** Following `TASK.md`, no `structure` or new public definitions were introduced; all
  auxiliary lemmas in `lean/MFG/Weak/CrossEstimates.lean` are `private`.

## 5. Fidelity findings and notes

- **Missing `+` sign in Lemma 6.20 (printed p. 70):** In the displayed identity of Lemma 6.20 on
  p. 70, a line break between the second and third terms on the right-hand side omitted the `+`
  sign before $\int_{\mathbb{T}^d} (\psi(m_0) - \psi(m_T))\phi(u_T)\,dx$. Integrating
  $-(\psi(m))_t \phi(u_T)$ over $[0, T]$ gives $+(\psi(m_0) - \psi(m_T))\phi(u_T)$, and our proven
  `porretta_reorganized_cross_identity` has `+`.
- **Unused convexity/monotonicity remarks in Lemmas 6.15 and 6.20:** Although the proof prose on
  pp. 68 and 70 mentions convex increasing $\phi, \psi$, the statements of Lemmas 6.15 and 6.20 only
  assume $\phi, \psi \in C^2(\mathbb{R})$, and both identities hold for all $C^2$ functions without
  convexity, monotonicity, or sign restrictions on $m$.
- **Quantifier order and $u_T$ regularity in Corollary 6.16:** To match Chapter 6's *a priori*
  convention, `∃ C > 0, ∀ r ≥ 1, ∃ c_r > 0` is quantified outside `(u, m, m₀, u_T)`, making explicit
  that $C$ is independent of $r$ and $(u, m)$ while $c_r$ depends only on $r$ and the ambient data
  parameters $(d, T, \kappa_0, M_1, M_2, F)$. Proving Corollary 6.16 via the reorganized identity
  (Lemma 6.20 with $\psi(m) = m$) avoids differentiating $u_T$, so only $\|u_T\|_{L^\infty} \le M_2$
  is needed in the proof, though the full $C^2$ bound hypothesis on $u_T$ is retained in the theorem
  signature for fidelity to Corollary 6.16 as stated in the book.
