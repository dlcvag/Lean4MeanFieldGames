# GPV-ELEMENTARY Report

## Source and PDF Offset

- **Source:** D. A. Gomes, E. A. Pimentel, and V. Voskanyan, *Regularity Theory for Mean-Field Game Systems*, SpringerBriefs in Mathematics, 2016 (`literature/books/GomesPimentelVoskanyan2016.pdf`).
- **PDF page offset:** `0` (printed page = PDF page; verified across Chapter 4 pp. 31–49 and Chapter 9 pp. 83–90).

## Stated and Proved

All six target lemmas are stated in `docs/proposals/GPV-ELEMENTARY.md` and proved with identical signatures in `lean/AnalysisBase/Lp/RegularityInequalities.lean` (namespace `AnalysisBase.Lp`), with zero `sorry`, zero custom axioms, and `check_axioms: OK (16 declarations)`:

1. **Lemma 9.2 (p. 84)** — `exists_integral_abs_log_rpow_le` (proposed note: `Log-Density-Lp-Split-Bound`):
   Proves that for any $p > 1$, with $C = p^p > 0$ depending only on $p$, on any measure space $(\alpha, \mu)$ and for any integrable $\mu$-a.e. positive $m$ with $\int m \, d\mu = 1$ and $(\ln(1 / m))^p$ integrable on $\{m \le 1\}$, $|\ln m|^p$ is integrable on $\alpha$ and $\int |\ln m|^p \, d\mu \le C + C \int_{\{m \le 1\}} (\ln(1 / m))^p \, d\mu$.
2. **Lemma 9.3 (p. 84)** — `concaveOn_Ici_log_rpow` and `exists_pos_concaveOn_log_rpow` (proposed note: `ConcaveOn-Log-Rpow`):
   Proves concavity of $z \mapsto (\ln z)^p$ on $[e^{p - 1}, \infty)$ for all $p \ge 1$, and deduces existence of $A = e^{1 - p} \in (0, 1)$ for $p > 1$ such that $z \mapsto (\ln z)^p$ is concave on $\{z \mid z > 1 / A\}$.
3. **Lemma 9.4 (pp. 84–85)** — `exists_setIntegral_log_inv_rpow_le` and `exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le` (proposed note: `Log-Inverse-Density-Sublevel-Lp-Bound`):
   Proves on any probability space $(\alpha, \mu)$ that for an integrable $\mu$-a.e. positive density $m$ of mass $1$ with $1 / m$ integrable and $p > 1$, $(\ln(1 / m))^p$ is integrable on $\{m \le 1\}$ and bounded by $C + C (\ln \int (1 / m) \, d\mu)^p$ (using $1 \le \int (1 / m) \, d\mu$ so $\ln \int (1 / m) \ge 0$), and deduces the polynomial gradient bound $C' + C' D^{2 p (\gamma - 1)}$ under an abstract Lemma 9.1 bound $\ln \int (1 / m) \, d\mu \le K + K D^{2(\gamma - 1)}$ ($K \ge 0, D \ge 0, \gamma > 1$).
4. **Lemma 4.14 (p. 42)** — `integral_rpow_mul_le_rpow_mul_rpow_of_kappa` and `integral_rpow_mul_le_of_sobolev_bound` (proposed note: `Density-Power-Lq-Holder-Interpolation`):
   Proves on any measure space $(\alpha, \mu)$, for $d > 2$, $\theta > 1$, $\beta > 0$, $1 < q < \frac{d}{d - 2}$, $s = \frac{2d}{d - 2}$, and $\kappa = \frac{d + 2q - dq}{q((\theta - 1)d + 2)}$, both the pure Hölder interpolation step (eq. (4.24)) and its combination with an abstract $2^*$ Sobolev bound $(\int m^{s \theta \beta / 2})^{2 / s} \le C_S (1 + G)$ via $(1 + G)^{1 - \kappa} \le 1 + G^{1 - \kappa}$ (eq. (4.25)).
5. **Lemma 4.18 (p. 44)** — `integral_rpow_mul_le_rpow_mul_rpow_iterated` (proposed note: `Density-Power-Iterated-Holder-Interpolation`):
   Proves on any measure space $(\alpha, \mu)$, for $d > 2$, $\theta > 1$, $\beta > 0$, $s = \frac{2d}{d - 2}$, and $\kappa = \frac{2}{d(\theta - 1) + 2}$, integrability of $m^{\theta \beta}$ and $\int m^{\theta \beta} \, d\mu \le (\int m^\beta \, d\mu)^{\theta \kappa} (\int m^{s \theta \beta / 2} \, d\mu)^{2(1 - \kappa) / s}$.
6. **Lemma 4.24 (p. 47)** — `integral_mul_rpow_le_rpow_mul_rpow` and `integral_mul_rpow_le_add_integral` (proposed note: `Weighted-Ratio-Density-Lp-Bound`):
   Proves on any measure space $(\alpha, \mu)$, for $p > 1$, $r > 1$, $q = \frac{p r}{r + p - 1}$, $\mu$-a.e. positive $m$, and $\mu$-a.e. non-negative $\theta$ with $\theta^p m$ and $m^r$ integrable, integrability of $(\theta m)^q$ together with both the weighted Hölder bound and the weighted Young bound $\int (\theta m)^q \, d\mu \le \int \theta^p m \, d\mu + \int m^r \, d\mu$.

## What Mathlib or the Library Already Had

 None of the six assembled lemmas existed in Mathlib or `lean/`. Their proofs rest on existing Mathlib primitives:
- `Real.log_le_rpow_div` for sublinear growth of $\ln z$ on $[1, \infty)$ (Lemmas 9.2 and 9.4),
- `concaveOn_of_hasDerivWithinAt2_nonpos` for second-derivative concavity on $[e^{p - 1}, \infty)$ (Lemma 9.3),
- `ConcaveOn.le_map_integral` for Jensen's inequality on a probability space (Lemma 9.4),
- `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `Real.rpow_add_le_add_rpow`, and `Real.geom_mean_le_arith_mean2_weighted` for Hölder/Young interpolation (Lemmas 4.14, 4.18, and 4.24).

## Findings and Implicit Source Hypotheses Made Explicit

1. **Lemma 9.3 (implicit $p > 1$):** The printed statement of Lemma 9.3 omits the range of $p$ (inherited from Lemma 9.2). For $p < 0$ it is false: at $p = -1$, $\frac{d^2}{dz^2}((\ln z)^{-1}) = \frac{2 + \ln z}{z^2 (\ln z)^3} > 0$ for every $z > 1$, so $(\ln z)^{-1}$ is strictly convex on $(1, \infty)$ and concave on no ray $(1 / A, \infty)$.
2. **Lemma 9.4 proof detail (pp. 84–85):** In the book's proof of Lemma 9.4, the auxiliary function $1 + (\frac{1}{m} - 1)\chi_{m \le A}$ equals $1 < \frac{1}{A} = e^{p - 1}$ on $\{m > A\}$ when $p > 1$, which lies outside the concavity ray of Lemma 9.3. Replacing it by $\max(1 / m, 1 / A)$ keeps values in $[1 / A, \infty)$ everywhere and yields the claimed inequality directly.
3. **Lemma 4.24 (implicit $p > 1$ and $\theta \ge 0$, p. 47):**
   - Without $p > 1$ (standing assumption (4.36) of Section 4.5, omitted from Lemma 4.24's printed statement): taking $r = 2 > 1$ and $p = -2$ gives $q = \frac{-4}{-1} = 4 > 1$, satisfying both printed conditions (4.38) and (4.39), yet for $m \equiv 1$ and $\theta \equiv M > 0$ on $\mathbb{T}^d$, $\int (\theta m)^4 = M^4 \to \infty$ while $C \int \theta^{-2} m + C \int m^2 = C M^{-2} + C \to C$.
   - Without $\theta \ge 0$ $\mu$-a.e.: even for integer exponents $p = 3 > 1$, $r = 4 > 1$, $q = 2 > 1$, taking $m \equiv 1$ and $\theta \equiv -M < 0$ gives $\int (\theta m)^2 = M^2 > 0$ while $C \int \theta^3 m + C \int m^4 = -C M^3 + C < 0$ for large $M$.

## Left Out

Nothing from the task was abandoned. The two external results cited inside Lemmas 9.4 and 4.14 in the book — Lemma 9.1 (logarithmic MFG PDE differential inequality, `MFG/TimeDependentExistence`) and Proposition 4.10 (sub-quadratic power Sobolev inequality on $\mathbb{T}^d$, `AnalysisBase/Sobolev`) — are outside `AnalysisBase.Lp` and not part of this task; their outputs are factored cleanly as hypotheses in `exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le` and `integral_rpow_mul_le_of_sobolev_bound`.

## New Definitions

None.

## Uncertainties

- Whether the vault note for Lemma 4.14 should eventually record only the pure Hölder interpolation `integral_rpow_mul_le_rpow_mul_rpow_of_kappa` in `AnalysisBase/Lp` (with the torus Sobolev specialization placed in `Sobolev` or `PDEBase/FokkerPlanck` once Proposition 4.10 is proved) or `integral_rpow_mul_le_of_sobolev_bound`; both are proved in `RegularityInequalities.lean` and documented in `docs/proposals/GPV-ELEMENTARY.md`.
- Likewise, for Lemma 9.4 both the self-contained probability-space Jensen bound `exists_setIntegral_log_inv_rpow_le` and its Lemma 9.1 corollary `exists_setIntegral_log_inv_rpow_le_of_log_integral_inv_le` are proved so downstream MFG chapters can use whichever interface is most convenient.
