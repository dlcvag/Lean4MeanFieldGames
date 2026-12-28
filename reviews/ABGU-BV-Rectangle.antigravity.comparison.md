# Fidelity Audit: `ABGU-BV-Rectangle`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Almadeh, Bakaryan, Gomes, and Üçer (2026), `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`:
- Domain: $\Omega = (0, T) \times (0, 1) \subset \mathbb{R}^2$ with $T > 0$.
- Definition `BV_functions` (lines 901–909): $f \in L^1(U)$ belongs to $BV(U)$ if its distributional derivative is represented by an $\mathbb{R}^n$-valued finite Radon measure $Df = (D_1 f, \dots, D_n f)$ in $U$, i.e., $\int_U f \frac{\partial\phi}{\partial x_i}\,dx = -\int_U \phi\,D_i f$ for all $\phi \in C_c^\infty(U)$, $i = 1, \dots, n$.
- Theorem `thm:Gauss--Green-bv` and Definition of Trace (lines 910–927): On a bounded open set $U$ with Lipschitz boundary $\partial U$, there is a unique bounded linear trace $\operatorname{tr} : BV(U) \to L^1(\partial U; \mathcal{H}^{n-1})$ satisfying the Gauss–Green formula
  $$\int_U f \frac{\partial \phi}{\partial x_i}\,dx = -\int_U \phi\,D_i f + \int_{\partial U} (\phi\nu_i)\operatorname{tr} f\,d\mathcal{H}^{n-1}$$
  for all $f \in BV(U)$, $\phi \in C^1(\mathbb{R}^n)$, and $i = 1, \dots, n$.

## 2. Table of binders and fields

`RankingMFPChallenge.IsBVRect` is a `Prop`-valued structure (with generated constructor `RankingMFPChallenge.IsBVRect.mk`) packaging $\varphi \in BV(\Omega)$ together with its derivative measures and four side traces:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(T : ℝ)` | `source` | Time horizon of $\Omega = (0, T) \times (0, 1)$ (paper assumes $T > 0$ in theorems; the definition elaborates for any $T \in \mathbb{R}$, documented in Statement and Fidelity). |
| `(φ : RankingMFPChallenge.SpaceTime → ℝ)` | `source` | Function $\varphi$ on space-time $\mathbb{R} \times \mathbb{R}$. |
| `(μt μx : MeasureTheory.SignedMeasure RankingMFPChallenge.SpaceTime)` | `source` | Finite signed derivative measures $D_t\varphi, D_x\varphi$ (finite Borel signed measures on $\mathbb{R}^2$, hence Radon). |
| `(φ0 φT φL φR : ℝ → ℝ)` | `source` | Four side traces of $\varphi$ on $t = 0$, $t = T$, $x = 0$, $x = 1$. |
| `integrable : IntegrableOn φ (openRect T)` | `source` | $\varphi \in L^1(\Omega)$ from Definition `BV_functions`. |
| `carried_t : ∀ A, MeasurableSet A → Disjoint A (openRect T) → μt A = 0` | `source` | Ensures $\mu_t$ (and both parts of its Jordan decomposition) is carried by $\Omega$. |
| `carried_x : ∀ A, MeasurableSet A → Disjoint A (openRect T) → μx A = 0` | `source` | Ensures $\mu_x$ (and both parts of its Jordan decomposition) is carried by $\Omega$. |
| `integrable_initial : IntegrableOn φ0 (Ioo 0 1)` | `source` | Trace $\varphi(0, \cdot) \in L^1(0, 1)$ from Theorem `thm:Gauss--Green-bv`. |
| `integrable_terminal : IntegrableOn φT (Ioo 0 1)` | `source` | Trace $\varphi(T, \cdot) \in L^1(0, 1)$ from Theorem `thm:Gauss--Green-bv`. |
| `integrable_left : IntegrableOn φL (Ioo 0 T)` | `source` | Trace $\varphi(\cdot, 0) \in L^1(0, T)$ from Theorem `thm:Gauss--Green-bv`. |
| `integrable_right : IntegrableOn φR (Ioo 0 T)` | `source` | Trace $\varphi(\cdot, 1) \in L^1(0, T)$ from Theorem `thm:Gauss--Green-bv`. |
| `green_t : ∀ ζ, ContDiff ℝ 1 ζ → ...` | `ruled` | Gauss–Green formula in time (Theorem `thm:Gauss--Green-bv`, outward normal $\nu_t = +1$ at $t=T$ and $-1$ at $t=0$), adopted as the definition of BV+traces by owner decision on 19 November 2026 (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 7). |
| `green_x : ∀ ζ, ContDiff ℝ 1 ζ → ...` | `ruled` | Gauss–Green formula in space (Theorem `thm:Gauss--Green-bv`, outward normal $\nu_x = +1$ at $x=1$ and $-1$ at $x=0$), adopted as the definition of BV+traces by owner decision on 19 November 2026 (`docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 7). |

## 3. Definition verdicts

- **Body:** PASS. All integrability, measure-carrier, and Gauss–Green conditions are accurately formulated with the right outward-normal signs on $(0, T) \times (0, 1)$. Note that vanishing of a `SignedMeasure` on every measurable set disjoint from $\Omega$ forces both its positive and negative Jordan parts (by intersecting with a Hahn decomposition set) to vanish on $\Omega^c$.
- **Carrier / type:** PASS. `IsBVRect` is a `Prop`-valued predicate on `(T, φ, μt, μx, φ0, φT, φL, φR)` using Mathlib's `SignedMeasure (ℝ × ℝ)` (which is finite by construction) and real-valued functions.
- **Well-definedness independent of representatives:** PASS. Changing $\varphi$ on a Lebesgue-null subset of $\Omega$ (or anywhere outside $\Omega$), or changing $\varphi_0, \varphi_T$ on a null subset of $(0, 1)$ or $\varphi_L, \varphi_R$ on a null subset of $(0, T)$, leaves every integrability condition and every integral in `green_t` and `green_x` unchanged.
- **Characterization vs mere consistency:** PASS (for the paper's setting $T > 0$). By Theorem `thm:Gauss--Green-bv`, every $\varphi \in BV(\Omega)$ with its derivative measures and traces satisfies `IsBVRect`. Conversely, testing `green_t` and `green_x` with $\zeta \in C_c^\infty(\Omega)$ yields the distributional derivative identities $\int_\Omega \varphi \zeta_t = -\int_\Omega \zeta\,d\mu_t$ and $\int_\Omega \varphi \zeta_x = -\int_\Omega \zeta\,d\mu_x$ with finite Borel (hence Radon) measures carried by $\Omega$, so $\varphi \in BV(\Omega)$ with $D_t\varphi = \mu_t$, $D_x\varphi = \mu_x$ uniquely determined, and testing near each side uniquely determines the four traces in $L^1$ up to null sets. The degenerate case $T \le 0$ is explicitly noted in the Statement as outside the paper's theorems.
- **Dependence on arbitrary choices / junk values:** PASS. No `Classical.choose` is used. For $T > 0$, all integrals are genuine: $\varphi$ and the four traces are integrable on their domains, $\mu_t^\pm, \mu_x^\pm$ are finite measures carried by $\Omega \subset \overline{\Omega}$, and $\zeta, \nabla\zeta$ are continuous (hence bounded) on the compact closed rectangle $\overline{\Omega}$.

## 4. Source against note and note against Lean

- The Statement, Fidelity section, and `RankingMFPChallenge.IsBVRect` in `Spec/Definitions.lean` agree completely on every field, sign, domain, and edge case ($T \le 0$).
- `RankingMFPChallenge.IsBVRect.mk` is the generated structure constructor and makes no additional mathematical claim.

## 5. Checks: vacuity, readability, known traps, mechanical warnings

- **Vacuity:** Non-vacuous. For $T > 0$, $\varphi \equiv 1$, $\mu_t = \mu_x = 0$, $\varphi_0 = \varphi_T = \varphi_L = \varphi_R \equiv 1$ satisfies `IsBVRect`.
- **Readability:** Clear, standard mathematical statement.
- **Known traps:** `integralSigned` is applied to continuous $\zeta$ against finite measures carried by the bounded open rectangle $\Omega$, so both Jordan-part integrals are genuine.
- **Mechanical warnings:** `python3 tools/mfg.py coherence` produced no warnings for `ABGU-BV-Rectangle` / `IsBVRect`.
