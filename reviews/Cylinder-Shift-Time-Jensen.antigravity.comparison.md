Verdict: PASS

# Audit Comparison: Cylinder-Shift-Time-Jensen

- **Note:** `vault/AnalysisBase/Domains/Cylinder-Shift-Time-Jensen.md`
- **Lean declarations:** `AnalysisBase.Domains.measurePreserving_cylinderShift`, `AnalysisBase.Domains.memLp_cylinderShift`, `AnalysisBase.Domains.integrable_cylinderShift`, `AnalysisBase.Domains.aestronglyMeasurable_cylinderShift`, `AnalysisBase.Domains.integral_cylinderShift_le`, `AnalysisBase.Domains.integral_cylinderMeasure_sub_le`, `AnalysisBase.Domains.integral_cylinderMeasure_eq_sub_of_ae_zero`, `AnalysisBase.Domains.ae_ae_time_of_ae_cylinder`, `AnalysisBase.Domains.rpow_setIntegral_Ioo_le`, `AnalysisBase.Domains.rnDeriv_map_spaceShift`, `AnalysisBase.Domains.singularPart_map_spaceShift_nonneg`
- **Challenge:** `Challenges.AnalysisBase.Domains.CylinderShiftJensen` (`Challenges/AnalysisBase/Domains/CylinderShiftJensen.lean`), using `AnalysisBase.Sobolev.Cylinder.cylinderMeasure` (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean:30-31`)
- **Fingerprint:** `4b4a20348b2ad0a60eca7a853e73d11073ebf3e73ea26266928d78177f7be46e`
- **Source:** Project lemma (`project-lemma` tag in front matter, `sources: []`). No printed source states these results in this form (`plan.md` section 7, 22 November 2026 ruling).

## Source Reconstruction

The note carries the `project-lemma` tag in its front matter and `sources: []`, and its Fidelity section states plainly that no printed source states these results in this form: they are standard measure-theoretic lemmas on the open space-time cylinder $(0, T) \times \mathbb{T}^d$ adapted from an earlier formalization in this project (`plan.md` section 7, 22 November 2026 ruling).

## Proof Sketch (`project-lemma` verification across all 7 items)

1. **`measurePreserving_cylinderShift`:** For $s \ge 0$, translation $t \mapsto t + s$ is a Borel measurable equivalence of $\mathbb{R}$ mapping Lebesgue measure restricted to $(0, T - s)$ onto Lebesgue measure restricted to $(s, T)$, which equals $(\mathrm{volume}|_{(0, T)})|_{\{t > s\}}$ (if $T \le s$, $(0, T - s)$ and $(0, T) \cap (s, \infty)$ are both empty so both measures are $0$). Translation $x \mapsto x + y$ preserves the Haar probability measure `torusMeasure d` on `UnitAddTorus (Fin d)`. The product map $\sigma(t, x) = (t + s, x + y)$ therefore preserves the product measure from `cylinderMeasure d (T - s)` to `(cylinderMeasure d T).restrict {z | s < z.1}`.
2. **`memLp_cylinderShift`, `integrable_cylinderShift`, `aestronglyMeasurable_cylinderShift`:** Since `(cylinderMeasure d T).restrict {z | s < z.1} ≤ cylinderMeasure d T`, any function in $L^p(\mu_T; F)$ ($0 \le p \le \infty$), or $\mu_T$-integrable, or $\mu_T$-a.e. strongly measurable retains that property under the restricted measure, and pulling back along the measure-preserving map $\sigma$ carries those properties to $\mu_{T-s}$.
3. **`integral_cylinderShift_le`, `integral_cylinderMeasure_sub_le`:** For $\mu_T$-integrable $f \ge 0$ $\mu_T$-a.e., item 1 gives $\int f \circ \sigma\,d\mu_{T-s} = \int_{\{z.1 > s\}} f\,d\mu_T \le \int f\,d\mu_T$. Likewise $(0, T - s) \subseteq (0, T)$ implies $\mu_{T-s} \le \mu_T$, so $\int f\,d\mu_{T-s} \le \int f\,d\mu_T$ (if $T \le s$, $\mu_{T-s} = 0$ and both left-hand sides are $0 \le \int f\,d\mu_T$).
4. **`integral_cylinderMeasure_eq_sub_of_ae_zero`:** Splitting the integral under $\mu_T$ along $\{z.1 < T - s\}$ and $\{T - s \le z.1\}$, the second piece vanishes because $F = 0$ $\mu_T$-a.e. there, and $(0, T) \cap (-\infty, T - s) = (0, T - s)$, leaving $\int F\,d\mu_T = \int F\,d\mu_{T-s}$. (If $T \le s$, $T - s \le 0 < z.1$ $\mu_T$-a.e., so $F = 0$ $\mu_T$-a.e. and both integrals are $0$.)
5. **`ae_ae_time_of_ae_cylinder`:** Both `volume.restrict (Ioo 0 T)` and `torusMeasure d` are $\sigma$-finite (indeed finite) measures. Applying Fubini for null sets (`Measure.ae_ae_of_ae_prod` after swapping factors) converts `∀ᵐ z ∂cylinderMeasure d T, P z` into `∀ᵐ x ∂torusMeasure d, ∀ᵐ r ∂(volume.restrict (Ioo 0 T)), P (r, x)`.
6. **`rpow_setIntegral_Ioo_le` (Jensen in time):** On the finite measure space $\lambda = \mathrm{volume}|_{(0, T)}$ of total mass $T > 0$, $0 \le f(r) \le 1 + f(r)^p$ a.e. together with `hfm` (`AEStronglyMeasurable`) and `hfi` (`Integrable (f^p)`) implies $f \in L^1(\lambda)$ and $f \in L^p(\lambda)$. Since $1 < p$, setting $q = p / (p - 1)$ gives $1/p + 1/q = 1$. By Hölder's inequality applied to $f \cdot 1$ on $(0, T)$,
   $$\int_0^T f \le \Bigl(\int_0^T f^p\Bigr)^{1/p} \Bigl(\int_0^T 1^q\Bigr)^{1/q} = \Bigl(\int_0^T f^p\Bigr)^{1/p} T^{(p-1)/p},$$
   and raising both nonnegative sides to the $p$-th power yields $\bigl(\int_0^T f\bigr)^p \le T^{p-1} \int_0^T f^p$.
7. **`rnDeriv_map_spaceShift`, `singularPart_map_spaceShift_nonneg`:** The map $e(t, x) = (t, x - y)$ is a continuous measurable equivalence of $\mathbb{R} \times \mathbb{T}^d$ with inverse $e^{-1}(t, x) = (t, x + y)$, both preserving `cylinderMeasure d T`. By uniqueness of the Lebesgue decomposition of the finite signed measure $\tau$ with respect to the finite measure $\mu_T$, the Radon–Nikodym derivative of $e_* \tau$ satisfies $\frac{d(e_*\tau)}{d\mu_T}(t, x) = \frac{d\tau}{d\mu_T}(t, x + y)$ $\mu_T$-a.e., and its singular part satisfies $(e_*\tau)^s(A) = \tau^s(e^{-1}(A)) \ge 0$ for every measurable set $A$.

## Comparison

1. **Project-lemma and endpoint compliance (`plan.md` sections 7 and 14):**
   - The note carries `project-lemma` in its front matter and Fidelity states plainly that no printed source states these results in this form.
   - Fidelity explains both omitted endpoints in item 6 (`1 < p`): at $p = 1$, $T^{1 - 1} = 1$ reduces the inequality to the trivial identity $\int_0^T f \le \int_0^T f$; at $p = \infty$, $\int_0^T f^p$ via `Real.rpow` is not the $L^\infty$ formulation (which would instead state $\int_0^T f \le T\,\operatorname{ess\,sup} f$).
2. **Note against Lean:**
   - All 7 numbered items in the Statement correspond accurately to the 11 theorem declarations in `Challenges/AnalysisBase/Domains/CylinderShiftJensen.lean:29-121`.
   - `cylinderMeasure d T` in `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean:30-31` is `(volume.restrict (Ioo 0 T)).prod (torusMeasure d)` (open time interval, unnormalized).
   - Degenerate parameter behavior ($T \le s$ in items 1–4, and $T \le 0$ in item 5) is handled accurately in both Statement/Fidelity and the Lean statements. In item 6, `hT : 0 < T` avoids $T^{p-1} = 0^{p-1}$ ambiguity and matches Statement.
3. **Constants, witnesses, vacuity, and junk values:**
   - **Constants and witnesses:** No existential witnesses appear; the explicit constant $T^{p-1}$ in item 6 matches $1 \le p$-Hölder on $(0, T)$.
   - **Vacuity:** Non-vacuous, witnessed by $d = 1$, $T = 2$, $s = 1$, $y = 0$, $p = 2$, $f \equiv 1$, $F \equiv 0$, $P \equiv \mathrm{True}$, and $\tau = 0$.
   - **Junk values:** In items 3 and 4, `f` and `F` are assumed integrable, so Bochner integrals are genuine; in item 6, `hf0`, `hfm`, and `hfi` guarantee $0 \le f$, integrability of $f$, and nonnegativity of bases in `Real.rpow`; in item 7, `SignedMeasure.map` acts via a continuous measurable equivalence preserving $\mu_T$.
4. **Coherence:** `mfg.py coherence` reports no mechanical warnings for `Cylinder-Shift-Time-Jensen`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 7) | Spatial dimension of the torus $\mathbb{T}^d$ in the project lemma. |
| `{T s : ℝ}` | ruled (plan.md section 7) | Time horizon $T$ and time shift $s$ across items 1–5 and 7. |
| `(hs : 0 ≤ s)` | ruled (plan.md section 7) | Nonnegativity of the forward time shift in items 1–4. |
| `(y : UnitAddTorus (Fin d))` | ruled (plan.md section 7) | Torus translation parameter $y \in \mathbb{T}^d$ in items 1–3 and 7. |
| `{F : Type*}`, `[NormedAddCommGroup F]` | typing | Ambient normed additive commutative group for Bochner-measurable and $L^p$ functions in `memLp_cylinderShift` and `aestronglyMeasurable_cylinderShift`. |
| `{p : ℝ≥0∞}` | ruled (plan.md section 7) | Extended-real integrability exponent $p \in [0, \infty]$ in `memLp_cylinderShift`. |
| `{f : ℝ × UnitAddTorus (Fin d) → F}` (or `→ ℝ`) | ruled (plan.md section 7) | Function on the cylinder in items 2 and 3. |
| `(hf : MemLp f p (cylinderMeasure d T))` | ruled (plan.md section 7) | $L^p(\mu_T; F)$ hypothesis in `memLp_cylinderShift`. |
| `(hf : Integrable f (cylinderMeasure d T))` | ruled (plan.md section 7) | $\mu_T$-integrability hypothesis in `integrable_cylinderShift`, `integral_cylinderShift_le`, and `integral_cylinderMeasure_sub_le`. |
| `(hf : AEStronglyMeasurable f (cylinderMeasure d T))` | ruled (plan.md section 7) | $\mu_T$-a.e. strong measurability in `aestronglyMeasurable_cylinderShift`. |
| `(h0 : ∀ᵐ z ∂cylinderMeasure d T, 0 ≤ f z)` | ruled (plan.md section 7) | Almost everywhere nonnegativity for integral monotonicity in item 3. |
| `{F : ℝ × UnitAddTorus (Fin d) → ℝ}`, `(hF : Integrable F (cylinderMeasure d T))` | ruled (plan.md section 7) | Integrable real function in `integral_cylinderMeasure_eq_sub_of_ae_zero` (item 4). |
| `(h0 : ∀ᵐ z ∂cylinderMeasure d T, T - s ≤ z.1 → F z = 0)` | ruled (plan.md section 7) | Almost everywhere vanishing on $\{t \ge T - s\}$ in item 4. |
| `{P : ℝ × UnitAddTorus (Fin d) → Prop}`, `(h : ∀ᵐ z ∂cylinderMeasure d T, P z)` | ruled (plan.md section 7) | Almost everywhere predicate on the cylinder in `ae_ae_time_of_ae_cylinder` (item 5). |
| `{T p : ℝ}`, `(hT : 0 < T)`, `(hp : 1 < p)` | ruled (plan.md section 7) | Interval length $T > 0$ and exponent $p > 1$ in `rpow_setIntegral_Ioo_le` (item 6; omitted endpoints $p = 1, \infty$ explained in Fidelity). |
| `{f : ℝ → ℝ}`, `(hf0)`, `(hfm)`, `(hfi)` | ruled (plan.md section 7) | A.e. nonnegativity, a.e. strong measurability, and $L^p$ integrability on $(0, T)$ in `rpow_setIntegral_Ioo_le`. |
| `{τ : SignedMeasure (ℝ × UnitAddTorus (Fin d))}` | ruled (plan.md section 7) | Finite signed measure on the cylinder in item 7 (`SignedMeasure` is finite by definition in Mathlib). |
| `(hsing : ∀ A, MeasurableSet A → 0 ≤ τ.singularPart (cylinderMeasure d T) A)` | ruled (plan.md section 7) | Nonnegativity of the singular part of $\tau$ w.r.t. $\mu_T$ on measurable sets in `singularPart_map_spaceShift_nonneg`. |
| `{A : Set (ℝ × UnitAddTorus (Fin d))}`, `(hA : MeasurableSet A)` | ruled (plan.md section 7) | Test measurable set for nonnegativity of the translated singular part. |
