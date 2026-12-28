# Fidelity Audit Comparison: `Absolutely-Continuous-Time-Derivative-Slicing`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

- **Source**: Lawrence C. Evans and Ronald F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition, CRC Press (2015) [`evansgariepy`], §1.3 (Signed measures and variation, pp. 25–26), §1.4 (Theorem 1.22, Fubini's Theorem, pp. 30–31), §1.9.4 (Theorem 1.45, Slicing measures, pp. 75–76), §5.1 (Structure of $BV$ functions, pp. 197–198), and §5.10.2 (Essential variation on lines and the slicing characterization of $BV$, Lemma 5.7 & Theorem 5.22, pp. 247–249).
- **Reconstructed mathematical content**:
  - Let $\mu_{T,d} = \mathcal{L}^1\lfloor_{(0, T)} \otimes \mathcal{L}^d_{\mathbb{T}^d}$ be the product measure on the parabolic space-time cylinder $\mathbb{R} \times \mathbb{T}^d$ restricted to $(0, T) \times \mathbb{T}^d$, where $\mathcal{L}^d_{\mathbb{T}^d}$ is the Haar/Lebesgue measure on $\mathbb{T}^d$.
  - Let $h : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$ be a jointly Borel-measurable density that is integrable with respect to $\mu_{T,d}$ ($h \in L^1(\mu_{T,d})$), generating the signed measure $\sigma = h\,\mu_{T,d}$ on $\mathbb{R} \times \mathbb{T}^d$ via $\sigma(E) = \int_E h\,d\mu_{T,d}$ and for each $x \in \mathbb{T}^d$ the one-dimensional fiber signed measure $\sigma_x = h(\cdot, x)\,\mathcal{L}^1\lfloor_{(0, T)}$ on $\mathbb{R}$.
  - By Fubini's Theorem (`evansgariepy`, Theorem 1.22) and the disintegration/slicing of measures (`evansgariepy`, Theorem 1.45):
    1. For $\mathcal{L}^d_{\mathbb{T}^d}$-almost every $x \in \mathbb{T}^d$, the time slice $t \mapsto h(t, x)$ is integrable on $(0, T)$ with respect to $\mathcal{L}^1\lfloor_{(0, T)}$.
    2. For every Borel-measurable subset $A \subseteq \mathbb{R}$, the fiber signed-measure evaluation $x \mapsto \sigma_x(A) = \int_{A \cap (0, T)} h(t, x)\,dt$ is Borel-measurable and $\mathcal{L}^d_{\mathbb{T}^d}$-integrable on $\mathbb{T}^d$, and the fiber total variation evaluation $x \mapsto |\sigma_x|(A) = \int_{A \cap (0, T)} |h(t, x)|\,dt \in [0, \infty]$ is Borel-measurable on $\mathbb{T}^d$.
    3. For every Borel-measurable $A \subseteq \mathbb{R}$ and Borel-measurable $B \subseteq \mathbb{T}^d$, the product signed measure $\sigma = h\,\mu_{T,d}$ disintegrates on the measurable rectangle $A \times B$ as
       $$\sigma(A \times B) = \int_B \sigma_x(A)\,d\mathcal{L}^d_{\mathbb{T}^d}(x).$$

## 2. Binder and Hypothesis Classification

Target theorem in `Challenges/AnalysisBase/BoundedVariation/Sectional.lean`:
```lean
theorem time_density_slicing {d : ℕ} {T : ℝ}
    {h : ℝ × UnitAddTorus (Fin d) → ℝ}
    (hm : Measurable h) (hi : Integrable h (cylinderMeasure d T)) :
    (∀ᵐ x ∂torusMeasure d,
      Integrable (fun t => h (t, x)) (volume.restrict (Ioo 0 T))) ∧
    (∀ A : Set ℝ, MeasurableSet A →
      Measurable (fun x =>
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A) ∧
      Integrable (fun x =>
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A)
        (torusMeasure d) ∧
      Measurable (fun x =>
        ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))).variation A)) ∧
    (∀ (A : Set ℝ) (B : Set (UnitAddTorus (Fin d))),
      MeasurableSet A → MeasurableSet B →
      (cylinderMeasure d T).withDensityᵥ h (A ×ˢ B) =
        ∫ x in B,
          ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A
          ∂torusMeasure d)
```

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| `{d : ℕ}` | `standing` | Spatial dimension of the periodic torus $\mathbb{T}^d = \text{UnitAddTorus (Fin } d\text{)}$. |
| `{T : ℝ}` | `standing` | Time horizon for the open time interval $(0, T) = \text{Ioo } 0\ T$. |
| `{h : ℝ × UnitAddTorus (Fin d) → ℝ}` | `source` | Real-valued Radon-Nikodym density on the space-time cylinder $\mathbb{R} \times \mathbb{T}^d$. |
| `(hm : Measurable h)` | `ruled` | Joint Borel measurability of the representative $h$. Cited under `section 14` of `plan.md` (explicit Borel measurable representatives where slicewise Borel measurability is required): because `UnitAddTorus (Fin d)` carries the Borel $\sigma$-algebra (which is not complete under `torusMeasure d`), `AEMeasurable h (cylinderMeasure d T)` alone (contained in `hi`) does not imply that for every fixed $x$ the slice $t \mapsto h(t, x)$ is Borel measurable or that the fiber evaluations $x \mapsto ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A$ and $x \mapsto ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))).variation A$ are genuinely Borel `Measurable` (rather than merely `AEMeasurable`). Every integrable function has a Borel-measurable representative (`Integrable.ae_eq_measurable`). Independent proof sketch below. |
| `(hi : Integrable h (cylinderMeasure d T))` | `source` | $h \in L^1((0, T) \times \mathbb{T}^d)$, the exact integrability premise for Fubini disintegration of the absolutely continuous signed measure $h\,\mu_{T,d}$. |
| `A : Set ℝ`, `MeasurableSet A` (in conjuncts 2 and 3) | `source` | Borel measurable time set $A \subseteq \mathbb{R}$ on which the fiber signed measures and their variations are evaluated. |
| `B : Set (UnitAddTorus (Fin d))`, `MeasurableSet B` (in conjunct 3) | `source` | Borel measurable spatial set $B \subseteq \mathbb{T}^d$ forming the measurable rectangle $A \times B$. |

No project-defined structures or bundles appear in the binders of `time_density_slicing`.

### Independent Proof Sketch (`section 14` of `plan.md`)

1. Unfold `cylinderMeasure d T = (volume.restrict (Ioo 0 T)).prod (torusMeasure d)`. Both `volume.restrict (Ioo 0 T)` and `torusMeasure d` are `SFinite` (in fact finite for $T < \infty$, and $\sigma$-finite for all $T \in \mathbb{R}$).
2. From `hi : Integrable h ((volume.restrict (Ioo 0 T)).prod (torusMeasure d))`, Mathlib's `Integrable.prod_left_ae` (after swapping or directly via `Integrable.ae_prod_right` / `ae_iff_of_countable`) yields that for `torusMeasure d`-a.e. $x$, `Integrable (fun t => h (t, x)) (volume.restrict (Ioo 0 T))`, proving the first conjunct.
3. Let $S = \{x : \text{UnitAddTorus (Fin } d\text{)} \mid \text{Integrable (fun } t \Rightarrow h(t, x)\text{) (volume.restrict (Ioo } 0\ T\text{))}\}$. Because `hm : Measurable h` implies `Measurable (fun t => h (t, x))` for every $x$, `Integrable (fun t => h (t, x)) (volume.restrict (Ioo 0 T))` is equivalent to `HasFiniteIntegral (fun t => h (t, x)) (volume.restrict (Ioo 0 T))`, i.e., $\int^- t, \|h(t, x)\|_+ \,d(\text{volume.restrict (Ioo } 0\ T\text{)}) < \infty$. By Tonelli's measurability theorem (`Measurable.lintegral_prod_right'`), $x \mapsto \int^- t, \|h(t, x)\|_+ \,d(\text{volume.restrict (Ioo } 0\ T\text{)})$ is Borel measurable, so $S = \{x \mid \int^- t, \|h(t, x)\|_+ < \infty\}$ is a `MeasurableSet` in `UnitAddTorus (Fin d)`, and $S^c$ has `torusMeasure d`-measure zero by step 2.
4. Fix `A : Set ℝ` with `MeasurableSet A`. By `withDensityᵥ_apply` (when $x \in S$) and the definition of `withDensityᵥ` (which returns `0` when the density is not integrable, i.e., when $x \notin S$), for every $x$:
   $$((volume.\text{restrict}(Ioo\ 0\ T)).\text{withDensityᵥ}(\text{fun } t \Rightarrow h(t, x)))\ A = S.\text{indicator}\left(\text{fun } x \Rightarrow \int t \text{ in } A, h(t, x)\,d(volume.\text{restrict}(Ioo\ 0\ T))\right) x.$$
   By `StronglyMeasurable.integral_prod_right'` applied to `hm.stronglyMeasurable` on `(volume.restrict (Ioo 0 T)).restrict A`, the map $x \mapsto \int t \text{ in } A, h(t, x)\,d(volume.\text{restrict}(Ioo\ 0\ T))$ is `Measurable`. Multiplying/indicating by the measurable set $S$ (`Measurable.indicator`) gives `Measurable (fun x => ((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A)`.
5. Moreover, this function agrees `torusMeasure d`-a.e. (on $S$) with $x \mapsto \int t \text{ in } A, h(t, x)\,d(volume.\text{restrict}(Ioo\ 0\ T))$, which is `Integrable` with respect to `torusMeasure d` by Fubini (`hi.restrict.integral_prod_left` / `Integrable.integral_prod_right`), proving the second sub-conjunct of conjunct 2.
6. For the variation, by `variation_withDensityᵥ` (or `absolutelyContinuous_time_derivative_variation`), when $x \in S$, $((volume.\text{restrict}(Ioo\ 0\ T)).\text{withDensityᵥ}(\text{fun } t \Rightarrow h(t, x))).\text{variation } A = \int^- t \text{ in } A, \|h(t, x)\|_+ \,d(volume.\text{restrict}(Ioo\ 0\ T))$, and when $x \notin S$, `withDensityᵥ` is the zero `SignedMeasure`, whose variation on $A$ is $0$. Hence the variation evaluation is `S.indicator (fun x => ∫⁻ t in A, ‖h (t, x)‖₊ ∂(volume.restrict (Ioo 0 T))) x`, which is Borel `Measurable` by `Measurable.lintegral_prod_right'` and `Measurable.indicator`.
7. Finally, for `MeasurableSet A` and `MeasurableSet B`, `MeasurableSet (A ×ˢ B)` holds. By `withDensityᵥ_apply hi (hA.prod hB)`, Fubini's theorem on `A ×ˢ B` (`setIntegral_prod`), and the fact that $S^c$ has `torusMeasure d`-measure zero so the integrand on $B$ agrees a.e. with `((volume.restrict (Ioo 0 T)).withDensityᵥ (fun t => h (t, x))) A`:
   $$(cylinderMeasure\ d\ T).\text{withDensityᵥ}\ h\ (A \times^s B) = \int z \text{ in } A \times^s B, h(z)\,d(cylinderMeasure\ d\ T) = \int x \text{ in } B, \left(\int t \text{ in } A, h(t, x)\,d(volume.\text{restrict}(Ioo\ 0\ T))\right) d(torusMeasure\ d) = \int x \text{ in } B, ((volume.\text{restrict}(Ioo\ 0\ T)).\text{withDensityᵥ}(\text{fun } t \Rightarrow h(t, x)))\ A\,d(torusMeasure\ d).$$

## 3. Theorem Dependency and Definition Closure Check

- **Witness / constant dependencies**: The conclusion is a conjunction of universal/a.e. statements and an exact equality of real numbers; no existential constants or witnesses are introduced.
- **Definitions in closure**:
  - `AnalysisBase.torusMeasure d` (`lean/AnalysisBase/Spec/Domains/Torus.lean`): pushforward of Lebesgue measure restricted to $[0, 1]^d$ under the quotient map to `UnitAddTorus (Fin d)`. Checked: non-vacuous probability/Haar measure on $\mathbb{T}^d$.
  - `AnalysisBase.cylinderMeasure d T` (`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`): `(MeasureTheory.volume.restrict (Set.Ioo 0 T)).prod (torusMeasure d)`. Checked: exact product measure on $\mathbb{R} \times \mathbb{T}^d$ restricted to $(0, T) \times \mathbb{T}^d$.
  - `MeasureTheory.Measure.withDensityᵥ` and `MeasureTheory.SignedMeasure.variation`: standard Mathlib definitions.
- **Vacuity, junk values, and known traps**:
  - `withDensityᵥ` returns `0` when the density is not integrable. Here `hi : Integrable h (cylinderMeasure d T)` ensures `(cylinderMeasure d T).withDensityᵥ h` is non-junk on the left-hand side of conjunct 3, and conjunct 1 (`∀ᵐ x ∂torusMeasure d, Integrable (fun t => h (t, x)) (volume.restrict (Ioo 0 T))`) ensures the fiber `withDensityᵥ` is non-junk for `torusMeasure d`-almost every $x$. On the null set where fiber integrability fails, `withDensityᵥ` evaluates to `0`, which does not affect the Bochner integral in conjunct 3 and preserves Borel measurability in conjunct 2 because the integrable set $S$ is Borel measurable under `hm : Measurable h`.
  - When $T \le 0$, `Ioo 0 T = ∅`, so `volume.restrict (Ioo 0 T) = 0` and `cylinderMeasure d T = 0`, making both sides identically zero (valid degenerate case; for $T > 0$ it is non-vacuous).
  -Note prose, LaTeX equations, and Lean challenge statement in `Challenges/AnalysisBase/BoundedVariation/Sectional.lean` match accurately.

## 4. Mechanical Checks

- Ran `python3 tools/mfg.py coherence`: `coherence: 244 notes, 0 problems` (no mechanical warnings).
