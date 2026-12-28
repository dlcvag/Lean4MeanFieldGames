# Fidelity Audit Comparison: `Cylinder-Test-Function`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), §9.1 (printed pp. 263–264, Remark 1) together with project decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` and `docs/SPEC_CHANGES.md`).

- **Dimension and ambient coordinates:** Let $d \in \mathbb{N}$ be the spatial dimension.
- **Periodic $C^1$ test functions on the cylinder:** Under decision D3, a test function on the space-time cylinder is given by a globally $C^1$ function $\varphi : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R}$ such that for every $t \in \mathbb{R}$, $x \mapsto \varphi(t, x)$ is $\mathbb{Z}^d$-periodic (`IsPeriodic`).
- **Descent to the cylinder and partial derivatives:** Using the measurable section $(t, x) \mapsto (t, \text{torusSection } d\, x)$ on $\mathbb{R} \times \mathbb{T}^d$, $\varphi$ and its classical partial derivatives $\partial_t \varphi(t, x) = D\varphi(t, x)(1, 0)$ and $\partial_{x_i} \varphi(t, x) = D\varphi(t, x)(0, e_i)$ descend to bounded measurable functions on $(0, T) \times \mathbb{T}^d$ (hence in $L^\infty(\mu_{d,T})$).
- **Face vanishing conditions:** A test function vanishes on the time face $t = s$ if $\varphi(s, x) = 0$ for all $x \in \mathbb{R}^d$; it is an interior-time test for $(0, T)$ if it vanishes at both $t = 0$ and $t = T$.

## 2. Binder and Hypothesis Classification (`C1PeriodicTest` and associated operations)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(d : ℕ)` | `source` | Spatial dimension $d$ of the torus $\mathbb{T}^d$. |
| `C1PeriodicTest.toFun : ℝ × EuclideanSpace ℝ (Fin d) → ℝ` | `source` | Underlying real-valued function $\varphi(t, x)$ on $\mathbb{R} \times \mathbb{R}^d$. |
| `C1PeriodicTest.contDiff : ContDiff ℝ 1 toFun` | `ruled` | Global $C^1$ regularity on $\mathbb{R} \times \mathbb{R}^d$, per decision D3 (`docs/SPEC_CHANGES.md`). |
| `C1PeriodicTest.periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))` | `ruled` | Spatial $\mathbb{Z}^d$-periodicity at each time $t$, per decision D3 (`docs/SPEC_CHANGES.md`). |
| `(z : ℝ × UnitAddTorus (Fin d))` | `source` | Point on the space-time cylinder in `cylinderSection`. |
| `(φ : C1PeriodicTest d)` | `source` | Bundled $C^1$ periodic test function. |
| `(i : Fin d)` | `source` | Spatial coordinate index $i \in \{0, \dots, d-1\}$ in `spaceDeriv`. |
| `(s : ℝ)` | `source` | Time slice $s \in \mathbb{R}$ in `VanishesAt`. |
| `(T : ℝ)` | `source` | Time horizon $T \in \mathbb{R}$ in `InteriorTime` and `memLp_top` lemmas. |
| `{f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}` | `typing` | Continuous function on $\mathbb{R} \times \mathbb{R}^d$ in helper `continuous_comp_cylinderSection_memLp_top`. |
| `(hf : Continuous f)` | `typing` | Continuity hypothesis in helper `continuous_comp_cylinderSection_memLp_top`. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** `C1PeriodicTest d` bundles `toFun`, `contDiff : ContDiff ℝ 1 toFun`, and `periodic : ∀ t, IsPeriodic (fun x => toFun (t, x))`; `cylinderSection d z = (z.1, torusSection d z.2)`; `toCylinder`, `timeDeriv`, and `spaceDeriv i` evaluate $\varphi$, $D\varphi(\cdot)(1, 0)$, and $D\varphi(\cdot)(0, e_i)$ along `cylinderSection d`; `VanishesAt φ s` is `∀ x, φ (s, x) = 0`; and `InteriorTime φ T` is `φ.VanishesAt 0 ∧ φ.VanishesAt T`.
2. **Verdict on carrier or type — PASS:** `C1PeriodicTest d : Type` is a structure over `ℝ × EuclideanSpace ℝ (Fin d) → ℝ`, and the descended maps have type `ℝ × UnitAddTorus (Fin d) → ℝ`.
3. **Verdict on representative independence — PASS:** Because `φ.toFun (t, ·)` is $\mathbb{Z}^d$-periodic for every $t$, both $\varphi(t, x)$ and its classical partial derivatives $\partial_t \varphi(t, x)$, $\partial_{x_i} \varphi(t, x)$ are $\mathbb{Z}^d$-invariant in $x$, so their values at `cylinderSection d z` agree with any other Euclidean lift of $z.2 \in \mathbb{T}^d$.
4. **Verdict on characterization of source meaning — PASS:** Exactly implements the $C^1$ spatially periodic cylinder test functions and face-vanishing predicates adopted in decision D3 (`docs/SPEC_CHANGES.md`).
5. **Verdict on arbitrary choice / junk values — PASS:** Because `φ.contDiff : ContDiff ℝ 1 φ.toFun` holds globally, `φ.toFun` is differentiable everywhere on $\mathbb{R} \times \mathbb{R}^d$, so `fderiv ℝ φ` never takes its non-differentiable junk value `0`. No `Classical.choose` is used in `C1PeriodicTest`.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Cylinder-Test-Function`.
