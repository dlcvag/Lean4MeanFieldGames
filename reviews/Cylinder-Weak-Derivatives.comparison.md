# Fidelity Audit Comparison: `Cylinder-Weak-Derivatives`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note or Lean)

**Source:** Brezis (2011), §9.1 (printed pp. 263–264) together with project decision D3 (`comms/20260412T100400Z-owner-all-torus-cylinder-bv-decisions.decided.md` and `docs/SPEC_CHANGES.md`).

- **Dimension, time horizon, and measure:** Let $d \in \mathbb{N}$ be the spatial dimension, $T \in \mathbb{R}$ be the time horizon, and $\mu_{d,T}$ be the cylinder measure on $\mathbb{R} \times \mathbb{T}^d$.
- **Weak time derivative:** For $f, g : \mathbb{R} \times \mathbb{T}^d \to \mathbb{R}$, $g$ is the weak time derivative of $f$ on $(0, T) \times \mathbb{T}^d$ if $f, g \in L^1(\mu_{d,T})$ and for every $C^1$ spatially periodic test function $\varphi$ vanishing at $t = 0$ and $t = T$,
  $$\int_{(0, T) \times \mathbb{T}^d} g(t, x) \varphi(t, x) \, d\mu_{d,T}(t, x) = -\int_{(0, T) \times \mathbb{T}^d} f(t, x) \partial_t \varphi(t, x) \, d\mu_{d,T}(t, x).$$
- **Weak spatial derivative:** For $i \in \{0, \dots, d-1\}$, $g$ is the $i$th weak spatial derivative of $f$ on $(0, T) \times \mathbb{T}^d$ if $f, g \in L^1(\mu_{d,T})$ and for every $C^1$ spatially periodic test function $\varphi$,
  $$\int_{(0, T) \times \mathbb{T}^d} g(t, x) \varphi(t, x) \, d\mu_{d,T}(t, x) = -\int_{(0, T) \times \mathbb{T}^d} f(t, x) \partial_{x_i} \varphi(t, x) \, d\mu_{d,T}(t, x).$$

## 2. Binder and Hypothesis Classification (`HasWeakTimeDeriv`, `HasWeakSpaceDeriv`)

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `source` | Spatial dimension $d$ of the torus $\mathbb{T}^d$. |
| `{T : ℝ}` | `source` | Time horizon $T$. |
| `(i : Fin d)` | `source` | Spatial coordinate index $i \in \{0, \dots, d-1\}$ in `HasWeakSpaceDeriv`. |
| `(f g : ℝ × UnitAddTorus (Fin d) → ℝ)` | `source` | Function $f$ and candidate weak derivative $g$ on $\mathbb{R} \times \mathbb{T}^d$. |

## 3. Five Definition Verdicts

1. **Verdict on body — PASS:** Both `HasWeakTimeDeriv` and `HasWeakSpaceDeriv i` conjunctionally require `Integrable f (cylinderMeasure d T) ∧ Integrable g (cylinderMeasure d T)` together with the integration-by-parts identity against all admissible `φ : C1PeriodicTest d` (`φ.InteriorTime T` for time derivatives, unrestricted for spatial derivatives).
2. **Verdict on carrier or type — PASS:** Both are predicates (`Prop`) on `f g : ℝ × UnitAddTorus (Fin d) → ℝ`.
3. **Verdict on representative independence — PASS:** Both `Integrable · (cylinderMeasure d T)` and the Bochner integrals against `φ.toCylinder`, `φ.timeDeriv`, and `φ.spaceDeriv i` are invariant under $\mu_{d,T}$-almost-everywhere changes of $f$ and $g$.
4. **Verdict on characterization of source meaning — PASS:** Exactly implements the weak time and spatial derivative relations on $(0, T) \times \mathbb{T}^d$ specified in decision D3 (`docs/SPEC_CHANGES.md`).
5. **Verdict on arbitrary choice / junk values — PASS:** Because `Integrable f (cylinderMeasure d T)` and `Integrable g (cylinderMeasure d T)` are explicitly required and `φ.toCylinder`, `φ.timeDeriv`, `φ.spaceDeriv i` belong to $L^\infty(\mu_{d,T})$, all products inside the Bochner integrals are genuinely integrable, preventing the Bochner integral junk value `0` from making `0 = -0` hold vacuously. No `Classical.choose` is used.

## 4. Mechanical Checks (`mfg.py coherence`)

No mechanical warnings are printed for `Cylinder-Weak-Derivatives`.
