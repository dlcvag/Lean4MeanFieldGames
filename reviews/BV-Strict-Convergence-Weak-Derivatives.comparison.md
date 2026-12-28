# Audit comparison: `BV-Strict-Convergence-Weak-Derivatives`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## Source reconstruction

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition (2015), §5.2.2, Theorem 5.4 (Weak approximation of derivatives, printed pp. 202–203).
- **Premises in source:**
  - Dimension $d \in \mathbb{N}$ and an open set $\Omega \subseteq \mathbb{R}^d$.
  - A function $v \in BV(\Omega)$ with derivative vector measure $Dv$ (extended by zero outside $\Omega$) and a sequence $\{u_k\} \subset C^\infty(\Omega) \cap BV(\Omega)$ (from Theorem 5.3) with derivative measures $Du_k$ satisfying $u_k \to v$ in $L^1(\Omega)$ and $\|Du_k\|(\Omega) \to \|Dv\|(\Omega)$.
  - A continuous compactly supported test vector field $\varphi \in C_c(\mathbb{R}^d; \mathbb{R}^d)$.
- **Conclusion in source:** $\int_{\mathbb{R}^d} \langle \varphi, d(Du_k) \rangle \to \int_{\mathbb{R}^d} \langle \varphi, d(Dv) \rangle$ as $k \to \infty$ (weak* convergence of the extended Radon vector measures on $\mathbb{R}^d$).

## Binder table

Target declaration: `AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives` in `Challenges.AnalysisBase.BoundedVariation.WeakApproximation`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$ of $\mathbb{R}^d$ (includes $d = 0$, where pairings vanish trivially). |
| `{Ω : Set (E d)}` | source | Domain $\Omega \subseteq \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | source | $\Omega$ is an open subset of $\mathbb{R}^d$. |
| `{u : ℕ → E d → ℝ}`, `{v : E d → ℝ}` | source | Approximating sequence $u_k$ and limit function $v$ in Theorem 5.4. |
| `{Du : ℕ → VectorMeasure (E d) (E d)}`, `{Dv : VectorMeasure (E d) (E d)}` | source | Representing BV derivative vector measures $Du_k$ and $Dv$ on $\Omega$ (zero outside $\Omega$). |
| `(hu : ∀ k, HasBVGradient Ω (u k) (Du k))` | ruled | Generalizes Theorem 5.4's smooth approximants $u_k \in C^\infty(\Omega) \cap BV(\Omega)$ to an arbitrary BV sequence with representing derivative measures, as permitted by plan.md section 14; see generalization proof sketch below. |
| `(hv : HasBVGradient Ω v Dv)` | source | $v \in BV(\Omega)$ with representing derivative vector measure $Dv$. |
| `(hL1 : Tendsto (fun k => eLpNorm (u k - v) 1 (volume.restrict Ω)) atTop (𝓝 0))` | source | $L^1(\Omega)$ convergence $u_k \to v$ of strict BV convergence. |
| `(hvar : Tendsto (fun k => variation Ω (u k)) atTop (𝓝 (variation Ω v)))` | source | Convergence of total variations $V_\Omega(u_k) \to V_\Omega(v)$ of strict BV convergence. |
| `{φ : E d → E d}`, `(hφ : Continuous φ)`, `(hφc : HasCompactSupport φ)` | source | Ambient continuous compactly supported test vector field $\varphi \in C_c(\mathbb{R}^d; \mathbb{R}^d)$ (not required to have support in $\Omega$), matching weak* convergence on $\mathbb{R}^d$ in Theorem 5.4. |

## Generalization proof sketch

Any smooth approximant $u_k \in C^\infty(\Omega) \cap BV(\Omega)$ from Evans–Gariepy Theorem 5.3 has derivative vector measure $Du_k = (\nabla u_k \, dx)\llcorner\Omega$, which satisfies `HasBVGradient Ω (u k) (Du k)`, so `strict_convergence_weak_derivatives` directly implies Theorem 5.4. Conversely, the generalized statement is true for arbitrary BV sequences because `HasBVGradient` identifies `(Du k).variation Ω` with `variation Ω (u k)` (and similarly on open subsets of $\Omega$); for smooth $\psi \in C_c^\infty(\Omega; \mathbb{R}^d)$ integration by parts gives convergence from `hL1`, interior cutoffs and `hvar` control the mass near $\partial\Omega$, and uniform approximation of $\varphi \in C_c(\mathbb{R}^d; \mathbb{R}^d)$ by smooth compactly supported fields transfers the convergence to all continuous compactly supported $\varphi$.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are claimed; the conclusion holds for all continuous compactly supported $\varphi : E^d \to E^d$.
- **No junk values or vacuity:**
  - `(∀ k, (Du k).Integrable φ) ∧ Dv.Integrable φ` is explicitly proved in the conclusion, ensuring the vector-measure integrals `∫ᵛ x, φ x ∂[innerSL ℝ; Du k]` and `∫ᵛ x, φ x ∂[innerSL ℝ; Dv]` are genuine integrals and not junk zeros.
  - `HasBVGradient` enforces `Integrable` and finite total variation, so `variation Ω (u k)` and `variation Ω v` are finite and `eLpNorm` convergence is genuine $L^1(\Omega)$ convergence.
- **Note vs. Lean:** The note's Statement and Fidelity section match `strict_convergence_weak_derivatives` faithfully.

## Coherence warnings

None reported by `mfg.py coherence` for `BV-Strict-Convergence-Weak-Derivatives`.
