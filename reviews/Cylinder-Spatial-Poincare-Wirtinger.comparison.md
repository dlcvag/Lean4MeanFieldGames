Verdict: PASS

Rechecked on 15 December 2026; the statement is unchanged.

# Audit Comparison: Cylinder-Spatial-Poincare-Wirtinger

- **Note:** `vault/AnalysisBase/Sobolev/Cylinder-Spatial-Poincare-Wirtinger.md`
- **Lean declaration:** `AnalysisBase.Sobolev.cylinder_spatial_poincare_wirtinger`
- **Challenge:** `Challenges.AnalysisBase.Sobolev.CylinderPoincare`
- **Fingerprint:** `ce58dc7ea214044f27272210b613aeef74274c09a6b07e3f056471ce16cd56c8`
- **Sources:** Evans (2010), *Partial Differential Equations*, 2nd ed., §5.8.1, Theorem 1, p. 290; Brezis (2011), *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Comments on Chapter 9, 3(A), pp. 312–313.

## Source Reconstruction

In Evans (2010), §5.8.1, Theorem 1 (p. 290), on a bounded connected open set $U \subset \mathbb{R}^n$ with $C^1$ boundary and $1 \le p \le \infty$, there exists $C = C(n, p, U)$ such that $\|u - (u)_U\|_{L^p(U)} \le C \|Du\|_{L^p(U)}$ for all $u \in W^{1,p}(U)$. Brezis (2011), Comments on Chapter 9, 3(A) (pp. 312–313) likewise includes the endpoint $p = \infty$.

On the periodic space-time cylinder $(0,T) \times \mathbb{T}^d$ with product measure $\mu_{d,T} = (\mathcal{L}^1 \restriction (0,T)) \otimes \mu_d$, applying the torus Poincaré–Wirtinger inequality slicewise to $x \mapsto f(t,x)$ for a.e. $t \in (0,T)$ yields
$$
\|f(t,x) - m(t)\|_{L^p(\mu_{d,T})} \le d \sum_{i=1}^d \|g_i\|_{L^p(\mu_{d,T})}
$$
for all $1 \le p \le \infty$, including $p = \infty$.

## Comparison

1. **Resolution of earlier objection:** The previous excess hypothesis `(hp_top : p ≠ ⊤)` has been removed from both `Challenges/AnalysisBase/Sobolev/CylinderPoincare.lean` and `lean/AnalysisBase/Sobolev/CylinderPoincare.lean`. The statement now covers the full range $1 \le p \le \infty$ with the same explicit constant $d$, matching both sources including the $p = \infty$ endpoint.
2. **Note vs. Lean/Challenge:** The Lean and challenge signatures match each other verbatim. (The note's generated status block still shows the pre-refresh signature prior to `collect`.)
3. **Constants and other aspects:** The explicit constant `d` is independent of `T`, `p`, `f`, and `g`. The `d = 0` and `T ≤ 0` edge cases, cylinder measure, and weak spatial derivative hypotheses match the note cleanly.
4. **Coherence:** No mechanical warnings for `Cylinder-Spatial-Poincare-Wirtinger`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled | Spatial torus dimension for the periodic cylinder setting (`plan.md` section 14). |
| `{T : ℝ}` | ruled | Time horizon for the cylinder measure $\mu_{d,T}$ (`plan.md` section 14). |
| `{p : ℝ≥0∞}` | source | Integrability exponent $p \in [1, \infty]$ in Evans §5.8.1 Theorem 1 and Brezis Ch. 9. |
| `(hp : 1 ≤ p)` | source | Lower exponent bound $1 \le p \le \infty$ in Evans and Brezis. |
| `{f : ℝ × UnitAddTorus (Fin d) → ℝ}` | source | Function on the cylinder whose spatial oscillation is bounded. |
| `{g : Fin d → ℝ × UnitAddTorus (Fin d) → ℝ}` | source | Weak spatial partial derivatives of $f$. |
| `(hf : MemLp f p (cylinderMeasure d T))` | source | $f \in L^p(\mu_{d,T})$ membership hypothesis. |
| `(hg : ∀ i : Fin d, MemLp (g i) p (cylinderMeasure d T))` | source | $g_i \in L^p(\mu_{d,T})$ membership hypothesis for each spatial derivative. |
| `(hweak : ∀ i : Fin d, HasWeakSpaceDeriv i f (g i))` | source | Weak spatial derivative relation $D_i f = g_i$ on the cylinder. |

## Verdict

Theorem verdict: **PASS**. With `(hp_top : p ≠ ⊤)` removed, the statement covers the full sharp range $1 \le p \le \infty$ with no excess hypotheses and faithfully formalizes the spatial Poincaré–Wirtinger inequality on the periodic cylinder.
