# Audit comparison: `Cylinder-Initial-Trace`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Lawrence C. Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.9.2, Theorem 2 (*Calculus in an abstract space*, printed p. 302).
- **Premises in source:**
  - A real Banach space $X$ (here $L^p(\mathbb{T}^d)$ with the Haar probability measure), $T > 0$, $1 \le p \le \infty$, and $u \in W^{1,p}(0, T; X)$ (here a class in the cylinder Sobolev graph $W^{1,p}((0, T) \times \mathbb{T}^d)$).
- **Mathematical meaning in source:**
  - $u$ admits a unique continuous representative $\tilde{u} \in C([0, T]; X)$ satisfying $\tilde{u}(t) = \tilde{u}(s) + \int_s^t u'(\tau)\,d\tau$ for all $0 \le s \le t \le T$, with $\max_{0 \le t \le T} \|\tilde{u}(t)\|_X \le C(T) \|u\|_{W^{1,p}(0, T; X)}$.
  - Averaging $\tilde{u}(s) = \tilde{u}(t) - \int_s^t u'(\tau)\,d\tau$ over $t \in (0, T)$ yields the explicit reconstruction formula $\tilde{u}(s) = \frac{1}{T} \int_0^T \bigl(u(t) - \int_s^t u'(\tau)\,d\tau\bigr)\,dt$, whose value at $s = 0$ is the initial trace $\operatorname{tr}_0 u \in L^p(\mathbb{T}^d)$.

## Binder table

Target declarations in `AnalysisBase.Spec.Sobolev.CylinderTrace`:
`SpatialLp`, `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun`, `canonicalRep`, `initialSlice`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` (all six declarations) | `ruled` | Periodic spatial dimension $d$ of $\mathbb{T}^d$ in the hybrid torus/cylinder model (`plan.md` section 14, decision D1 in `pending_decisions.md`; ruling R14 of 4 December 2026). |
| `p : ℝ≥0∞` (in `SpatialLp`, `initialSlice`) | `source` | Integrability exponent $p \in [1, \infty]$ in Evans §5.9.2 Theorem 2. |
| `[Fact (1 ≤ p)]` (in `initialSlice`) | `source` | Lower bound $1 \le p$ in Evans §5.9.2 Theorem 2 (includes $p = \infty$). |
| `T : ℝ` (in `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun`, `canonicalRep`, `initialSlice`) | `source` | Time horizon $T$ of $(0, T)$ (unconstrained in the definition; theorems using `initialSlice` assume $T > 0$, as documented in Statement and Fidelity). |
| `f g : ℝ × UnitAddTorus (Fin d) → ℝ` (in `scalarTerminalPrimitive`, `timeMean`, `terminalTraceFun`, `canonicalRep`) | `typing` | Pointwise representatives of $u$ and $\partial_t u$ on $\mathbb{R} \times \mathbb{T}^d$ used to build the scalar slice reconstruction. |
| `z : ℝ × UnitAddTorus (Fin d)` / `x : UnitAddTorus (Fin d)` | `typing` | Space-time / spatial evaluation point for the pointwise reconstruction functions. |
| `u : SobolevGraph d T p` (in `initialSlice`) | `ruled` | Cylinder Sobolev graph class $W^{1,p}(Q)$ (`Cylinder-Sobolev-Space`, hybrid cylinder model per `plan.md` section 14 and ruling R14 of 4 December 2026). |

## Definition verdicts

1. **Body:** PASS.
   - `SpatialLp d p := Lp ℝ p (torusMeasure d)` is the real spatial $L^p(\mathbb{T}^d)$ space.
   - `scalarTerminalPrimitive T g (t, x) = -∫ s in t..T, g (s, x)` is $P(t, x) = -\int_t^T g(s, x)\,ds$.
   - `timeMean T h x = T⁻¹ * ∫ t in Ioo 0 T, h (t, x)` is $\frac{1}{T}\int_{(0,T)} h(t, x)\,dt$.
   - `terminalTraceFun T f g x = timeMean T (fun z => f z - scalarTerminalPrimitive T g z) x` is $\tau(x) = \frac{1}{T}\int_{(0,T)} (f(t,x) - P(t,x))\,dt$.
   - `canonicalRep T f g z = terminalTraceFun T f g z.2 + scalarTerminalPrimitive T g z` is $R(t, x) = \tau(x) + P(t, x)$, whose value at $t = 0$ equals $\frac{1}{T}\int_{(0,T)}(f(t,x) - \int_0^t g(s,x)\,ds)\,dt$.
   - `initialSlice u` returns the `SpatialLp d p` class of `x ↦ canonicalRep T (u.1 none) (u.1 (some none)) (0, x)` via `if h : MemLp ... then h.toLp _ else 0`.
2. **Carrier or type:** PASS. `SpatialLp d p` is `Lp ℝ p (torusMeasure d)`; `initialSlice` maps `SobolevGraph d T p → SpatialLp d p`; the four auxiliary scalar reconstruction functions return `ℝ`.
3. **Well-definedness independent of representatives:** PASS. For $T > 0$, `u.1 none` and `u.1 (some none)` are `Lp` classes on `cylinderMeasure d T`, and `initialSlice u` coerces them to arbitrary representatives `f, g`. By Fubini, changing `f` or `g` on a `cylinderMeasure d T`-null set changes the `t`-slices only for `torusMeasure d`-a.e. `x` on a `volume`-null set in `(0, T)`, so both `scalarTerminalPrimitive` and `timeMean` agree for `torusMeasure d`-a.e. `x`, yielding the same `SpatialLp d p` class (also confirmed by `sobolevTimeRep_unique` in `CylinderTraceTheorem`).
4. **Characterization vs. mere consistency:** PASS. For $T > 0$, `initialSlice u` characterizes evaluation at $t = 0$ of the unique continuous time representative $U \in C([0, T]; L^p(\mathbb{T}^d))$ of `u` (matching Evans §5.9.2 Theorem 2 for $X = L^p(\mathbb{T}^d)$ and extending cleanly to $p = \infty$ without requiring Bochner strong measurability into $L^\infty(\mathbb{T}^d)$).
5. **Arbitrary choice / junk values:** PASS. `initialSlice` uses `if h : MemLp ... then h.toLp _ else 0` and coerces `u.1 none`, `u.1 (some none)` via `Classical.choose` representatives. For $T > 0$, the `MemLp` guard always holds (`memLp_canonicalRep_initial_slice`) so the `else 0` branch is never taken, and the `SpatialLp` class is independent of the chosen representatives. Bochner / interval integrals return `0` where non-integrable, which for $f, g \in L^p(\mu_{d,T})$ occurs only on a `torusMeasure d`-null set of `x` and does not affect the `SpatialLp` class. For $T \le 0$, the note explicitly states that statements using `initialSlice` assume $T > 0$.

## Source vs. note vs. Lean

- **Source against note:** Faithfully connects `initialSlice` to Evans §5.9.2 Theorem 2 and transparently documents the four differences between Evans's abstract $W^{1,p}(0, T; X)$ setting and the product-cylinder Sobolev graph (including why $p = \infty$ works directly via scalar slices).
- **Note against Lean:** All six Lean declarations in `AnalysisBase.Spec.Sobolev.CylinderTrace` match the note's Statement, Behaviour, and Fidelity sections verbatim.

## Mechanical warnings

`mfg.py coherence` reports `1017 notes, 0 problems` and no warnings for `Cylinder-Initial-Trace`.
