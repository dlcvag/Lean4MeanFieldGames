# Fidelity audit: `Power-Growth-Coordinate-Setting`

- **Note:** `vault/MFG/Systems/Power-Growth-Coordinate-Setting.md`
- **Lean declarations (8):** `MFG.Systems.PowerGrowth.Point`, `Field`, `Gradient`, `UnitCube`, `cubeMeasure`, `MemLpPer`, `IsPeriodic`, `dotFunctional` (`lean/MFG/Spec/Systems/PowerGrowth.lean:42–69`)
- **Challenge:** none (library specification definitions in `Spec/`)
- **Fingerprint:** `9b10777fec1c6da1342f80be8d8a4c7ad8ed92c900868d28d2e40aa9b5d98761`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section 2.1 Notation, lines 365–367, and Problem `prob.smfg`, lines 244–255), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 244–255 and 365–367):
- Ambient domain: the $d$-dimensional flat torus $\mathbb{T}^d$ ($d \in \mathbb{N}$), identified with $\mathbb{R}^d / \mathbb{Z}^d$ and the unit fundamental cell $[0, 1)^d$ carrying Lebesgue measure of total mass $1$.
- Momentum / gradient space: $\mathbb{R}^d$ with standard dot product $q \cdot w = \sum_{i=1}^d q_i w_i$ and Euclidean norm $\lvert p \rvert$ (equivalent on finite-dimensional $\mathbb{R}^d$ to the coordinate supremum norm up to dimension-dependent constants).
- Function spaces: real scalar fields on $\mathbb{T}^d$, vector fields $\mathbb{T}^d \to \mathbb{R}^d$, $\mathbb{Z}^d$-periodic functions on $\mathbb{R}^d$, and $L^p(\mathbb{T}^d)$ integrability over $[0, 1)^d$.

## Binder and hypothesis audit

Every binder across all eight declarations in `lean/MFG/Spec/Systems/PowerGrowth.lean:42–69` is listed below (none introduces a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `(d : ℕ)` (`Point`, `Field`, `Gradient`, `UnitCube`, `cubeMeasure`) / `{d : ℕ}` (`IsPeriodic`, `MemLpPer`, `dotFunctional`) | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$ (includes $d = 0$, where `Point 0` is a singleton with norm `0` and `cubeMeasure 0 Set.univ = 1`). |
| `X` | `{X : Type*}` (`IsPeriodic`) | ruled (plan.md, section 14) | Polymorphic codomain for $\mathbb{Z}^d$-periodicity, unifying scalar fields (`ℝ`) and vector fields (`Point d`); periodicity `f (x + k) = f x` needs only equality on `X`. |
| `f` (in `IsPeriodic`) | `(f : Point d → X)` (`IsPeriodic`) | source | Function on $\mathbb{R}^d$ tested for $\mathbb{Z}^d$-periodicity. |
| `E` | `{E : Type*}` (`MemLpPer`) | ruled (plan.md, section 14) | Normed codomain for $L^p$ integrability on $[0, 1)^d$, covering both `ℝ` and `Point d`; Mathlib's `MemLp` applies uniformly to any `NormedAddCommGroup E`. |
| `[NormedAddCommGroup E]` | `[NormedAddCommGroup E]` (`MemLpPer`) | typing | Normed additive group structure needed to state Mathlib's `MemLp`. |
| `p` | `(p : ENNReal)` (`MemLpPer`) | source | Integrability exponent $p \in [0, \infty]$. |
| `f` (in `MemLpPer`) | `(f : Point d → E)` (`MemLpPer`) | source | Function on $\mathbb{R}^d$ tested for $L^p$ integrability on $[0, 1)^d$. |
| `q` | `(q : Point d)` (`dotFunctional`) | source | Vector $q \in \mathbb{R}^d$ defining the linear functional $w \mapsto q \cdot w$ for the momentum Fréchet derivative $D_p H$. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `Point d := Fin d → ℝ` (carrying Mathlib's `Pi` supremum norm), `Field d := Point d → ℝ`, `Gradient d := Point d → Point d`.
   - `UnitCube d := Set.pi Set.univ fun _ : Fin d => Set.Ico (0 : ℝ) 1` is $[0, 1)^d$; `cubeMeasure d := volume.restrict (UnitCube d)` is Lebesgue measure restricted to $[0, 1)^d$ (a probability measure for every $d \in \mathbb{N}$ by `cubeMeasure_univ`, `lean/MFG/Systems/PowerGrowth.lean:40–41`).
   - `IsPeriodic f := ∀ k : Fin d → ℤ, ∀ x, f (x + fun i => (k i : ℝ)) = f x` is exact $\mathbb{Z}^d$-periodicity.
   - `MemLpPer p f := MemLp f p (cubeMeasure d)` is exact Mathlib $L^p$ membership on $[0, 1)^d$ (at $p = 0$, both `MemLp` and $\int_Q \lVert f \rVert^0 \, dx = 1 < \infty$ hold for every a.e. strongly measurable $f$; for $0 < p < \infty$, finite $\int_Q \lVert f \rVert^p \, dx$; for $p = \infty$, essential boundedness on $Q$).
   - `dotFunctional q := ∑ i, q i • ContinuousLinearMap.proj i` evaluates on $w$ to $\sum_{i=1}^d q_i w_i$, the exact Euclidean inner-product functional.
2. **Carrier / type — PASS:**
   - All types (`Type`, `Set (Point d)`, `Measure (Point d)`, `Prop`, `Point d →L[ℝ] ℝ`) are exact and clean. The choice of sup norm on `Point d = Fin d → ℝ` (equivalent to the paper's Euclidean norm up to $d$-dependent constants) is explicitly disclosed in `## Statement` (line 15) and `## Fidelity` (line 34).
3. **Well-defined independently of representatives — PASS:**
   - All eight definitions are direct constructions on coordinate space with no quotient choice; `MemLpPer` depends only on the Lebesgue-a.e. class of $f$ on $[0, 1)^d$.
4. **Characterizes what the source means — PASS (with disclosed coordinate-space and sup-norm conventions):**
   - Accurately sets up the fundamental-cell lift of $\mathbb{T}^d$ and $\mathbb{R}^d$ used throughout FGU 2025's power-growth hypotheses and estimates. Both the Lean docstring (`PowerGrowth.lean:63`) and the vault note (`## Statement` line 17) clearly note that `MemLpPer` checks integrability on $[0, 1)^d$ alone without imposing periodicity (which is carried separately by `IsPeriodic`).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, derivative, integral, division, or `sInf`/`sSup` appears in any of the eight definitions; `MemLp` is Mathlib's canonical `eLpNorm`-based predicate.

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Systems/Power-Growth-Coordinate-Setting.md` accurately describes all eight declarations, the sup norm and $d = 0$ behaviour, `cubeMeasure_univ`, and the relation to FGU 2025.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-Coordinate-Setting`.
