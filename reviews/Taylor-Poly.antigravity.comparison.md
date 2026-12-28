Verdict: PASS

# Audit comparison: `Taylor-Poly`

- **Note:** `vault/AnalysisBase/Holder/Taylor-Poly.md`
- **Lean declaration:** `AnalysisBase.Holder.taylorPoly`
- **File:** `lean/AnalysisBase/Spec/Holder/Taylor.lean:32-34` (moved to `Spec/` per `docs/SPEC_CHANGES.md`, 22 December 2026)
- **Source:** None (`sources: []`, `tags: ["analysis", "holder-spaces", "project-lemma"]`). Audited as a project lemma with no printed source (`plan.md` section 7).
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises and intended definition (before checking the Lean)

For real normed spaces $E$ and $F$, an arbitrary function $u : E \to F$, a base point $x_0 \in E$, and an order $k \in \mathbb{N}$, the order-$k$ Taylor polynomial of $u$ at $x_0$ is the map $x \mapsto \sum_{j=0}^{k} \frac{1}{j!} D^j u(x_0)[x - x_0, \dots, x - x_0]$, where $D^j u(x_0)$ is the $j$-th Fréchet derivative of $u$ at $x_0$ (taken to be $0$ when the $(j-1)$-st derivative isn't differentiable at $x_0$, and with $D^0 u(x_0) = u(x_0)$).

## Lean definition

```lean
noncomputable def taylorPoly {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (u : E → F) (x₀ x : E) : F :=
  ∑ j ∈ range (k + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j u x₀ (fun _ => x - x₀)
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` | ruled (plan.md section 7, project lemma) | Domain and codomain spaces of `u` (no finite dimension or completeness needed) |
| `[NormedAddCommGroup E] [NormedSpace ℝ E]` | typing | Gives `E` the structure of a real normed space so `iteratedFDeriv` and subtraction typecheck |
| `[NormedAddCommGroup F] [NormedSpace ℝ F]` | typing | Gives `F` the structure of a real normed space so scalar multiplication, addition, and `iteratedFDeriv` typecheck |
| `(k : ℕ)` | ruled (plan.md section 7, project lemma) | Order of the Taylor polynomial (sums over `j ∈ range (k + 1)`, i.e. `0 ≤ j ≤ k`) |
| `(u : E → F)` | ruled (plan.md section 7, project lemma) | Function being expanded (no smoothness assumed; `iteratedFDeriv` convention stated in `## Statement` and `## Fidelity`) |
| `(x₀ x : E)` | ruled (plan.md section 7, project lemma) | Base point `x₀` and evaluation point `x` |

## Separate verdicts for the definition

1. **Body:** `∑ j ∈ range (k + 1), (j ! : ℝ)⁻¹ • iteratedFDeriv ℝ j u x₀ (fun _ => x - x₀)` matches the mathematical formula verbatim (`j = 0` gives `u x₀` since `0! = 1` and `iteratedFDeriv ℝ 0 u x₀ _ = u x₀`).
2. **Carrier / type:** Total function `E → F` between arbitrary real normed spaces in any two universes, matching `## Statement` and `docs/SPEC_CHANGES.md` (22 December 2026).
3. **Well-definedness independent of representatives:** Operates directly on functions and points with no quotient or equivalence-class representatives.
4. **Characterization vs consistency:** Exact definition of the order-$k$ Taylor polynomial on normed spaces using Mathlib's `iteratedFDeriv` (diagonal evaluation suffices for the polynomial).
5. **Arbitrary choices / junk values:** Uses Mathlib's `iteratedFDeriv`, which returns `0` when the previous derivative isn't differentiable at `x₀`. Both `## Statement` and `## Fidelity` state this convention explicitly and warn that when `u` isn't `k` times differentiable at `x₀`, some coefficients may be this zero fallback. `j! ≥ 1` for every `j : ℕ`, so `(j ! : ℝ)⁻¹` never divides by zero.

## Checks

- **Vacuity:** Non-vacuous for all real normed spaces `E, F` and all `k : ℕ` (e.g., `k = 0` gives `fun _ => u x₀`; for `u(t) = t^2` on `ℝ`, `taylorPoly 2 u 0 t = t^2`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1865 notes, 0 problems` with no warnings for `Taylor-Poly`.
