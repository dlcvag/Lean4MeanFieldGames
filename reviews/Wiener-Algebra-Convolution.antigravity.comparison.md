Verdict: PASS

Note: `Wiener-Algebra-Convolution` (`vault/AnalysisBase/FunctionalAnalysis/Wiener-Algebra-Convolution.md`)
Source: None (tagged `project-lemma`; `## Fidelity` states plainly that it is a project definition adapted from a private formalization).
Lean: `AnalysisBase.FunctionalAnalysis.convFourier`, `AnalysisBase.FunctionalAnalysis.delta0`, `AnalysisBase.FunctionalAnalysis.convPow`, `AnalysisBase.FunctionalAnalysis.expWiener` (`lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean`).

## Source premises

Because this note carries the `project-lemma` tag (`plan.md`, section 7, "A project lemma may be approved") and states plainly in `## Fidelity` that it is a project definition, the comparison checks the note's `## Statement` against all four Lean definitions:
- Discrete convolution for $a, b : \mathbb{Z} \to \mathbb{C}$: $(a * b)_k = \sum_{j \in \mathbb{Z}} a_j b_{k - j}$ (or $0$ if not summable).
- Convolution identity: $\delta_0(0) = 1$, $\delta_0(k) = 0$ for $k \ne 0$.
- Iterated convolution powers: $c^{*0} = \delta_0$, $c^{*(n+1)} = c * c^{*n}$.
- Exponential series: $(\exp^* c)_k = \sum_{n \ge 0} \frac{1}{n!} (c^{*n})_k$ (or $0$ if not summable).

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(a b : ℤ → ℂ)` and `(k : ℤ)` (in `convFourier`) | ruled (plan.md, section 7, project lemma) | Sequences $a, b : \mathbb{Z} \to \mathbb{C}$ and mode index $k \in \mathbb{Z}$ in `## Statement` |
| `delta0 : ℤ → ℂ` | ruled (plan.md, section 7, project lemma) | Identity sequence $\delta_0$ over $\mathbb{Z}$ |
| `(c : ℤ → ℂ)` and `(ℕ)` / `(k : ℤ)` (in `convPow`, `expWiener`) | ruled (plan.md, section 7, project lemma) | Sequence $c : \mathbb{Z} \to \mathbb{C}$, power exponent $n \in \mathbb{N}$, and index $k \in \mathbb{Z}$ |

## Definition verdicts

- **Body:**
  - `convFourier a b k := ∑' j : ℤ, a j * b (k - j)` matches $(a * b)_k = \sum_{j \in \mathbb{Z}} a_j b_{k - j}$.
  - `delta0 := fun k ↦ if k = 0 then 1 else 0` matches $\delta_0$.
  - `convPow c 0 := delta0` and `convPow c (n + 1) := convFourier c (convPow c n)` matches $c^{*0} = \delta_0$ and $c^{*(n+1)} = c * c^{*n}$.
  - `expWiener c k := ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹) * convPow c n k` matches $(\exp^* c)_k = \sum_{n \ge 0} \frac{1}{n!}(c^{*n})_k$.
- **Carrier / type:** Maps on `ℤ → ℂ` returning `ℤ → ℂ` (`ℕ → ℤ → ℂ` for `convPow`), matching complex-valued sequences on $\mathbb{Z}$.
- **Well-definedness independent of representatives:** Functions `ℤ → ℂ` are canonical sequences without representative choices.
- **Characterization:** Exactly characterizes discrete convolution, its identity, iterated powers, and the exponential map in the Wiener algebra when the series are summable.
- **Arbitrary choice / junk values:** No `Classical.choose`. Non-summable `tsum`s return `0`, which is explicitly disclosed in `## Statement` and `## Fidelity`, noting that theorems using these definitions assume summability. `(Nat.factorial n : ℂ)` is always nonzero ($\ge 1$), so its inverse has no division by zero.
