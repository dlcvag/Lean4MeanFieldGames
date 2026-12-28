Verdict: PASS
Rechecked on 20 December 2026; Lean definitions are unchanged, and the note and docstrings were updated under owner ruling ST9 (`docs/SPEC_CHANGES.md`, 20 Dec 2026) to state the exact domains of `linearClosedSpan` (`Y_s ∈ L²(P)` for every `s`) and `innovation` (a.s. locally integrable paths of `G X̂`, with Bochner `0` fallback otherwise).

# Fidelity audit: `Linear-Filtering-Innovation-Process`

**Note:** `vault/AnalysisBase/Stochastic/Linear-Filtering-Innovation-Process.md`
**Definition file:** `lean/AnalysisBase/Spec/Stochastic/LinearFilteringInnovation.lean`
**Declarations:** `AnalysisBase.Stochastic.linearClosedSpan`, `AnalysisBase.Stochastic.IsFilteringEstimate`, `AnalysisBase.Stochastic.IsFilteringEstimate.mk`, `AnalysisBase.Stochastic.innovation`
**Source:** Øksendal (6th edition, `MR2001996`), Section 6.2, Steps 1 and 2, (6.2.12), printed pp. 88, 92, 94.
**Audit:** independent audit by `antigravity-audit-1` (`--system antigravity`).

## Source premises and quantifiers (reconstructed first)

In Section 6.2 (printed pp. 88, 92, 94):

- `ℒ(Y, t)` is the closure in `L^2(P)` of linear combinations `c_0 + c_1 Y_{s_1} + ... + c_k Y_{s_k}` with `s_j ≤ t`, `c_j ∈ ℝ`.
- The estimate is `X̂_s = P_{ℒ(Z, s)}(X_s)` (an `L^2(P)` class for each `s`), integrated in `s` via a jointly measurable version.
- The innovation process is `N_t = Z_t - ∫_0^t G(s) X̂_s ds` (6.2.12), using linearity `P_{ℒ(Z, s)}(G(s) X_s) = G(s) X̂_s`.

## Lean definitions reviewed

```lean
noncomputable def linearClosedSpan (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (t : ℝ≥0) :
    Submodule ℝ (Lp ℝ 2 P) :=
  (Submodule.span ℝ {W : Lp ℝ 2 P | (W : Ω → ℝ) =ᵐ[P] (fun _ ↦ (1 : ℝ)) ∨
    ∃ s ≤ t, (W : Ω → ℝ) =ᵐ[P] Y s}).topologicalClosure

structure IsFilteringEstimate (X Z Xhat : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : Measurable (Function.uncurry Xhat)
  ae_eq_starProjection : ∀ T : ℝ≥0, ∀ᵐ s ∂(timeVolume 0 T), ∃ Y : Lp ℝ 2 P,
    (Y : Ω → ℝ) =ᵐ[P] X s ∧ ((linearClosedSpan Z P s).starProjection Y : Ω → ℝ) =ᵐ[P] Xhat s

noncomputable def innovation (Z Xhat : ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Z t ω - ∫ s, G s * Xhat s ω ∂(timeVolume 0 t)
```

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{Ω : Type*} {mΩ : MeasurableSpace Ω}` | typing | Ambient sample space and σ-algebra. |
| `(Y)`, `(X)`, `(Z)`, `(Xhat : ℝ≥0 → Ω → ℝ)` | ruled (docs/SPEC_CHANGES.md, 20 Dec 2026; ST9) | Processes indexed by `ℝ≥0` (square-integrability of `Y_s` and pathwise local integrability of `G X̂` are imposed by the linear filtering problem theorems, not the total definitions, per ST9). |
| `(P : Measure Ω)` | source | Measure of the probability space. |
| `(G : ℝ≥0 → ℝ)` | source | Observation drift matrix/scalar coefficient `G(s)`. |
| `(t : ℝ≥0)` | source | Time horizon `t ≥ 0`. |
| `IsFilteringEstimate.measurable` | standing | Joint measurability needed for pathwise time integration in (6.2.12). |
| `IsFilteringEstimate.ae_eq_starProjection` | source | For a.e. `s` on every `[0, T]`, `X̂_s` represents `P_{ℒ(Z, s)}(X_s)`. |

## Definition audit (five separate verdicts for each definition)

### `linearClosedSpan`

1. **Body:** Topological closure of `Submodule.span ℝ` of classes in `Lp ℝ 2 P` a.e. equal to `1` or to `Y s` for some `s ≤ t`. **PASS.**
2. **Carrier and type:** `Submodule ℝ (Lp ℝ 2 P)`, with a `HasOrthogonalProjection` instance provided right below it. **PASS.**
3. **Representative independence:** Defined via `=ᵐ[P]`, so invariant under modifying `Y s` on `P`-null sets. **PASS.**
4. **Characterization:** Exact Hilbert-space formalization of `ℒ(Y, t)` when every `Y_s ∈ L²(P)`, as clarified under ST9 (`docs/SPEC_CHANGES.md`, 20 Dec 2026). **PASS.**
5. **Arbitrary choice and junk values:** If some `Y s` is not in `L^2(P)`, it contributes no `W : Lp ℝ 2 P` (so square-integrable combinations of non-`L^2` slices may be omitted); theorems supply `Y_s ∈ L^2(P)`, and the note explicitly states this domain per ST9. No `Classical.choose`. **PASS.**

### `IsFilteringEstimate` (and `IsFilteringEstimate.mk`)

1. **Body:** Requires `Measurable (Function.uncurry Xhat)` and `ae_eq_starProjection` for a.e. `s ∈ [0, T]` for every `T`. **PASS.**
2. **Carrier and type:** `Prop`-valued predicate on `(X, Z, Xhat, P)`. **PASS.**
3. **Representative independence:** Stated with `=ᵐ[P]` and `∀ᵐ s ∂(timeVolume 0 T)`. **PASS.**
4. **Characterization:** Exact notion of a jointly measurable version of `s ↦ P_{ℒ(Z, s)}(X_s)` suitable for pathwise integration in (6.2.12). **PASS.**
5. **Arbitrary choice and junk values:** None (existence is proved in `Linear-Filtering-Innovation`). **PASS.**

### `innovation`

1. **Body:** `Z t ω - ∫ s, G s * Xhat s ω ∂(timeVolume 0 t)` matches (6.2.12). **PASS.**
2. **Carrier and type:** Real-valued process `ℝ≥0 → Ω → ℝ`. **PASS.**
3. **Representative independence:** Unchanged on a.e. modifications of `Xhat` in `s`; inherits `Z t ω` pointwise. **PASS.**
4. **Characterization:** Exact transcription of (6.2.12) using `P_{ℒ(Z, s)}(G(s) X_s) = G(s) X̂_s` on the domain where `s ↦ G(s) X̂_s(ω)` is locally integrable a.s., as clarified under ST9 (`docs/SPEC_CHANGES.md`, 20 Dec 2026). **PASS.**
5. **Arbitrary choice and junk values:** Bochner integral returns `0` (so `innovation` takes the fallback value `Z t ω`) if `s ↦ G s * Xhat s ω` is not integrable on `[0, t]`; theorems supply `IsLinearFilteringProblem` and `IsFilteringEstimate`, ensuring integrability a.s. (explicitly disclosed in Statement, Behaviour, Fidelity, and docstring per ST9). **PASS.**

## Fidelity section check

The note's Statement, Behaviour, and Fidelity sections accurately document all three definitions, the exact domains of `linearClosedSpan` and `innovation` (ST9), the a.e.-in-`s` version, pulling `G(s)` outside the projection, and the Bochner `0` fallback outside the linear filtering setting.

## Verdict

PASS. All declarations faithfully formalize Øksendal's Section 6.2 definitions (`ℒ(Y, t)`, `X̂`, and (6.2.12)).
