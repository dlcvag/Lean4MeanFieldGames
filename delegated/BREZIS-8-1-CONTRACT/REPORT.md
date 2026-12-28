# Report: BREZIS-8-1-CONTRACT

## Notes and challenges written

### Vault notes (`vault/AnalysisBase/Sobolev/`)
All five proposed notes were written, all without a `challenge` field because every theorem in `lean/AnalysisBase/Sobolev/IntervalBanach.lean` depends on definitions outside `Spec/` and `Interface/`:
- `Interval-Sobolev-Space.md` (`definition`, covering `W1p`, `weakDerivGraph`, `Ambient`, `HasWeakDeriv`, `C1Test`, `value`, `weakDeriv`, `ofWeakDeriv`, `testPairing`, and their basic characterization/uniqueness lemmas)
- `Interval-Sobolev-Completeness.md` (`theorem`, `weakDerivGraph_isClosed`, `w1p_complete`)
- `Interval-Sobolev-Reflexivity.md` (`theorem`, `reflexive`)
- `Interval-Sobolev-Separability.md` (`theorem`, `separableSpace`)
- `Interval-H1-Hilbert-Space.md` (`theorem`, covering `h1Graph_isClosed`, `h1_complete`, `h1_separableSpace`, `H1.norm_eq`, `H1.inner_eq`, `H1.value_equivW1p`, `H1.weakDeriv_equivW1p`, and the `H1` carrier definitions)

### Challenge files
- **None created.** `Challenges/AnalysisBase/Sobolev/IntervalBanach.{lean,json}` was not created because every public theorem/instance in `lean/AnalysisBase/Sobolev/IntervalBanach.lean` references definitions living outside `Spec/` and `Interface/` (and `tools/lean/CheckChallenge.lean` rejects empty `theorem_names`).

## Definitions blocking challenges

All carrier and predicate definitions in `lean/AnalysisBase/Sobolev/IntervalBanach.lean` live outside `Spec/` and `Interface/`:
- `AnalysisBase.Sobolev.Interval.C1Test`, `instCoeFunC1Test`, `HasWeakDeriv`, `testPairing`, `Ambient`, `weakDerivGraph`, `W1p`, `value`, `weakDeriv`, `ofWeakDeriv`
- `AnalysisBase.Sobolev.Interval.H1Ambient`, `h1Graph`, `H1`, `H1.value`, `H1.weakDeriv`, `H1.equivW1p`

These block every theorem/instance in the module (`HasWeakDeriv.integrableOn_mul`, `hasWeakDeriv_congr`, `hasWeakDeriv_Ioo_iff`, `HasWeakDeriv.unique`, `norm_eq`, `mem_weakDerivGraph_iff`, `hasWeakDeriv`, `value_ofWeakDeriv`, `weakDeriv_ofWeakDeriv`, `value_injective`, `weakDerivGraph_isClosed`, `w1p_complete`, `reflexive`, `separableSpace`, `H1.value_equivW1p`, `H1.weakDeriv_equivW1p`, `H1.norm_eq`, `H1.inner_eq`, `h1Graph_isClosed`, `h1_complete`, `h1_separableSpace`). Moving the definitions into `AnalysisBase.Spec.Sobolev.Interval` will enable the challenge.

## Results left out / unlisted headline results / build verification

- **Results left out from notes:** None. All five proposed notes were written and cover every public declaration in `lean/AnalysisBase/Sobolev/IntervalBanach.lean`.
- **Unlisted headline results:** None.
- **Challenge modules built:** None (no challenge module was created).

## Vacuity, fidelity, and uncertainties

- **Vacuity:** None of the definitions or theorems are vacuous:
  - All hypotheses are satisfiable (e.g., $I = (0, 1)$, $p = 2$).
  - `C1Test` requires `ContDiff ℝ 1`, so `deriv φ` is always classical.
  - `HasWeakDeriv` explicitly requires `LocallyIntegrableOn` for both $u$ and $g$, and `HasWeakDeriv.integrableOn_mul` certifies Bochner integrability of both $u \varphi'$ and $g \varphi$.
  - `H1.inner_eq` explicitly asserts `Integrable` for $u v + u' v'$ alongside the integral formula.
- **Fidelity differences from Brezis (2011), §8.2 and Proposition 8.1 (pp. 202–204):**
  - `W1p I p` is defined directly as the weak-derivative graph in `WithLp 1 (Lp ℝ p × Lp ℝ p)` (matching Brezis's sum norm) and `H1 I` as the corresponding graph in `WithLp 2 (Lp ℝ 2 × Lp ℝ 2)` (with `H1.equivW1p` giving the topological linear isomorphism to `W1p I 2`).
  - The domain is an arbitrary `I : Set ℝ`, with `IsOpen I` explicitly assumed where needed (`HasWeakDeriv.unique`, `value_injective`).
- **Uncertainties:** None.
