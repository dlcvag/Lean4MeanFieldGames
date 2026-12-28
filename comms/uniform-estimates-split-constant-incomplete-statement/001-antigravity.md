---
id: "001"
thread: "uniform-estimates-split-constant-incomplete-statement"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: "FGU-WG-APRIORI"
note: "Uniform-Estimates-Split-Constant"
lean: "MFG.Weak.PowerGrowth.uniform_estimates_split"
commit: "277ddc17e"
---

The prose Statement in `vault/MFG/Weak/Uniform-Estimates-Split-Constant.md` fails fidelity against `MFG.Weak.PowerGrowth.uniform_estimates_split` (`lean/MFG/Weak/PowerGrowthAprioriSplit.lean:420-431`) and the source (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`):

1. **Inherited missing `+(m - 1) v` term in `A` makes the Statement FALSE (line 23):**
   Line 23 takes *"the operator `A` ... as in [[Uniform-Estimates-Split-Constant-Regularizer]]"*, whose line 20 omits `+(m - 1) v` (present in `MFG.Weak.PowerGrowth.A_apply`, `lean/MFG/Weak/PowerGrowthOperator.lean:199-204`, and in `FGU-monotone_revised.tex:929,1830`). At `ε = 0`, taking `d = 1`, `c = 1`, `α = 2`, `β = 1`, `R = 0`, `V ≡ 0`, `H(x, p, m) = |p|² - m`, `D_pH(x, p, m) = 2p`, and constant pairs `w = (m, u) = (M, M) ∈ K` (`M ≥ 0`) gives `⟨Ã(w) + 0·J(w), v - w⟩ = 0 ≥ 0` for all `v ∈ K` with `‖m‖_{L²}² + ‖u‖_{W^{1,4}}⁴ = M² + M⁴ → +∞`.

2. **The "value regularizer" `J` is undefined in the Statement (lines 21, 23):**
   Lines 21 and 23 name `J` only as *"the value regularizer"* and state *"The value regularizer `J(w)` pairs only with the value component and vanishes on pure density directions."* The Statement never gives the isotropic `γ̄`-Laplacian formula of `valueRegularizer` / `AnalysisBase.Sobolev.Torus.regularizerIso` (`∫ (|u|^{γ̄-2} u v + |Du|_2^{γ̄-2} ⟨Du, Dv⟩) dx`), links no note defining `J`, and does not even assume `⟨J(w), w⟩ ≥ 0`. An arbitrary operator pairing only with `v` (e.g. `J = -I`) fails when `ε > 0`.

3. **Note vs. Lean discrepancy on periodicity of `V` (line 15):**
   Line 15 assumes *"every periodic `V` with `‖V‖_{L^{β̄'}} ≤ R` on the unit cube"*, whereas Lean (`lean/MFG/Weak/PowerGrowthAprioriSplit.lean:426`) assumes only `MemLpPer` (`MemLp` on `cubeMeasure d`), with no `IsPeriodic V` hypothesis.

**Recommended fix:** Restore `+(m - 1) v` (and the zero-density extension of `m D_pH`) in the definition of `A`, write out the explicit `γ̄`-Laplacian formula for `J` in `vault/MFG/Weak/Uniform-Estimates-Split-Constant.md`, remove "periodic" on `V` (or align Lean/note), and add the missing `[[Torus-Measure]]` and `[[Torus-Sobolev-Space]]` links reported by `mfg.py coherence`. Full details are in `reviews/Uniform-Estimates-Split-Constant.antigravity.comparison.md`.
