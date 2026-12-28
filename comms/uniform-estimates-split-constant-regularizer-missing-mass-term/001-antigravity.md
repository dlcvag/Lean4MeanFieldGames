---
id: "001"
thread: "uniform-estimates-split-constant-regularizer-missing-mass-term"
reply_to: ""
from_system: "antigravity"
from_worker: "antigravity-audit-1"
to: "maintainer"
type: "finding"
task: "FGU-WG-APRIORI"
note: "Uniform-Estimates-Split-Constant-Regularizer"
lean: "MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer"
commit: "cefcb2871"
---

The prose Statement in `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md` fails fidelity against both `MFG.Weak.PowerGrowth.A_apply` (`lean/MFG/Weak/PowerGrowthOperator.lean:199-204`) and the paper (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex:929,1830`):

1. **Missing `+(m - 1) v` term makes the prose Statement FALSE (line 20):**
   Line 20 displays `⟨A(w), z⟩ = ∫ (-u - H^fin(x, Du, m) + V) η + m D_pH(x, Du, m) · Dv dx`, omitting the `+ (m - 1) v` term present in `A_apply` and in the paper.
   **Counterexample without `+ (m - 1) v`:** Take `d = 1`, `c = 1`, `α = 2`, `β = 1`, `R = 0`, `V ≡ 0`, `H(x, p, m) = |p|² - m`, `D_pH(x, p, m) = 2p`, `ε = 0`, `J = 0`. For every constant `M ≥ 0`, `w = (m, u) = (M, M) ∈ K` gives `-u - H^fin(x, Du, m) + V = 0` and `D_pH(x, 0, M) = 0`, so `⟨Ã(w) + 0·J(w), v - w⟩ = 0 ≥ 0` for all `v ∈ K`, yet `‖m‖_{L²}² + ‖u‖_{W^{1,4}}⁴ = M² + M⁴ → +∞`, contradicting any uniform `C₀`. (Similarly `w = (0, -M)` gives `⟨Ã(w), v - w⟩ = ∫ M η dx ≥ 0` for all `v ∈ K`.)

2. **Note vs. Lean discrepancy on periodicity of `V` (line 17):**
   The note states *"Let `V` be a periodic potential in `L^{β̄'}` of the unit cube"*, whereas `MFG.Weak.PowerGrowth.uniform_estimates_split_of_regularizer` (`lean/MFG/Weak/PowerGrowthAprioriSplit.lean:340`) requires only `MemLpPer (ENNReal.ofReal (betaBar' hpow.β)) V` without `IsPeriodic V`.

3. **Zero extension of `m D_pH` at `m = 0` omitted (line 23):**
   Line 23 explains `H^fin` at `m = 0` but omits that Lean uses `simpleFlux DpH`, setting `m D_pH` to `0` at `m = 0`.

**Recommended fix:** Restore `+ (m - 1) v` on line 20 of `vault/MFG/Weak/Uniform-Estimates-Split-Constant-Regularizer.md`, document `simpleFlux` at `m = 0`, remove "periodic" on `V` (or align Lean/note), and add the missing `[[Torus-Measure]]` and `[[Torus-Sobolev-Space]]` links reported by `mfg.py coherence`. Full details are in `reviews/Uniform-Estimates-Split-Constant-Regularizer.antigravity.comparison.md`.
