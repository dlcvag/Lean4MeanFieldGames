# Fidelity audit: `Power-Growth-Boundary-Extensions`

- **Note:** `vault/MFG/Systems/Power-Growth-Boundary-Extensions.md`
- **Lean declarations (2):**
  - `MFG.Systems.PowerGrowth.simpleFlux` (`lean/MFG/Spec/Systems/PowerGrowth.lean:124–127`)
  - `MFG.Systems.PowerGrowth.Hfin` (`lean/MFG/Spec/Systems/PowerGrowth.lean:132–134`)
- **Challenge:** none (library specification definitions in `Spec/`)
- **Fingerprint:** `61aace652dd8c5eb739952db3e3b5fa50f930005e58ec6d36640418e820eed6f`
- **Source:** Rita Ferreira, Diogo Gomes, and Melih Üçer, *Solving Mean-Field Games with Monotonicity Methods in Banach Spaces* (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, hypotheses `(H2)` (`a:Hat0`, lines 383–396) and `(H3)` (`a:mDpHat0`, lines 398–413), Remark `rmk:cxty` (lines 432–443), and Remark `rmk:implied-a` (lines 495–509)), moved unchanged into `Spec/` on 12 December 2026 (`docs/SPEC_CHANGES.md`).

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex` (lines 379–443 and 495–509):
- Starting from a Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ and its momentum gradient $D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}^d$:
  - **Hypothesis `(H2)` (`a:Hat0`) and Remark `rmk:cxty`:** Under monotonicity (`onH.monotone`), $m \mapsto H(x, p, m)$ is nonincreasing on $\mathbb{R}^+ = (0, \infty)$ for a.e. $x \in \mathbb{T}^d$ and all $p \in \mathbb{R}^d$, so $\lim_{m \to 0^+} H(x, p, m) = \sup_{m > 0} H(x, p, m) \in \mathbb{R} \cup \{+\infty\}$ exists, defining $\widetilde{H}(x, p, m) = H(x, p, m)$ for $m > 0$ and $\widetilde{H}(x, p, 0) = \sup_{m > 0} H(x, p, m)$. Under `onH.powergrowth` + `onH.monotone`, $H(x, p, m)$ is uniformly bounded above as $m \to 0^+$, so $\widetilde{H}(x, p, 0)$ is finite in $\mathbb{R}$.
  - **Hypothesis `(H3)` (`a:mDpHat0`) and Remark `rmk:implied-a`:** Under `onH.powergrowth` ($\lvert D_p H(x, p, m) \rvert \le C(\lvert p \rvert^{\alpha - 1} + m^{\beta - \beta/\alpha} + 1)$ with $\alpha > 1, \beta > 0$), $\lim_{m \to 0^+} m D_p H(x, p, m) = 0$, so the continuous flux extension $J : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}_0^+ \to \mathbb{R}^d$ is $m D_p H(x, p, m)$ for $m > 0$ and $0$ at $m = 0$.

## Binder and hypothesis audit

Every binder of `MFG.Systems.PowerGrowth.simpleFlux` (`lean/MFG/Spec/Systems/PowerGrowth.lean:124–127`) and `MFG.Systems.PowerGrowth.Hfin` (`lean/MFG/Spec/Systems/PowerGrowth.lean:132–134`) is listed below (neither uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `d` | `{d : ℕ}` (`simpleFlux`, `Hfin`) | source | Spatial dimension $d$ of $\mathbb{T}^d$ and $\mathbb{R}^d$, lifted via `Point d = Fin d → ℝ` (includes $d = 0$). |
| `DpH` | `(DpH : Point d → Point d → ℝ → Point d)` (`simpleFlux`) | source | Momentum gradient $D_p H(x, p, m)$ of `(H1)`/`(H3)`. |
| `H` | `(H : Point d → Point d → ℝ → ℝ)` (`Hfin`) | source | Hamiltonian $H(x, p, m)$ of `(H1)`/`(H2)`. |
| `x` | `(x : Point d)` (`simpleFlux`, `Hfin`) | source | Spatial point $x \in \mathbb{R}^d$ (lifted from $\mathbb{T}^d$). |
| `p` | `(p : Point d)` (`simpleFlux`, `Hfin`) | source | Momentum vector $p \in \mathbb{R}^d$. |
| `m` | `(m : ℝ)` (`simpleFlux`, `Hfin`) | source | Density $m$, totalized to $\mathbb{R}$ (positive density $m > 0$, boundary $m = 0$, extended constantly for $m < 0$). |

No `excess` hypotheses appear.

## Separate definition verdicts (`simpleFlux`, `Hfin`)

1. **Body — PASS:**
   - `simpleFlux DpH x p m := if 0 < m then m • DpH x p m else 0`: matches Remark `rmk:implied-a` verbatim on $[0, \infty)$ and extends by `0` on $(-\infty, 0]$.
   - `Hfin H x p m := if 0 < m then H x p m else sSup (H x p '' Set.Ioi 0)`: matches `(H2)` + Remark `rmk:cxty` verbatim on $[0, \infty)$ whenever $\{H(x, p, m') : m' > 0\}$ is bounded above (proved a.e. under `HypothesisMonotone` and `HypothesisPowerGrowth` in `hamiltonian_bddAbove`), and extends constantly for $m \le 0$.
2. **Carrier / type — PASS:**
   - `simpleFlux` returns `Point d` and `Hfin` returns `ℝ`, both total functions on `Point d × Point d × ℝ`. Taking values in `ℝ` (rather than `ℝ ∪ {+∞}`) and extending constantly to `m < 0` are cleanly suited to the power-growth setting and explicitly disclosed in `## Statement` (line 23) and `## Fidelity` (line 36).
3. **Well-defined independently of representatives — PASS:**
   - Direct pointwise functions with no quotient or representative choice. When `H` and `DpH` are $\mathbb{Z}^d$-periodic in `x` for `m > 0`, both `Hfin H · p m` and `simpleFlux DpH · p m` are $\mathbb{Z}^d$-periodic in `x` for all `m : ℝ`.
4. **Characterizes what the source means — PASS (for the power-growth setting, with disclosed totalization):**
   - Under `HypothesisMonotone H DpH` and `HypothesisPowerGrowth H DpH`, `simpleFlux` and `Hfin` coincide a.e. on $\mathbb{R}^d \times [0, \infty)$ with the paper's extensions $J$ and $\widetilde{H}$ of `(H2)`–`(H3)`, as proved by `hamiltonian_bddAbove`, `tendsto_hamiltonian_zero`, `tendsto_flux_zero`, `continuousOn_Hfin`, and `continuousOn_simpleFlux` in `lean/MFG/Systems/PowerGrowthBoundary.lean` (all seven theorems cited in `## Behaviour` exist with the exact stated names). Both the name (`simpleFlux` in `MFG.Systems.PowerGrowth`) and `## Fidelity` accurately scope this to the power-growth hypotheses (not singular congestion).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Neither definition uses `Classical.choose`.
   - `sSup (H x p '' Set.Ioi 0)` is Mathlib's `csSup` on `ℝ`: the image `H x p '' Set.Ioi 0` is always nonempty (`1 > 0`), and `csSup` returns `0` only if the image is not bounded above. Both the Lean docstring (`PowerGrowth.lean:129–131`) and `vault/MFG/Systems/Power-Growth-Boundary-Extensions.md` (lines 23 and 31) explicitly disclose this convention and note that `hamiltonian_bddAbove` rules it out a.e. under the power-growth and monotonicity hypotheses.
   - Constant values for `m < 0` are transparently documented and unused by downstream operators on nonnegative densities `K`.

## Vault note and mechanical `mfg.py coherence` check

- `vault/MFG/Systems/Power-Growth-Boundary-Extensions.md` matches both Lean definitions, links `[[Power-Growth-Coordinate-Setting]]`, cites FGU 2025 `(H2)`, `(H3)`, and Remark `rmk:cxty`, and accurately lists the boundary theorems in `MFG.Systems.PowerGrowthBoundary`.
- `mfg.py coherence` reports `1401 notes, 0 problems` with zero mechanical warnings and no zero-argument `Prop` in the closure of `Power-Growth-Boundary-Extensions`.
