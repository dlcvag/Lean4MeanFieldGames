# Fidelity Audit Comparison: Global-Characteristic

- **Note:** `Global-Characteristic` (`vault/PDEBase/HamiltonJacobi/Global-Characteristic.md`)
- **Lean declaration:** `PDEBase.HamiltonJacobi.IsGlobalCharacteristic`
- **Spec file:** `lean/PDEBase/Spec/HamiltonJacobi/Characteristics.lean` (lines 74–81)
- **Fingerprint:** `ee3b4946bda0e6ae90711d59faf42b49b6ae1d8dcca996c94c69ad919a47b291`
- **Source:** `literature/books/Tran2021/appendix-2d-rate.tex`, display `global-chara` (lines 44–54) and Lemma G.2 (lines 124–162); `docs/SPEC_CHANGES.md` (13 December 2026).
- **Auditor:** `antigravity` (`antigravity-audit-1`)

Verdict: PASS
Rechecked on 13 December 2026 (following commit `02dc1dc6c` on `fix/tran-objections-b` and `docs/SPEC_CHANGES.md` of 13 December 2026): `IsGlobalCharacteristic` gained `Continuous (fun t => gradient v (ξ t))` (capturing Tran's "`v` is `C¹` along `ξ`") and `DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t))` (blocking Mathlib's `gradient = 0` junk value at non-differentiable points of `H(y, ·)`), and `vault/PDEBase/HamiltonJacobi/Global-Characteristic.md` was updated to match verbatim.

## Premises from source

In `literature/books/Tran2021/appendix-2d-rate.tex` (lines 44–54, 124–162), given a Hamiltonian `H(y, q)`, momentum `p ∈ ℝⁿ` (`n = 2` in Appendix G), and cell-problem solution `v`, a curve `ξ : ℝ → ℝⁿ` is a global characteristic associated with `v` (at `p`) if `ξ` is `C¹` on `ℝ`, `v` is `C¹` along `ξ` (differentiable at every `ξ(t)` with `t ↦ Dv(ξ(t))` continuous), `D_p H(ξ(t), p + Dv(ξ(t)))` exists, and
`ξ'(t) = D_p H(ξ(t), p + Dv(ξ(t)))` for all `t ∈ ℝ`.

## Binder-by-binder and hypothesis comparison

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{n : ℕ}` | standing | Ambient Euclidean dimension `n` (`n = 2` in Appendix G; matches the rest of `Characteristics.lean` and `chapter-weakkam.tex:805`). |
| `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Hamiltonian `H(y, q)`. |
| `(p : EuclideanSpace ℝ (Fin n))` | source | Fixed momentum `p ∈ ℝⁿ`. |
| `(v : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Cell-problem solution / potential `v`. |
| `(ξ : ℝ → EuclideanSpace ℝ (Fin n))` | source | Candidate curve `ξ : ℝ → ℝⁿ` on all of `ℝ`. |

## Definition verdicts

1. **Body:**
   `IsGlobalCharacteristic H p v ξ` expands (`Characteristics.lean` lines 78–81) to:
   `ContDiff ℝ 1 ξ ∧ Continuous (fun t => gradient v (ξ t)) ∧ ∀ t : ℝ, DifferentiableAt ℝ v (ξ t) ∧ DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t)) ∧ deriv ξ t = gradient (H (ξ t)) (p + gradient v (ξ t))`.
   - `ContDiff ℝ 1 ξ` captures `ξ ∈ C¹(ℝ, ℝⁿ)` directly.
   - `DifferentiableAt ℝ v (ξ t)` together with `Continuous (fun t => gradient v (ξ t))` ensures `gradient v (ξ t)` is the true gradient `Dv(ξ(t))` at every `t ∈ ℝ` and varies continuously along `ξ` (implying `t ↦ v (ξ t)` is `C¹` by the chain rule, matching Tran's "`v` is `C¹` along `ξ`" at `appendix-2d-rate.tex:47` and the fundamental theorem of calculus calculation at line 93).
   - `DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t))` ensures `gradient (H (ξ t)) (p + gradient v (ξ t))` is the genuine gradient `D_p H(ξ(t), p + Dv(ξ(t)))`, blocking the `gradient = 0` junk value (for example, `H(y, q) = ‖q‖`, `p = 0`, `v = 0`, `ξ = 0` is now rejected).
   - `deriv ξ t = gradient (H (ξ t)) (p + gradient v (ξ t))` matches display `global-chara` (`appendix-2d-rate.tex:53`) identically for every `t ∈ ℝ`.

2. **Carrier / type:**
   Uses curried `H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ`, `EuclideanSpace ℝ (Fin n)` for `p` and curve values, and `ℝ → EuclideanSpace ℝ (Fin n)` for `ξ`, returning `Prop`. Idiomatic and consistent with `CellProblem.lean` and `Characteristics.lean`.

3. **Well-definedness independent of representatives:**
   - The domain of `ξ` is all of `ℝ`, so there is no artificial cutoff or extension representative.
   - When `H(·, q)` and `v` are `ℤⁿ`-periodic (standing torus setting), shifting `ξ ↦ ξ + k` (`k ∈ ℤⁿ`) preserves `ContDiff ℝ 1`, `deriv ξ`, `DifferentiableAt ℝ v (ξ t)`, `Continuous (fun t => gradient v (ξ t))`, `DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t))`, and `gradient (H (ξ t))`, so lifts of torus curves `ℝ → 𝕋ⁿ` behave equivariantly modulo `ℤⁿ`.

4. **Exact characterization vs consistency:**
   Characterizes Tran's global characteristics exactly (necessary and sufficient): every lifted projected Mather orbit under Appendix G's hypotheses (`H` `C²` away from `0` and strictly convex, `H(ξ(t), p + Dv(ξ(t))) = 1` on the unit level, and for `k > 1` differentiable at `0` with gradient `0` by `0 ≤ H(y, q) ≤ M ‖q‖^k`) satisfies all five clauses, and conversely every witness satisfies `ξ ∈ C¹`, `v` `C¹` along `ξ`, genuine differentiability of `H(ξ(t), ·)`, and the ODE `global-chara` everywhere on `ℝ`.

5. **Dependence on arbitrary choices / junk values:**
   - No `Classical.choose`.
   - `deriv ξ t` is guarded by `ContDiff ℝ 1 ξ`.
   - `gradient v (ξ t)` is guarded by `DifferentiableAt ℝ v (ξ t)`.
   - `gradient (H (ξ t)) (p + gradient v (ξ t))` is guarded by `DifferentiableAt ℝ (H (ξ t)) (p + gradient v (ξ t))`.
   - No junk values can enter the definition.

## Vacuity, source-vs-note, readability, and coherence

- **Vacuity check:** Satisfiable (take `H(y, q) = (1 / 2) * ‖q‖ ^ 2`, `v = 0`, `ξ(t) = x + t • p`) and not identically true (for that `H, v`, the constant curve `ξ(t) = x` fails when `p ≠ 0`; and `H(y, q) = ‖q‖`, `p = 0`, `v = 0`, `ξ = 0` now fails `DifferentiableAt ℝ (H (ξ t))`).
- **Source vs note:** `vault/PDEBase/HamiltonJacobi/Global-Characteristic.md` (`summary`, `## Statement`, and `## Fidelity`) matches `Characteristics.lean:74-81` accurately, including the new continuity and `H`-differentiability clauses and the counterexample `H(y, q) = ‖q‖` they exclude.
- **Readability:** Clear, concise Lean matching Mathlib calculus conventions.
- **Coherence:** `python3 tools/mfg.py coherence` passed (`1517 notes, 0 problems`; no mechanical warnings).

Verdict: PASS
