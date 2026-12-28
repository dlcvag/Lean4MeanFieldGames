Verdict: PASS

# Audit comparison: `GU-Distributional-HJ`

- **Note:** `vault/Papers/GomesUcer2026/GU-Distributional-HJ.md`
- **Lean declarations:** `TimeDependentMFGChallenge.HJDistributional`, `.mk`
- **File:** `examples/GomesUcer2026/Challenges/Papers/GomesUcer2026/Supplementary.lean:434-440` (and `Spec/Supplementary.lean`)
- **Source:** `gomesExistenceStructureFirstOrder2026`, `literature/papers/GomesUcer2026/main.tex`, Definition 1.1 (`def.strong.sol`, `def:hjb-strong`, lines 252–264)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

In Definition 1.1 (`def:hjb-strong`, lines 252–264), for a pair $(m, u) \in L^1(Q; \mathbb{R}_0^+) \times BV(Q)$ on the open cylinder $Q = (0, T) \times \mathbb{T}^d$, the inequality $-u_t + H(t, x, Du, m) \le 0$ is understood in the sense of distributions on $Q$: for every nonnegative test function $\varphi$ with compact support in $Q = (0, T) \times \mathbb{T}^d$,
$$\int_Q H(t, x, Du, m) \, \varphi \, dx \, dt \le \int_Q \varphi \, du_t,$$
with $H(\cdot, Du, m)$ integrable (tacitly assumed in the paper so that it defines a distribution).

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `(T : ℝ)` | source | Time horizon `T` (used at `T > 0` in `hjDistributional_iff`) |
| `(H : SpaceTime d → Point d → ℝ → ℝ)` | source | Hamiltonian `H` |
| `(m : STField d)` | source | Density `m` |
| `(Du : STGradient d)` | source | Spatial weak gradient `Du` |
| `(ν : SignedMeasure (SpaceTime d))` | source | Finite signed measure representing `u_t` |
| `HJDistributional.integrable` | ruled (docs/SPEC_CHANGES.md, 26 Dec 2026) | Explicit `Integrable (H · Du m) (cylMeasure T d)` prevents non-integrable `0` fallback and makes `H` a distribution |
| `HJDistributional.le` (`φ : TestFunction d`, `0 ≤ φ`, `∃ a b, 0 < a ∧ b < T ∧ ...`) | source | Distributional inequality against nonnegative spatially periodic `C^1` tests supported in `[a, b] × 𝕋^d ⊂ (0, T) × 𝕋^d` |

## Separate verdicts for the definitions

1. **Body:** Requires `Integrable (fun z => H z (Du z) (m z)) (cylMeasure T d)` and `∫ z, H z (Du z) (m z) * φ z ∂(cylMeasure T d) ≤ integralSigned ν φ.toFun` for every nonnegative spatially periodic `C^1` test `φ` whose support lies in `[a, b] × ℝ^d` with `0 < a` and `b < T`. Since `𝕋^d` is compact, staying strictly away from `t = 0` and `t = T` is exact compact support in `(0, T) × 𝕋^d`.
2. **Carrier / type:** `Prop`-valued structure parameterized by `T, H, m, Du, ν`.
3. **Well-definedness independent of representatives:** Both `integrable` and the left-hand integral use `cylMeasure T d`, so changing `H, m, Du` on a null set of `Q` or outside `Q` preserves the predicate.
4. **Characterization vs consistency:** Because both sides are continuous for uniform convergence on `[a, b] × 𝕋^d` (using `Integrable (H · Du m)` and finiteness of `ν`), testing against `C^1` functions gives the exact same inequality as testing against `C^∞` functions by mollification (documented in `## Fidelity`).
5. **Arbitrary choices / junk values:** None. `φ` is continuous and periodic on `[0, T] × ℝ^d` (hence bounded on `Q` and compactly supported in `[a, b]`), and `H(·, Du, m)` is integrable on `Q`, so the left-hand Bochner integral is genuine; for `ν` carried by `Q` (finite signed measure), both parts of `integralSigned ν φ` are finite genuine integrals.

## Checks

- **Vacuity:** Non-vacuous (e.g., `H = 0`, `ν = 0`).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `GU-Distributional-HJ`.
