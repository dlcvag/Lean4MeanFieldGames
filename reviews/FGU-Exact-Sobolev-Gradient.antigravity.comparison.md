Verdict: PASS

# Audit comparison: `FGU-Exact-Sobolev-Gradient`

- **Note:** `vault/Papers/FerreiraGomesUcer2025/FGU-Exact-Sobolev-Gradient.md`
- **Lean declarations:** `StationaryMFGExact.SmoothPeriodic`, `.mk`, `.toFun`, `.gradient`, `StationaryMFGExact.HasSobolevGradient`, `.mk`
- **File:** `examples/FerreiraGomesUcer2025/Challenges/Papers/FerreiraGomesUcer2025/Exact.lean:60-79` (and `Spec/Exact.lean`)
- **Source:** `ferreiraSolvingMeanFieldGames2025`, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Section 1–2 (`def:strong`, `def:weak`, lines 261–302, 360–368)
- **System / worker:** `antigravity` / `antigravity-audit-1`

## Premises from the source (written before checking the Lean)

On the $d$-dimensional torus $\mathbb{T}^d$ (represented by the unit cube $Q = [0, 1)^d$ with Lebesgue measure):
- A test function $\varphi \in C^\infty(\mathbb{T}^d)$ is a smooth $\mathbb{Z}^d$-periodic function $\varphi : \mathbb{R}^d \to \mathbb{R}$, with classical partial derivatives $\partial_i \varphi(x) = D\varphi(x)(e_i)$.
- For $1 \le p \le \infty$, a function $u \in W^{1,p}(\mathbb{T}^d)$ with weak gradient $Du$ satisfies $u \in L^p(Q)$, $D_i u \in L^p(Q)$ for all $i \in \{1, \dots, d\}$, and $\int_Q D_i u \, \varphi \, dx = -\int_Q u \, \partial_i \varphi \, dx$ for every $\varphi \in C^\infty(\mathbb{T}^d)$ and every $i$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (all declarations) | ruled (plan.md section 14) | Arbitrary dimension `d ∈ ℕ`, including `d = 0` |
| `SmoothPeriodic.toFun : Field d` | source | Underlying function `φ : ℝ^d → ℝ` |
| `SmoothPeriodic.smooth : ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) toFun` | source | `C^∞` smoothness on `ℝ^d` |
| `SmoothPeriodic.periodic : IsPeriodic toFun` | source | `ℤ^d`-periodicity |
| `SmoothPeriodic.gradient (φ : SmoothPeriodic d)` | source | Classical partial derivatives `fderiv ℝ φ.toFun x (Pi.single i 1)` |
| `(p : ℝ≥0∞)` (`HasSobolevGradient`) | standing | Integrability exponent (note and theorems restrict to `1 ≤ p ≤ ∞`; total type allows `ℝ≥0∞`) |
| `(u : Field d)` (`HasSobolevGradient`) | source | Function `u` |
| `(Du : Gradient d)` (`HasSobolevGradient`) | source | Weak gradient field `Du` |
| `HasSobolevGradient.function_memLp` | source | `u ∈ L^p(Q)` (`cubeMeasure d`) |
| `HasSobolevGradient.gradient_memLp` | source | `D_i u ∈ L^p(Q)` for every `i : Fin d` |
| `HasSobolevGradient.integration_by_parts` | source | Periodic integration by parts against all `φ ∈ SmoothPeriodic d` and all `i : Fin d` |

## Separate verdicts for the definitions

1. **Body:** `SmoothPeriodic` captures `C^∞(𝕋^d)` exactly, `SmoothPeriodic.gradient` is the classical gradient (since `φ` is `C^∞`, `fderiv` never hits its fallback `0`), and `HasSobolevGradient` captures `u ∈ W^{1,p}(𝕋^d)` with weak gradient `Du` via periodic integration by parts (preventing jumps across opposite faces of the cube).
2. **Carrier / type:** `SmoothPeriodic d : Type` is a record of a smooth periodic function; `HasSobolevGradient` is a `Prop`-valued structure.
3. **Well-definedness independent of representatives:** `MemLp` and the integrals use `cubeMeasure d`, so modifying `u` or `Du` on a null set of `UnitCube d` or anywhere outside `UnitCube d` preserves `HasSobolevGradient`.
4. **Characterization vs consistency:** For `1 ≤ p ≤ ∞`, `HasSobolevGradient p u Du` characterizes `u ∈ W^{1,p}(𝕋^d)` with weak gradient `Du` (and `MemLp` of each component is equivalent to `MemLp` of `euclNorm (Du ·)` since `d` is finite).
5. **Arbitrary choices / junk values:** For `p ≥ 1`, since `cubeMeasure d` has total mass `1` and `φ, ∂_i φ` are continuous and periodic (hence bounded), both `D_i u * φ` and `u * ∂_i φ` are genuinely integrable, so the Bochner integrals never hit `0` by non-integrability. As the note documents in `## Fidelity`, `HasSobolevGradient` accepts `p < 1` in Lean's total type, but every theorem using it applies it only at `p ≥ 1` (`1`, `⊤`, and `α(β+1)/β > 1`).

## Checks

- **Vacuity:** Non-vacuous (e.g., constant functions with `Du = 0`, or smooth periodic functions with classical gradient).
- **Mechanical warnings:** `mfg.py coherence` reports `coherence: 1874 notes, 0 problems` with no warnings for `FGU-Exact-Sobolev-Gradient`.
