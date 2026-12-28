# Cylinder-First-Order-HJB-Comparison: Claude's comparison

Verdict: PASS. The note states the classical comparison principle for first-order terminal-value Hamilton–Jacobi equations on `[0, T] × 𝕋^d`. It is the first-order analogue of GPV Proposition 3.1, proved by the same argument, which Evans's Lemma at the terminal time also supports. The statement is true for an arbitrary `H` (I sketch the proof below), the Lean matches the note, and the challenge matches the Lean verbatim. Its hypotheses don't exceed the source's: the combined inequality is weaker than the source's separate sub- and supersolution conditions. Requiring it at `t = T` follows from the source's hypothesis on `[0, T)` by continuity whenever `H` is continuous, as it is in the sources.

## Premises from the sources, written before reading the Lean

**Gomes–Pimentel–Voskanyan (2016), §3.1, Proposition 3.1 (Comparison principle), printed p. 19.**
- `u, v : Td × [0, T] → R` are classical solutions, smooth enough for the derivatives to exist. The text after the proof says "classical super and subsolutions".
- `u` satisfies `−u_t + H(x, Du) − Δu ≥ 0` and `v` satisfies `−v_t + H(x, Dv) − Δv ≤ 0` on `Td × [0, T)`, with `u ≥ v` at `t = T`. The conclusion is `u ≥ v` on `Td × [0, T)`.
- `H = H(x, p)` is the Hamiltonian of equation (3.1), with no hypothesis on it in the statement.
- The proof perturbs `u` by a term in `δ` and takes the minimum of `u_δ − v` over `Td × [0, T)`. At an interior minimum `Du_δ = Dv`, so the `H` terms cancel, `u_δ,t ≥ v_t` and `Δu_δ ≥ Δv`, which contradicts the strict inequality. No assumption on `H` is used.

**Evans (2010), §10.2, Lemma (Extrema at a terminal time), printed p. 586, and §10.3.3, Remark (iii), printed p. 597.**
- The setting is first-order, `u_t + H(Du, x) = 0`, with viscosity solutions on `Rⁿ × (0, T]`.
- The Lemma allows the extremum to be at `t₀ = T`.
- Remark (ii) and (iii) on p. 597 treat the terminal-value problem `u_t + H = 0`, `u = g` at `t = T`, with the inequalities reversed, and its equivalence with an initial-value problem under `t ↦ T − t`.
- These are supporting citations: they place the result in the first-order terminal-value setting.

## Comparison

**Source against note.** The note:
- drops the Laplacian, so it is the first-order case, which the note's Fidelity section says;
- lets `H` depend on `(t, x)`;
- merges the two inequalities into one, `−∂_t u₁ + H(·, Du₁) ≤ −∂_t u₂ + H(·, Du₂)`;
- concludes `u₁ ≤ u₂` on `[0, T] × 𝕋^d`.

Here `u₁` plays GPV's `v` (the subsolution) and `u₂` plays GPV's `u`. Given the source's `−v_t + H(Dv) ≤ 0 ≤ −u_t + H(Du)`, the note's merged hypothesis holds, so every instance of the source's statement in the first-order case is an instance of the note's. The conclusion includes `t = T` too, which is immediate from the terminal condition.

**Proof sketch, which I checked.** Suppose `u₁ − u₂ = ε > 0` at some `(t₁, y₁)` with `t₁ ∈ [0, T]`. Let `w = u₁ − u₂ − δ(T − t)`, with `0 < δ(T + 1) < ε`.
1. By periodicity and compactness, `w` attains its maximum over `[0, T] × ℝ^d` at some `(t₀, y₀)`. This maximum is at least `w(t₁, y₁) > 0`, while `w(T, ·) ≤ 0`, so `t₀ < T`.
2. Since `y₀` is an interior maximum in `y`, `Du₁ = Du₂` at `(t₀, y₀)`.
3. Because `t₀ < T` is a maximum over `[t₀, T]`, the right derivative gives `∂_t u₁ − ∂_t u₂ + δ ≤ 0` there.
4. The `H` terms are evaluated at the same `((t₀, x₀), p)`, so they cancel. The hypothesis then gives `−∂_t u₁ ≤ −∂_t u₂`, that is `∂_t u₁ − ∂_t u₂ ≥ 0`, which contradicts step 3 since `δ > 0`.

No property of `H` is needed, and the hypothesis is used only at `t₀ < T`.

**Note against Lean.**
- `C1PeriodicTest d` has three fields: `toFun : ℝ × ℝ^d → ℝ`, `contDiff : ContDiff ℝ 1 toFun`, and `periodic` (integer periods in `x` for every `t`, with `IsPeriodic` checked in `Spec/Domains/Torus.lean`).
- `timeDeriv` and `spaceDeriv i` are `fderiv` applied to `(1, 0)` and `(0, e_i)`. Since the field `contDiff` makes `toFun` `C¹`, these are genuine derivatives and not the junk 0.
- `toCylinder` evaluates on `ℝ × UnitAddTorus` through the measurable section `torusSection`, which is well defined by periodicity.
- The quantifier `∀ t ∈ Icc 0 T, ∀ x` matches the note.
- The challenge `Challenges.MFG.Uniqueness.TimeDependentComparison` has the same signature, and imports Mathlib and `AnalysisBase.Spec.Sobolev.Cylinder` only.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | The dimension of `Td`. |
| `T : ℝ`, `hT : 0 < T` | standing | GPV's horizon `[0, T]`, with `T > 0` (Evans §10.2 also fixes `T > 0`). |
| `H : ℝ × 𝕋^d → ℝ^d → ℝ` | ruled | plan.md section 14 (concrete MFG equations with clearly stated assumptions). It generalizes GPV's `H(x, p)` by letting it depend on `t`, as the MFG Hamilton–Jacobi equation needs (`H(x, p) − g(m(t, x))`). It is true with no assumption on `H`, by the sketch above, because the `H` terms are compared at the same point. |
| `u₁ u₂ : C1PeriodicTest d`, field `toFun` | typing | Represents functions on the cylinder by functions on `ℝ × ℝ^d`. A `C¹` function on `[0, T] × Td` extends to a `C¹` function on `ℝ × Td` by odd reflection about `t = 0` and `t = T` (`u(−t) := 2u(0) − u(t)`, and similarly at `T`), so nothing is lost. |
| field `contDiff` (`C¹`) | source | Classical solutions (GPV: "classical super and subsolutions"). First order needs only `C¹`. |
| field `periodic` | source | GPV's domain `Td`. |
| `hsub` on `Icc 0 T` | source | Implied by GPV's two inequalities on `[0, T)`. At `t = T` it follows by continuity of `t ↦ −∂_t u_k + H(x, Du_k)` for the source's continuous `H`. For a discontinuous `H` it is a slightly stronger hypothesis than needed, but the proof uses only `t₀ < T`, as the note's Fidelity section says. |
| `hT_le` | source | "u ≥ v at t = T". |
| `t`, `x` in the conclusion | source | "in Td × [0, T)", with `t = T` added trivially. |

**Vacuity.** The hypotheses are satisfiable, for example with `u₁ = u₂ = 0`, `H = 0` and `T = 1`. Non-trivial instances exist too, such as `u₂ = u₁ + c` with `c ≥ 0`. The derivatives are genuine, since the field `contDiff` excludes the junk `fderiv = 0`, and there are no integrals or divisions.

**Constants and witnesses.** None: it is a qualitative comparison.

**Readability.** Every hypothesis can be stated in standard mathematical language, and the note does so.

**Weak target.** It doesn't claim Evans's viscosity uniqueness theorem (§10.2, Theorem 1), and it doesn't claim GPV's second-order proposition: the note calls itself the first-order case. The classical `C¹` setting matches GPV's classical setting, so it is not a restricted case passed off as a stronger theorem.
