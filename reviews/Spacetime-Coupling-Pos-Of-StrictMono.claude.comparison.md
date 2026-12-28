# Spacetime-Coupling-Pos-Of-StrictMono: Claude's comparison

Verdict: PASS

A project lemma, tagged `project-lemma`, whose Fidelity section says plainly that no source prints it and that it is a sufficient condition, in the local case, for the kind of positivity GPV's (1.22) asks for, not a restatement of (1.22). I checked the statement (sketch below); it is true.

## Premises from the source, written before reading the Lean

**Gomes–Pimentel–Voskanyan (2016)**, §1.1.5, printed p. 13 (`literature/books/GomesPimentelVoskanyan2016.pdf`).
- (1.22): `∫ [F(x, m₁) − F(x, m₂)](m₁ − m₂) dx > 0` for every `m₁, m₂ ∈ P(R^d)` with `m₁ ≠ m₂` (non-local case; "the local case is analogous").
- Theorem 1.3 uses it for classical solutions on `T^d × [0,T]`, integrating the pairing over space and time.
- No statement deriving (1.22) from pointwise monotonicity of a local coupling is printed.

## Comparison

**Source against note.** In the local case `F(t, x, m(t,x))`, strict monotonicity of `r ↦ F(t,x,r)` is the standard sufficient condition for the spacetime form of (1.22). The note proves exactly this sufficient condition, for continuous periodic `m_k` that need not be probability densities, with the integral over `(0,T) × (0,1]^d`. Its Fidelity section says so.

**Note against Lean.** `IsPeriodic` is integer-lattice periodicity; `euclideanCell d = {x | ∀ i, x_i ∈ (0,1]}` with Lebesgue measure on `EuclideanSpace ℝ (Fin d)`; the integral is the iterated `∫_{(0,T)} ∫_{cell}`. Periodicity on `[0,T]`, joint continuity of `m₁`, `m₂`, `F`, strict monotonicity for `t ∈ (0,T)` and the existence of a point of difference in `[0,T] × R^d` are the note's four bullets verbatim. The challenge `Challenges.MFG.Uniqueness.TimeDependent` states the same signature.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | GPV's dimension. |
| `T : ℝ`, `hT : 0 < T` | source | The horizon of Theorem 1.3. |
| `F : ℝ → ℝ^d → ℝ → ℝ` | source | The local coupling `F(t, x, m)`. |
| `m₁ m₂ : ℝ → ℝ^d → ℝ` | ruled (plan.md section 14) | The two densities, generalized from probability densities to any real functions; the sketch uses no sign or normalization. |
| `hm₁_per`, `hm₂_per` | standing | Periodic setting of GPV (`T^d`), as functions on `R^d`. |
| `hm₁_cont`, `hm₂_cont` | standing | Classical solutions are continuous. |
| `hF_cont` | standing | Classical regularity of the coupling; used to pass from a.e. to pointwise. |
| `hF_mono` | source | The local, pointwise form of the Lasry–Lions strict monotonicity (1.22). |
| `hdiff` | source | `m₁ ≠ m₂`. |

**Proof sketch, which I checked.** The integrand `g = (F(t,x,m₁) − F(t,x,m₂))(m₁ − m₂)` is continuous, and `g ≥ 0` for `t ∈ (0,T)` by monotonicity. Since `m₁(t₀,x₀) ≠ m₂(t₀,x₀)` and both are continuous, they differ on a neighbourhood of `(t₀,x₀)`, which contains points with `t ∈ (0,T)`; by periodicity (valid for those `t`) translate `x` by an integer vector into `[0,1]^d`, and continuity again gives an open set of positive measure inside `(0,T) × (0,1)^d` on which `m₁ ≠ m₂`, hence `g > 0` by strict monotonicity. The inner integral `t ↦ ∫_{cell} g(t,·)` is continuous on `[0,T]` (continuous integrand on a compact set), nonnegative on `(0,T)` and positive on an interval, so the iterated integral is positive. Strict monotonicity is only needed for interior times, and a difference at `t₀ = 0` or `T` propagates inward by continuity, as the Lean allows.

**Vacuity and junk values.** The integrand is continuous on the compact closure of the domain, so both integrals are genuine Bochner integrals and the strict inequality is not a junk comparison with `0`. No `fderiv` or division. Satisfiable: `T = 1`, `F(t,x,r) = r`, `m₁ = 1`, `m₂ = 0`. For `d = 0` the cell is the single point with mass 1, and the statement remains true.

**Definitions.** `IsPeriodic`, `euclideanCell`: concrete, no choice.

**Constants and witnesses.** None.

**Coherence warnings.** `mfg.py coherence` prints none for this note.
