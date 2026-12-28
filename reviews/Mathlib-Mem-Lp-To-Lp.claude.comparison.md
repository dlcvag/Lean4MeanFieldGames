# Mathlib-Mem-Lp-To-Lp: Claude fidelity audit

Verdict: PASS. The note restates `MeasureTheory.MemLp.toLp` correctly: carrier, body, junk-value behaviour and links are accurate.

## Premises from the source

The source is Mathlib itself (`upstream: "Mathlib"`), `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean:109`: `def toLp (f : α → E) (h_mem_ℒp : MemLp f p μ) : Lp E p μ := ⟨AEEqFun.mk f h_mem_ℒp.aestronglyMeasurable, h_mem_ℒp.eLpNorm_mk_lt_top⟩`, docstring "make an element of Lp from a function verifying `MemLp`". Variables: a measurable space α with measure μ, `E` a `NormedAddCommGroup`, `p : ℝ≥0∞`. Quantifiers: for all f and all proofs h, an element of `Lp E p μ`.

## Source against note

- Carrier: the note says the target is the quotient space L^p(α, μ; E); Mathlib's `Lp E p μ` is the subtype of `α →ₘ[μ] E` with finite eLpNorm, i.e. exactly the a.e.-classes of MemLp functions. Matches.
- Body: the note says "the equivalence class [f]_μ", which is `AEEqFun.mk f _`. Matches. The note's Statement lists `h` as a proof of MemLp, as in Lean.
- Well-definedness: it is a function of (f, h); the class depends only on f's a.e. class, as the note's Behaviour says (`toLp_congr`, the iff with `f =ᵐ[μ] g`). No representative problem since the input is the representative.
- Junk values or choice: none in the definition; `AEEqFun.mk` uses the measurability proof supplied by `h`. The note's remark that `AEEqFun.cast` agrees with f only a.e. is correct.
- Behaviour claims `‖hf.toLp f‖ = (eLpNorm f p μ).toReal` (Mathlib `Lp.norm_toLp`) and the iff with a.e. equality (`toLp_eq_toLp_iff`) are true.
- Link names resolve to existing notes (Mathlib-Mem-Lp, Mathlib-Lp, Mathlib-AE-Eq-Fun-Cast).

## Note against Lean

The generated block gives `MemLp.toLp {α E} {m} {p} {μ} [NormedAddCommGroup E] (f) (h_mem_ℒp) : Lp E p μ`, identical to the note's setting.

| Binder or hypothesis | Classification |
|---|---|
| `α` with `MeasurableSpace`, measure `μ` | source |
| `E` with `NormedAddCommGroup E` | source |
| `p : ℝ≥0∞` | source |
| `f : α → E` | source |
| `h : MemLp f p μ` | source |

## Vacuity, junk values, readability

No hypothesis is excess. A concrete function with MemLp exists (f = 0), so the definition is inhabited. No division, integral or derivative enters. The statement reads clearly.

## Constants and witnesses

None; this is a definition.

## Mechanical warnings

There is no `Prop` with no arguments in the closure.
