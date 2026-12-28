# Fidelity comparison — codex, 2026-11-24

## Source premises reconstructed before opening note body or Lean

The citation keys were read alone to locate the sources. This section was written before inspecting the note body, implementation, or challenge.

Sources: `literature/books/GomesPimentelVoskanyan2016.pdf`, printed p. 13, §1.1.5, Theorem 1.3 and equations (1.23)–(1.24); `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`, Assumptions `Hconv` and `Hmono` (convexity and operator monotonicity, respectively). GPV considers two classical MFG solutions with nonnegative probability densities, common initial density and terminal value, and strictly monotone coupling. Its displayed algebraic identity is for quadratic H(p)=|p|²/2. Pointwise the momentum vectors p₁,p₂ are arbitrary, the masses m₁,m₂ are nonnegative; the derivative difference term is paired with the momentum difference. The general separated Hamiltonian version uses differentiability and convexity of p↦H(x,p), with x a fixed parameter. Convexity says H(q)−H(p)−DₚH(p)·(q−p)≥0 for every p,q. The algebraic identity itself does not need positivity or convexity; those enter the sign conclusion. The source's integrated PDE uniqueness conclusion additionally needs coupling monotonicity, admissibility, traces and integration by parts and must not be confused with this pointwise algebra.

## Source against note; note against Lean

Verdict: PASS — the displayed identity is exact and the note explicitly identifies its algebraic generalization of GPV (1.24); it does not claim to prove the PDE uniqueness theorem.

The GPV formula has the negative of this note's cross-term; reversing its sign gives precisely the quadratic specialization. For general H and supplied vector field G, expansion gives the claimed equality without identifying G with a derivative. The note explicitly says that G is supplied and differentiability is not assumed. The production declaration at `lean/MFG/Uniqueness/LasryLionsMonotone.lean:88` and the independent Mathlib-only challenge at `Challenges/MFG/Uniqueness/LasryLionsMonotone.lean:27` have identical binders and formulas. Coordinate projections `.ofLp i` in the generated signature are just the coordinates in the note's finite sums.

The ancillary citation “FeGoTa21, Proposition 5.4” is not verified by the local source: its Section 5 is the Lax–Milgram problem and contains Proposition `ESBP1`, not this algebraic identity. The relevant thematic source there is Assumption `Hconv` and the operator monotonicity discussions (`Hmono`, Lemma `MORF`). This locator should be corrected. The independently verified GPV equation supplies the explicit starting identity, so this is a citation-location error, not a missing mathematical source for the stated generalization.

## Binder table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Finite real Euclidean dimension; d=0 is the empty-sum case. |
| `H₀` | ruled | Arbitrary scalar field rather than the quadratic example: plan.md section 14, explicit Euclidean setting; verified algebra below. |
| `DpH₀` | ruled | Arbitrary supplied vector field rather than the source's derivative: plan.md section 14; the disclosed derivative-free algebraic extension is verified below. |
| `x` | standing | Fixed spatial parameter, quantified universally. |
| `p₁` | source | First arbitrary momentum at the point. |
| `p₂` | source | Second arbitrary momentum at the point. |
| `m₁ : ℝ` | ruled | Arbitrary real weight, extending a density: plan.md section 14; algebra is sign-independent. |
| `m₂ : ℝ` | ruled | Same sign-independent extension under plan.md section 14. |
| `i : Fin d` in each sum | typing | Enumerates the Euclidean coordinates. |

No project-defined structure or predicate occurs in the signature. The Euclidean, real-field and finite-sum instances are canonical typing infrastructure.

## Independent proof and remaining checks

Put A=H₀(x,p₁), B=H₀(x,p₂), a=DpH₀(x,p₁), b=DpH₀(x,p₂), and δ=p₁−p₂. The right-hand side is m₁(B−A+a·δ)+m₂(A−B−b·δ)=(B−A)(m₁−m₂)+(m₁a−m₂b)·δ, the left side. This proves every disclosed generalization, including negative weights, d=0 and fields not arising from derivatives. Its identified use is the subsequent pointwise sign estimate and separated MFG uniqueness arguments; it is not an unnecessary abstract setting.

There are no conclusion witnesses or hidden constants. All input functions, points and weights are universally quantified; no conclusion depends on an unmentioned choice. The identity is satisfiable for every input, with zero fields providing the simplest check; H(p)=|p|²/2 and G(p)=p recover GPV. There are no integrals, derivatives, inverses, quotient representatives, choice-defined values, or zero fallbacks. Definition-body, carrier, representative-independence, characterization and choice checks are therefore not separate definition verdicts here: there is no project definition in the target.

The finite sum and scalar products are readable standard mathematics. The title correctly advertises an algebraic identity; it is not substituted for uniqueness. The note's motivational phrase about strict positivity requires positive total mass and distinct momenta as usual, but that phrase is not the theorem's conclusion. None of the support, L∞-duality, vector-target or L¹ weak-compactness traps occurs.

## Mechanical warnings and limits of this audit

`python3 tools/mfg.py coherence` was run read-only for this audit batch. It printed no statement-specific warning and no zero-argument `Prop` warning for this declaration. It exited 1 for stale generated book/status editions, with three unrelated GPSM task warnings and a global report of 388 undocumented upstream declarations. This is not a passing whole-project coherence gate. No build, audit-record command, or source edit was performed.
