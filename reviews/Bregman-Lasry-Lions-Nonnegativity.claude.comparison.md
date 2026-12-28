# Bregman-Lasry-Lions-Nonnegativity: Claude's comparison

Verdict: PASS. The statement is true: it follows from the identity in Bregman-Lasry-Lions-Identity, and each Bregman remainder is nonnegative by `hconv`. It generalizes the sign consequence of GPV (1.24) from `|p|²/2` to any `H₀` with a supporting-hyperplane field `DpH₀`, and the note says so. The Lean, the note and the challenge agree. As for the Identity note, the citation of Ferreira–Gomes–Tada (2021), Proposition 5.4, can't be checked in `literature/`, and a `project-lemma` tag would describe the note's status more exactly. Neither fails the audit.

## Premises from the sources, written before reading the Lean

**Gomes–Pimentel–Voskanyan (2016), §1.1.5, Theorem 1.3, equations (1.23)–(1.24), printed p. 13.**
- Setting: the Hamiltonian is quadratic, `|Du|²/2`, and the solutions are classical, on `Td × [0, T]`. The densities are `m_i ≥ 0`, as solutions of (1.1)–(1.2), since they are probability densities.
- (1.24) gives `(m̃/2)(|Du₁|² − |Du₂|²) − Dũ·(m₁Du₁ − m₂Du₂) = −((m₁ + m₂)/2)|Du₁ − Du₂|² ≤ 0` whenever `m₁ + m₂ ≥ 0`.
- The negative of the left side is therefore nonnegative. That is the sign used in the integrated inequality that follows.

**Ferreira–Gomes–Tada (2021).** The only copy in `literature/` is the 2020 draft, `FGT_Jan2020.tex`.
- Its standing assumption `Hconv` is that, for all `x ∈ Td`, `p ↦ H(x, p)` is convex on `Rd`, with `H ∈ C²`.
- Its Section 5 has only one proposition, `ESBP1`, and the draft assumes monotonicity outright (Assumption `Hmono`) rather than deriving it. So "Proposition 5.4" could not be checked.

## Comparison

**Source against note.** The note's hypothesis says that, for all `x, p, q`, `H₀(x, q) ≥ H₀(x, p) + D_pH₀(x, p)·(q − p)`. This holds exactly when each `H₀(x, ·)` is convex and `D_pH₀(x, p)` is a subgradient at `p`. It holds for FGT's `C²` convex `H` with `D_pH = ∇_pH`, and for GPV's `|p|²/2` with `D_pH = p`. The sign conditions `m₁, m₂ ≥ 0` are the source's: the densities are nonnegative. The conclusion is the separated Lasry–Lions cross-term ≥ 0, which for `|p|²/2` is exactly GPV's `((m₁ + m₂)/2)|p₁ − p₂|² ≥ 0`. The note discloses the generalization, and nothing is restricted.

**Proof sketch, which I checked.** By the Identity, the cross-term equals `m₁·B(p₂; p₁) + m₂·B(p₁; p₂)`. Here `B(q; p) = H₀(x, q) − H₀(x, p) − Σ_i D_pH₀(x, p)_i (q_i − p_i)`, which is ≥ 0 by `hconv`. Each product is ≥ 0 because `m_k ≥ 0`. The Lean proof is exactly this.

**Note against Lean.** The Lean `hconv` is `∀ x p q, 0 ≤ H₀ x q − H₀ x p − ∑ i, (DpH₀ x p).ofLp i * (q.ofLp i − p.ofLp i)`, which is the note's display. `hm₁ : 0 ≤ m₁` and `hm₂ : 0 ≤ m₂` match. The conclusion matches the note's display, and it matches the challenge's statement verbatim.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | The dimension of `Td` or `Rd`. |
| `H₀` | ruled | plan.md section 14 (concrete MFG equations with clearly stated assumptions, and the most general version prevails). It generalizes GPV's `|p|²/2` to any separated Hamiltonian, the generalization is disclosed, and the sketch above proves it. |
| `DpH₀` | ruled | plan.md section 14, as for `H₀`. It is the momentum gradient `D_pH₀`, and is only required to satisfy `hconv`. |
| `hconv` (supporting-hyperplane inequality for all `x, p, q`) | standing | FGT's Assumption `Hconv` (convexity of `p ↦ H(x,p)` for all `x`), written in first-order form with `DpH₀` as the gradient. It is satisfied by `|p|²/2` with `p`. |
| `x, p₁, p₂` | source | The point `x` and the momenta `Du₁(x,t)`, `Du₂(x,t)`. |
| `m₁ m₂ : ℝ` | source | The densities. |
| `hm₁ : 0 ≤ m₁`, `hm₂ : 0 ≤ m₂` | source | `m ≥ 0` for MFG densities (GPV (1.1)–(1.2), and FGT Problem 1, `m ≥ 0`). |

**Vacuity.** The hypotheses are satisfiable: `H₀(x,p) = |p|²/2` with `DpH₀(x,p) = p` gives `B(q;p) = |q − p|²/2 ≥ 0`. There is no `fderiv`, integral or division, so there are no junk values. Because `DpH₀` is a free field and not `fderiv`, the hypothesis cannot be satisfied trivially through a zero derivative. For example, `DpH₀ = 0` forces `H₀(x, ·)` to be constant, which is still a genuine instance and makes the conclusion trivially true.

**Constants and witnesses.** None.

**Readability.** Every hypothesis can be stated in standard mathematical language.

**Weak target.** It is the pointwise Hamiltonian half of the Lasry–Lions argument, and doesn't claim to be the uniqueness theorem.
