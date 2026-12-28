# Bregman-Lasry-Lions-Identity: Claude's comparison

Verdict: PASS. The Lean statement, the note and the challenge state the same algebraic identity, which I checked by hand and which is true for arbitrary `H₀`, `DpH₀`, `x`, `p₁`, `p₂`, `m₁`, `m₂`. GPV (1.24) prints only the quadratic case, and the note says so: it presents itself as a generalization of (1.24), not as GPV's statement. Two things should be tidied, but neither fails the audit. First, the Proposition 5.4 citation of Ferreira–Gomes–Tada (2021) can't be checked in `literature/`. Second, the note would be clearer with the `project-lemma` tag (see the last section).

## Premises from the sources, written before reading the Lean

**Gomes–Pimentel–Voskanyan (2016), §1.1.5, Theorem 1.3 and equation (1.24), printed p. 13** (`literature/books/GomesPimentelVoskanyan2016.pdf`).
- Setting: system (1.1)–(1.2), with the quadratic Hamiltonian `|Du|²/2`, the periodic case `Td × [0, T]`, and classical solutions `(u₁, m₁)`, `(u₂, m₂)`.
- Identity (1.24) holds pointwise for every `x, t`. It writes `ũ = u₁ − u₂` and `m̃ = m₁ − m₂`:
  `(m̃/2)(|Du₁|² − |Du₂|²) − Dũ·(m₁Du₁ − m₂Du₂) = −((m₁ + m₂)/2)|Du₁ − Du₂|²`.
- Quantification: no hypothesis on `m₁`, `m₂` is needed for the identity. The sign `m_i ≥ 0` is used only afterwards, in the uniqueness argument.
- In that case `H₀(p) = |p|²/2` and `D_pH₀(p) = p`. The Bregman divergence of `H₀` is then `|q − p|²/2`, so the right side of (1.24) is `−(m₁ D(p₂,p₁) + m₂ D(p₁,p₂))`, with `D(q,p) = H₀(q) − H₀(p) − D_pH₀(p)·(q − p)`.

**Ferreira–Gomes–Tada (2021), Proposition 5.4.** The only copy in `literature/` is the January 2020 draft `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`.
- Its Section 5 ("A problem given by a bilinear form") has a single proposition, `ESBP1`, a Lax–Milgram existence result. It has no Proposition 5.4.
- No proposition in the draft states this identity: monotonicity of the operator `F` is assumed directly, in Assumption `Hmono`.
- The published numbering may differ, but I could not check this citation. By the brief, that alone is not a failure.

## Comparison

**Source against note.** The note's Statement is (1.24) with the pair `(|p|²/2, p)` replaced by an arbitrary pair `(H₀(x, ·), D_pH₀(x, ·))`, with no differentiability or convexity assumed. Its Fidelity section says plainly that it generalizes (1.24) "from the quadratic Hamiltonian to an arbitrary pair". With the quadratic pair, the note's left side is exactly the negative of GPV's left side, and its right side is `+((m₁ + m₂)/2)|p₁ − p₂|²`, so the sign convention matches the source's. Nothing in the source is lost.

**Proof sketch, which I checked.** Expand the left side:
`−m₁H₁ + m₁H₂ + m₂H₁ − m₂H₂ + m₁D₁·(p₁ − p₂) − m₂D₂·(p₁ − p₂)`.
The right side is:
`m₁H₂ − m₁H₁ − m₁D₁·(p₂ − p₁) + m₂H₁ − m₂H₂ − m₂D₂·(p₁ − p₂)`.
Since `m₁D₁·(p₁ − p₂) = −m₁D₁·(p₂ − p₁)`, the two sides agree term by term. Here `H_k = H₀(x, p_k)`, `D_k = D_pH₀(x, p_k)`, and the dot is the coordinate sum over `Fin d`.

**Note against Lean.** The Lean sums run over `i : Fin d` of the coordinates `.ofLp i` (written `DpH₀ x p i` in the source file), matching `∑_{i=1}^d` in the note. The quantifiers agree: everything is universally quantified, with no hypotheses. The challenge `Challenges.MFG.Uniqueness.LasryLionsMonotone` states the same signature verbatim, and imports Mathlib only.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | standing | The source's dimension `d`, and `Td` or `Rd` throughout GPV. |
| `H₀ : ℝ^d → ℝ^d → ℝ` | ruled | plan.md section 14 (MFG statements are concrete equations with clearly stated assumptions, and with several sources the most general version prevails). It generalizes GPV's `|p|²/2`, the Fidelity section discloses this, and the identity is proved true in general by the sketch above. |
| `DpH₀ : ℝ^d → ℝ^d → ℝ^d` | ruled | plan.md section 14, as for `H₀`. It generalizes `D_pH₀(p) = p`, and is an arbitrary vector field with no link to `H₀` assumed. The sketch shows none is needed. |
| `x, p₁, p₂ : EuclideanSpace ℝ (Fin d)` | source | The pointwise values `x` and `Du₁(x,t)`, `Du₂(x,t)` in (1.24). |
| `m₁ m₂ : ℝ` | source | The densities `m₁(x,t)`, `m₂(x,t)` in (1.24). The identity needs no sign, as in the source. |

**Vacuity and junk values.** There are no hypotheses, and no `fderiv`, integral, division or `Classical.choose`, so nothing is vacuous and no junk value enters.

**Definitions unfolded.** None from the project: only `EuclideanSpace`, `ofLp` and `Finset.sum`.

**Constants and witnesses.** None: it is an exact identity.

**Readability.** Every hypothesis can be stated in standard mathematical language, and the note does so.

**Weak target.** It isn't standing in for Theorem 1.3, and doesn't claim to. It is the algebraic step (1.24), generalized.

**Remark for the record (not a failure).** No source in `literature/` prints the general identity: GPV prints the quadratic case, and the FGT citation can't be checked. Under the 22 November 2026 ruling in plan.md section 7, the cleanest status for this note is a `project-lemma` tag, with the Fidelity section saying that no printed source states it in this generality, or a corrected FGT citation. I pass it because the note says honestly what GPV prints and that it generalizes it, and because the statement is true.
