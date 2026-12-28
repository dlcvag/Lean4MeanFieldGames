# Claude audit of Torus-Sobolev-Embedding-Critical-Supercritical

Auditor: claude (Anthropic family), 6 December 2026. Note authored by antigravity and codex. Audited in the clone of the packet P-INFTY-TORUS-MORREY (branch `work/P-INFTY-TORUS-MORREY`, at 5d1b4c37), from scratch: the statement changed since Claude's comparison of 4 December 2026, so this replaces it rather than rechecking it. The source was read from the main checkout (`literature/books/foundations/Brezis2011.pdf`, printed pp. 280–287), since the clone has no `literature/` folder. The output of `mfg.py coherence` for this statement will be attached by the recorder; this audit compiled nothing and ran no tool besides `audit-form`.

What changed: in `torus_sobolev_embedding_ge_dim` the hypothesis `hr_top : r ≠ ⊤` became `hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p` (logged in `docs/SPEC_CHANGES.md`, entry of 5 December 2026, ruling R15). The note's Statement, Proof idea and Fidelity were rewritten to match.

## Premises (source first)

Brezis, *Functional Analysis, Sobolev Spaces and PDE* (2011), Chapter 9. Standing conventions: `W^{1,p}(Ω)` is defined for `1 ≤ p ≤ ∞` (u ∈ L^p with weak first derivatives in L^p), with the norm `‖u‖_p + Σ ‖∂u/∂x_i‖_p` or an equivalent one; `N ≥ 1` is the dimension.

- Corollary 9.11 (printed p. 281, proof ending p. 282): for every N, `W^{1,N}(ℝ^N) ⊂ L^q(ℝ^N)` for all `q ∈ [N, +∞)`, continuously; the constant depends on q and N (footnote 11: it blows up as q → ∞). The target `q = ∞` is not claimed.
- Theorem 9.12, Morrey (printed pp. 282–283): for `p > N` (p = ∞ included by the chapter's convention), `W^{1,p}(ℝ^N) ⊂ L^∞(ℝ^N)` continuously, with the Hölder estimate (25), `α = 1 − N/p`, constant depending only on p and N. The proof is for `C_c^1` and then density, which needs `p < ∞`; for `p = ∞` the sup bound is immediate from the norm.
- Corollary 9.14 (printed pp. 284–285): the same embeddings on a C¹ domain with bounded boundary or a half-space, for `1 ≤ p ≤ ∞`, through the extension operator.
- Remark 16 (printed pp. 286–287): for bounded C¹ Ω and `N ≥ 2`, `W^{1,N}(Ω) ⊄ L^∞(Ω)`; example `(log 1/|x|)^α`, `0 < α < 1 − 1/N`, on the ball of radius 1/2.

Quantifiers in the source: for fixed N, p (and q), there is C, and the inequality holds for every u. No torus statement is printed anywhere in the chapter.

## Binder table

| Binder or hypothesis | Classification |
|---|---|
| Setting `UnitAddTorus (Fin d)` with `torusMeasure d` (normalized Haar measure) in place of ℝ^N | ruled (plan.md section 7, "Restricted statements and project lemmas": project lemma; the note is tagged `project-lemma`, says no source prints it, and my proof sketch is below) |
| `d : ℕ`, `hd : 2 ≤ d` | ruled (plan.md section 7, "Restricted statements and project lemmas": a restriction named in the Statement; the Fidelity section sends d = 1 to Torus-Sobolev-Embedding-One-Dimensional) |
| `p r : ℝ≥0∞`, `[Fact (1 ≤ p)]` | typing (needed to form `Torus.W1p d p`; matches the source's `1 ≤ p ≤ ∞`) |
| `hdp : (d : ℝ≥0∞) ≤ p`, p = ∞ allowed | source (p = N in Corollary 9.11, p > N in Theorem 9.12) |
| `hr : 1 ≤ r` | ruled (plan.md section 14: target exponents below d as well, which on a probability space follow from the L^d bound; own proof sketch below) |
| `hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p` | source (Corollary 9.11 gives only finite targets at p = N, Theorem 9.12 gives L^∞ for p > N, and Remark 16 shows r = ∞ fails at p = N ≥ 2; change logged in docs/SPEC_CHANGES.md, 5 December 2026) |
| `W1p d p` field: value in `Lp ℝ p (torusMeasure d)` | ruled (plan.md section 7, "Restricted statements and project lemmas": torus form of Brezis's u ∈ L^p; definition audited in its own note Torus-Sobolev-Space) |
| `W1p d p` field: gradient components in `Fin d → Lp ℝ p (torusMeasure d)` | ruled (plan.md section 7, "Restricted statements and project lemmas": torus form of ∂u/∂x_i ∈ L^p; audited in Torus-Sobolev-Space) |
| `W1p d p` membership: for all `i` and all `φ : SmoothPeriodic d`, `∫ g_i φ + ∫ u ∂_iφ = 0` (the kernel in `weakGradientGraph`) | ruled (plan.md section 7, "Restricted statements and project lemmas": weak derivative tested on smooth periodic functions, the torus form of Brezis's definition; audited in Torus-Sobolev-Space) |
| `SmoothPeriodic d` fields `smooth : ContDiff ℝ ∞`, `periodic : IsPeriodic` | ruled (plan.md section 7, "Restricted statements and project lemmas": the torus test class; audited in Torus-Sobolev-Space) |
| `‖u‖`: maximum of `‖u‖_p` and `‖g_i‖_p` (product norm) | standing (Brezis allows an equivalent norm; constants change by a factor depending on d only) |
| `∃ C : ℝ, 0 < C`, after d, p, r and before u | source (C depending on N, p, q in Corollary 9.11 and on p, N in Theorem 9.12) |
| `∀ u : Torus.W1p d p`, `MemLp (value u) r (torusMeasure d)` | source |
| `eLpNorm (value u) r (torusMeasure d) ≤ ofReal C * ofReal ‖u‖` | source |

## Which exponents are claimed

- `p = d` (finite, d ≥ 2): every finite `r ≥ 1`. `r = ∞` is **not** claimed: both disjuncts of `hr_top` fail (r = ⊤ and ¬ d < d). Correct, since it is false there.
- `d < p < ∞`: every `r ∈ [1, ∞]`, including `r = ∞`.
- `p = ∞`: every `r ∈ [1, ∞]` (d < ⊤ always holds since d is a natural number).

## Proof sketch (own)

Finite r, d ≤ p ≤ ∞. On the probability space 𝕋^d, `‖f‖_d ≤ ‖f‖_p` for p ≥ d, so `‖u‖_{W^{1,d}} ≤ ‖u‖_{W^{1,p}}`. Lift u periodically to ℝ^d and multiply by a fixed `C_c^∞` cut-off ψ equal to 1 on the unit cell; finitely many lattice translates of the cell cover supp ψ, so `‖ψu‖_{W^{1,d}(ℝ^d)} ≤ C_d ‖u‖_{W^{1,d}(𝕋^d)}`. Corollary 9.11 with q = max(r, d) bounds `‖ψu‖_q`, which dominates `‖u‖_{L^q(cell)} = ‖u‖_{L^q(𝕋^d)}`; for r < q use `‖·‖_r ≤ ‖·‖_q` on a probability space. C depends on d and r.

r = ∞, d < p < ∞. The same cut-off gives `ψu ∈ W^{1,p}(ℝ^d)` with norm ≤ `C_{d,p} ‖u‖_{W^{1,p}(𝕋^d)}`; Theorem 9.12, (24), gives `‖ψu‖_∞ ≤ C ‖ψu‖_{W^{1,p}}`, and `‖u‖_{L^∞(𝕋^d)} = ‖ψu‖_{L^∞(cell)}`. True.

r = ∞, p = ∞. Trivially `‖u‖_∞ ≤ ‖u‖` with C = 1, since the product norm contains `‖u‖_∞` (the Lean route through `W^{1,d+1}` is also valid). True.

r = ∞, p = d ≥ 2, excluded: `log log(1/|x|)` near 0, cut off and periodized, has `∫ |∇u|^d ≈ ∫_0^ε dt / (t (log 1/t)^d) < ∞` for d ≥ 2, a point has zero W^{1,d}-capacity, so it lies in `W^{1,d}(𝕋^d)` and is essentially unbounded. The exclusion is necessary, as the note says.

d = 0 and d = 1 are excluded by `hd`. At d = 1 the stronger L^∞ statement is the separate note; nothing is hidden by the restriction.

## Constants and witnesses

C is chosen after d, p, r and before u, so it is uniform in u and may depend on d, p, r. This matches the source (Corollary 9.11: q and N; Theorem 9.12: p and N). Nothing else is existentially chosen.

## Source against note

The note's Statement matches the Lean exactly: d ≥ 2, d ≤ p ≤ ∞, 1 ≤ r ≤ ∞, and "r < ∞ or p > d". The Fidelity section says honestly that the torus statement is a project lemma with no printed source; that Corollary 9.11 gives the critical case on ℝ^N for finite targets ≥ N, and that lower targets come from the probability measure; that r = ∞ for p > d is the torus form of Theorem 9.12; that Brezis's density step needs finite p, and that at p = ∞ the bound is immediate on ℝ^N while the torus proof passes through W^{1,d+1}; and that r = ∞ fails at p = d ≥ 2, with a log-log example it calls a variant of Remark 16's logarithmic-power example. I checked each page reference (281–282, 282–283, 284–285, 286–287) against the PDF: all correct. The Hölder estimate of Theorem 9.12 is not claimed, and the note says the Lean gives the norm bound only. Nothing restricted, generalized or lost beyond the ruled rows.

## Note against Lean, and challenge against library

The challenge `Challenges/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean` and `lean/AnalysisBase/Sobolev/TorusSobolevEmbedding.lean` state `torus_sobolev_embedding_ge_dim` with identical binders, hypotheses (including `hr_top : r ≠ ⊤ ∨ (d : ℝ≥0∞) < p`) and conclusion, compared line by line. The challenge imports only Mathlib and `AnalysisBase.Spec.Sobolev.Torus`.

## Vacuity, junk values, traps

- Hypotheses satisfiable: d = 2, p = 3, r = ⊤ (the new branch); d = 2, p = 2, r = 2; d = 2, p = ⊤, r = ⊤. The constant function 1 is in `W1p d p` with norm 1, so the bound is not empty.
- `eLpNorm _ ⊤` is the essential supremum for `torusMeasure d`, and `MemLp _ ⊤` is asserted separately, so the bound is not satisfied by an infinite norm. No `fderiv`, Bochner integral or division appears in the statement; the weak-derivative condition inside `W1p` pairs L^p with bounded smooth tests through `lpPairing` (at p = ∞ with L¹), so it is a genuine condition with the right sign.
- No zero-argument `Prop` visible in the closure (`Fact (1 ≤ p)` takes an argument); the recorder attaches the coherence output.
- Not a weak target: both the critical and the supercritical embeddings, including the endpoint, are stated.

## Stale material (not affecting the verdict)

The generated "Formal status" block of the note still shows the old signature `(hr_top : r ≠ ⊤)`; it is generated and must be regenerated by `refresh` or the landing. The docstrings in the challenge and library cite Theorem 9.12 as "pp. 281–282"; it runs to p. 283.

Verdict: PASS

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit edb0456e on 2026-12-06T20:49Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 1 problems
