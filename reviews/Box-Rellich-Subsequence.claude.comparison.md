# Audit of Box-Rellich-Subsequence (claude)

Audited from scratch on 6 December 2026, in the clone `delegated/P-INFTY-BOX-RELLICH`
(branch `work/P-INFTY-BOX-RELLICH`), of the version that drops `hp : p ≠ ⊤`. The sources
were read from the main checkout's `literature/books/foundations/` (Brezis2011.pdf, PDF
pages 278-279 and 299-301; Evans2010.pdf, PDF pages 301-304), since the clone has no
`literature/`. No other system's comparison of this note was read. The output of
`mfg.py coherence` is attached by the recorder; this auditor ran no build and no
coherence check.

## Premises from the source

- Evans (2010), Section 5.7, Definition, printed p. 286: X compactly embedded in Y means
  (i) ‖u‖_Y ≤ C‖u‖_X and (ii) every sequence (u_k) in X with sup_k ‖u_k‖_X < ∞ has a
  subsequence (u_{k_j}) converging in Y to some limit u. Theorem 1, p. 286: U bounded open
  with C^1 boundary, 1 ≤ p < n, W^{1,p}(U) compactly embedded in L^q(U) for 1 ≤ q < p*.
  Remark, p. 289: W^{1,p}(U) compactly embedded in L^p(U) for all 1 ≤ p ≤ ∞, by Morrey
  and Arzelà-Ascoli when n < p ≤ ∞.
- Brezis (2011), Section 9.1, printed p. 263: 1 ≤ p ≤ ∞ and the norm
  ‖u‖_p + Σ_i ‖∂u/∂x_i‖_p. Theorem 9.16, printed p. 285: Omega bounded of class C^1;
  W^{1,p} ⊂ C(closure Omega) compactly for p > N (so for p = ∞), and W^{1,p} ⊂ L^p
  compactly for all p; the p > N case follows from Corollary 9.14 and Arzelà-Ascoli.
- Quantifiers: for every domain, every p, and every sequence bounded in W^{1,p}, there
  exist a subsequence and a limit in L^p; both depend on the sequence.

## Statement as read (note, challenge, library)

The note's Statement, the challenge `Challenges.AnalysisBase.Sobolev.BoxRellich` and the
library theorem `AnalysisBase.Sobolev.box_c1_rellich_subsequence` were compared token by
token: the challenge and library signatures are identical (binders
`{n} (a b) {p} [Fact (1 ≤ p)] {u} (hu_c1) (hu_lp) {C} (hC)` and the conclusion
`∃ f φ, StrictMono φ ∧ Tendsto (fun k => (hu_lp (φ k)).toLp (u (φ k))) atTop (𝓝 f)`),
and neither has `hp`.

## Binder table

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `n : ℕ` | source | the dimension; n = 0 also allowed and true |
| `a b : Fin n → ℝ` (domain `Set.Icc a b`) | ruled (plan.md section 7, "Restricted statements and project lemmas", stepping stone) | a coordinate box in place of a bounded C^1 domain; named in the title and Statement, disclosed in Fidelity; unordered corners allowed |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` | source | Evans p. 289 remark and Brezis Theorem 9.16, 1 ≤ p ≤ ∞; the removal of `p ≠ ⊤` is logged in docs/SPEC_CHANGES.md, 5 December 2026 |
| `u : ℕ → (Fin n → ℝ) → ℝ` | source | the sequence (u_k), real-valued |
| `hu_c1 : ∀ k, ContDiff ℝ 1 (u k)` | ruled (plan.md section 7, "Restricted statements and project lemmas", stepping stone) | globally C^1 inputs in place of W^{1,p}; named in the title and Statement, disclosed in Fidelity |
| `hu_lp : ∀ k, MemLp (u k) p (volume.restrict (Icc a b))` | typing | needed to form the classes; automatic for C^1 functions on the compact box |
| `C : ℝ` | source | the uniform bound sup_k ‖u_k‖ < ∞ of Evans's Definition (ii) |
| `hC : ∀ k, eLpNorm (u k) p + Σ_i eLpNorm (∂_i u k) p ≤ ENNReal.ofReal C` | source | boundedness in Brezis's W^{1,p} norm (p. 263); negative C is truncated to 0 and the Statement says so with C_+ |
| conclusion `∃ f φ, StrictMono φ ∧ Tendsto …` | source | Evans's Definition (ii): a subsequence converging in L^p to some limit |

## Source against note

Restrictions (box, globally C^1 inputs) are disclosed and named in the title ("C^1
functions on a box"). The target is L^p at the same exponent, the "in particular" of
Brezis Theorem 9.16 and Evans's p. 289 remark. The Fidelity section says what Evans's
Definition and Theorem 1 cover (1 ≤ p < n, subcritical q), that the p. 289 remark gives
the same exponent for 1 ≤ p ≤ ∞, that Brezis Theorem 9.16 includes p = ∞ in its p > N
case, and that the source theorems treat all of W^{1,p} on bounded C^1 domains while
this note takes globally C^1 inputs on a box. That meets the stepping-stone ruling.

## Note against Lean

`1 ≤ p` with `⊤` allowed, matching 1 ≤ p ≤ ∞. The bound `ENNReal.ofReal C` is the note's
C_+ = max{C, 0}, so the Statement is true as read and states the truncation. `StrictMono
φ` is a strictly increasing index map and `Tendsto … (𝓝 f)` is norm convergence in
`Lp ℝ p (volume.restrict (Icc a b))`; at `⊤` this is convergence in the essential
supremum norm, as the note says. `fderiv` is genuine since each u_k is globally C^1.

## Proof sketch at the endpoint p = ∞ (own check)

If C ≤ 0, then ofReal C = 0, every eLpNorm of u_k vanishes, every class is 0, and the
constant subsequence φ = id converges to f = 0. Otherwise put M = max{C, 1} > 0. The
classes of v_k = u_k / M lie in the set S of [[Box-Rellich-Totally-Bounded]], which is
totally bounded at p = ∞: on a degenerate box (n ≥ 1, some b_j ≤ a_j) L^∞ is a single
point; for n = 0 it is ℝ and S is [−1, 1]; on a nondegenerate box, the essential
supremum of a continuous function on Q equals its supremum (every point of Q is a limit
of interior points), so |v_k| ≤ 1 and Σ_i sup_Q |∂_i v_k| ≤ 1, and the mean value theorem
on the convex box makes v_k 1-Lipschitz for the max norm; Arzelà-Ascoli makes the
restrictions relatively compact in C(Q) with the sup norm, and C(Q) → L^∞(Q) is an
isometry. So S has compact closure in the complete space L^∞(Q), the metric space is
sequentially compact there, and (v_k) has a subsequence converging to some g; then
u_{φ(k)} = M v_{φ(k)} converges to f = M g. The claimed compact embedding is into C(Q)
with the uniform norm (Arzelà-Ascoli), followed by the isometric inclusion into L^∞(Q).
The statement is true at the endpoint, and for finite p it is the classical Rellich
theorem on a box (a Lipschitz domain).

## Constants and witnesses

The limit f and the subsequence φ come after every hypothesis, so they may depend on n,
a, b, p, the sequence and C. That matches the source, where the subsequence and limit
depend on the sequence. No constant is claimed uniform.

## Vacuity and junk values

Satisfiable: u_k = 0 with C = 0, or any fixed C^1 function with C its norm. No integral
or division appears; `fderiv` is genuine; `eLpNorm` at `⊤` is the essential supremum. A
negative C is not a junk case hidden by Lean: the Statement writes C_+ and the Fidelity
section explains it.

## Definitions

Only Mathlib definitions appear (`Lp`, `MemLp`, `MemLp.toLp`, `eLpNorm`, `fderiv`,
`ContDiff`, `StrictMono`, `Tendsto`). No project definition is used.

## Readability

Each hypothesis reads as standard mathematics: a sequence of C^1 functions bounded in
Brezis's W^{1,p}(Q) norm.

## Weak targets

Not a weak target: it is the sequential form of the compact embedding, as in Evans's
Definition (ii).

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output. The closure contains only Mathlib
definitions, so no `Prop` with no arguments is expected.

## Stale or minor points in the note (not affecting the verdict)

- The generated "Formal status" block still shows the old signature with
  `(hp : p ≠ ⊤)`; it is regenerated by export or landing.
- The production docstring of `box_c1_rellich_subsequence` writes the bound as `≤ C`,
  which, as the note itself says, does not describe a fixed negative C; the challenge's
  docstring says `ENNReal.ofReal C` correctly. Docstring only.

Verdict: PASS

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit 2ab2cd16 on 2026-12-06T20:49Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
