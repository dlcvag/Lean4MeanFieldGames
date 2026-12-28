# Audit of Box-Rellich-Totally-Bounded (claude)

Audited from scratch on 6 December 2026, in the clone `delegated/P-INFTY-BOX-RELLICH`
(branch `work/P-INFTY-BOX-RELLICH`), of the version that drops `hp : p ≠ ⊤`. The sources
were read from the main checkout's `literature/books/foundations/` (Brezis2011.pdf, PDF
pages 278-279 and 299-301; Evans2010.pdf, PDF pages 301-304), since the clone has no
`literature/`. No other system's comparison of this note was read. The output of
`mfg.py coherence` is attached by the recorder; this auditor ran no build and no
coherence check.

## Premises from the source

- Brezis (2011), Section 9.1, printed p. 263: Omega open in R^N, 1 ≤ p ≤ ∞;
  W^{1,p}(Omega) with the norm ‖u‖_p + Σ_i ‖∂u/∂x_i‖_p. Remark 2, p. 264: a function in
  C^1 with u and its classical partials in L^p is in W^{1,p}, and the partials agree.
- Brezis, Theorem 9.16 (Rellich-Kondrachov), printed p. 285: Omega bounded and of class
  C^1. Compact injections W^{1,p} ⊂ L^q for q in [1, p*) if p < N; q in [p, ∞) if p = N;
  W^{1,p} ⊂ C(closure Omega) if p > N; "in particular" W^{1,p} ⊂ L^p compactly for all p
  and all N. Since N is finite, p = ∞ is always in the case p > N. Proof: the case p > N
  follows from Corollary 9.14 (Morrey: uniform Hölder bound) and Arzelà-Ascoli; the proof
  of the other cases takes H = the unit ball of W^{1,p} and shows it has compact closure.
- Evans (2010), Section 5.7, Definition and Theorem 1, printed p. 286: U bounded open
  with C^1 boundary, 1 ≤ p < n, W^{1,p}(U) compactly embedded in L^q(U) for 1 ≤ q < p*.
  Remark, p. 289: W^{1,p} compactly embedded in L^p for all 1 ≤ p ≤ ∞, by Morrey and
  Arzelà-Ascoli when n < p ≤ ∞.
- Quantifiers: for every bounded C^1 domain and every p, the image of the unit ball of
  W^{1,p} is relatively compact in L^p. There are no constants in the conclusion.

## Statement as read (note, challenge, library)

The note's Statement, the challenge `Challenges.AnalysisBase.Sobolev.BoxRellich` and the
library theorem `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded` were compared
token by token: the challenge and library signatures are identical (binders
`{n} (a b) {p} [Fact (1 ≤ p)]`, the same set-builder and `TotallyBounded`), and neither
has `hp`. The library proof dispatches `p = ⊤` to `BoxRellichEndpoint.totallyBounded`,
whose statement is the same set at `⊤`.

## Binder table

| Binder or hypothesis | Classification | Note |
|---|---|---|
| `n : ℕ` | source | the dimension N; n = 0 is also allowed and true (see below) |
| `a b : Fin n → ℝ` (domain `Set.Icc a b`) | ruled (plan.md section 7, "Restricted statements and project lemmas", stepping stone) | a coordinate box in place of a bounded C^1 domain; named in the title and Statement, disclosed in Fidelity; unordered corners allowed |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` | source | Brezis p. 263 and Theorem 9.16 "for all p", including ∞; the removal of `p ≠ ⊤` is logged in docs/SPEC_CHANGES.md, 5 December 2026 |
| `u : (Fin n → ℝ) → ℝ` | source | real-valued functions, as in Brezis and Evans |
| `hu : MemLp u p (volume.restrict (Icc a b))` | typing | needed to form `hu.toLp u`; automatic for a C^1 function on the compact box |
| `ContDiff ℝ 1 u` | ruled (plan.md section 7, "Restricted statements and project lemmas", stepping stone) | globally C^1 inputs in place of all of W^{1,p}; named in the title and Statement, disclosed in Fidelity |
| `eLpNorm u p + Σ_i eLpNorm (∂_i u) p ≤ 1` | source | the unit ball for Brezis's W^{1,p} norm, p. 263 (H in the proof, p. 285) |
| `hu.toLp u = f` | typing | the class of u in `Lp ℝ p (volume.restrict (Icc a b))` |
| conclusion `TotallyBounded` | source | in the complete space L^p, equivalent to relative compactness of the image of the unit ball |

## Source against note

The note restricts the source in two disclosed ways (box, globally C^1 inputs) and takes
the target exponent q = p, which is the "in particular" of Brezis Theorem 9.16 and
Evans's remark on p. 289. Nothing is generalized beyond the source except that the box,
which has corners, is not a C^1 domain, and that degenerate boxes and n = 0 are
allowed; all are proved true below. The Fidelity section says plainly what the source
theorems state (all of W^{1,p} on bounded open C^1 domains), that Brezis states the
endpoint in its p > N case, and that this note covers restrictions of globally C^1
functions with L^p target. That meets the stepping-stone ruling.

## Note against Lean

Exponents: `1 ≤ p` with `p = ⊤` allowed, matching "1 ≤ p ≤ ∞". The box is the closed
`Set.Icc a b` with restricted Lebesgue measure, as in the note. Partial derivatives are
`fderiv ℝ u x (Pi.single i 1)`; since u is globally C^1, these are the classical
partials everywhere, so no `fderiv` junk value arises. The norms are `eLpNorm`, which at
`⊤` is the essential supremum for the restricted measure, matching ‖·‖_∞ on Q.

## Proof sketch at the endpoint p = ∞ (own check)

Case 1, some b_j ≤ a_j with n ≥ 1: the box has Lebesgue measure 0, so the restricted
measure is 0, L^∞ of it is a single point, and every subset is totally bounded.

Case 2, n = 0: `Fin 0 → ℝ` is a point of mass 1, the box is that point, the derivative
sum is empty, and the set is {c : |c| ≤ 1} ⊂ ℝ ≅ L^∞, totally bounded.

Case 3, a_i < b_i for all i, n ≥ 1: every point of Q is a limit of interior points, and
every neighbourhood of an interior point has positive measure, so for continuous g the
essential supremum over Q equals the supremum over Q. Hence |u| ≤ 1 and |∂_i u| ≤ c_i on
Q with Σ c_i ≤ 1. For x, y in Q the segment stays in Q (convex), and the mean value
theorem gives |u(x) − u(y)| ≤ Σ_i c_i |x_i − y_i| ≤ max_i |x_i − y_i|. So the
restrictions to the compact metric space Q are bounded by 1 and 1-Lipschitz; by
Arzelà-Ascoli this family is relatively compact in C(Q) with the sup norm. The map
C(Q) → L^∞(Q), g ↦ [g], is an isometry by the remark above, so the image is relatively
compact, hence totally bounded. The embedding claimed is thus W^{1,∞}-type control (here
C^1 with the Brezis norm ≤ 1) into C(Q) with the uniform norm, compact by Arzelà-Ascoli,
followed by the isometric inclusion into L^∞(Q). This is Brezis's p > N route, with the
mean value theorem replacing Corollary 9.14. The statement is true at the endpoint.

For finite p the statement is the classical Rellich theorem on a box (true; the box is a
Lipschitz domain, and the library proves it by reflection and Kolmogorov-Riesz).

## Constants and witnesses

The conclusion has no constants: total boundedness of a fixed set, depending on n, a, b
and p only. This matches the source.

## Vacuity and junk values

The set is nonempty (u = 0 gives the zero class), and contains every class of a C^1
function scaled to norm 1, so it is not trivially small. `fderiv` is genuine because u
is globally C^1; `eLpNorm` at `⊤` is the essential supremum, the correct L^∞ norm; there
is no integral or division in the statement. `MemLp` at `⊤` (essential boundedness and
measurability) holds for continuous u on the compact box, so `hu` excludes nothing.

## Definitions

Only Mathlib definitions appear (`Lp`, `MemLp`, `eLpNorm`, `fderiv`, `ContDiff`,
`TotallyBounded`, `Set.Icc`, `volume`). No project definition is used.

## Readability

Every hypothesis has a standard reading: C^1 functions on R^n whose W^{1,p}(Q) norm
(Brezis's sum form) is at most one.

## Weak targets

Not a weak target: the conclusion is the compactness of the restricted embedding at the
same exponent, which is what the stepping stone claims.

## Mechanical warnings

The recorder attaches the `mfg.py coherence` output. The statement's closure contains
only Mathlib definitions, so no `Prop` with no arguments is expected.

## Stale or minor points in the note (not affecting the verdict)

- The generated "Formal status" block still shows the old signature with
  `(hp : p ≠ ⊤)`; it is regenerated by export or landing, not by hand.

Verdict: PASS

## Output of `mfg.py coherence` (attached by the recorder)

Run in this checkout at commit e705a555 on 2026-12-06T20:49Z.

No warning or problem names this note.

Last line: coherence: 1069 notes, 0 problems
