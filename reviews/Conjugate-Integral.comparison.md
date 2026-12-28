# Fidelity comparison: Conjugate-Integral

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises recorded before reading the note statement or Lean

Source read: Ekeland and Témam, *Convex Analysis and Variational Problems* (SIAM 1999), Chapter IV, Section 1: notation of Section 1.1 (printed pp. 75-76, PDF pp. 90-91), Section 1.2 "Calculation of a conjugate function": hypotheses (1.7)-(1.8), Proposition 1.1 with its proof, definition (1.11), Proposition 1.2 and its comment, printed pp. 77-78 (PDF pp. 92-93; PDF = printed + 15, checked at "191" earlier and by the header "77" on PDF 92). I also read Chapter IX Section 2.1 (printed pp. 271-273) to which Proposition 1.2 refers ("special case of Proposition IX.2.1").

Premises:

- Omega is an open subset of R^n (not necessarily bounded) with Lebesgue measure; g : Omega x R^l -> R is a Caratheodory mapping: (1.7) x -> g(x,xi) measurable for every xi; (1.8) xi -> g(x,xi) continuous for a.e. x.
- Proposition 1.1: with Banach spaces E, F and the Nemytskii operator G of g from measurable u to g(x,u(x)): if G maps L^p(Omega;E) into L^r(Omega;F), 1 <= p, r < infinity, then it is continuous. So the standing hypothesis behind (1.11) is that G(u) = integral of g(x,u(x)) dx is a well-defined real number for every u in V (that is the case F = R, r = 1: G maps V into L^1); (1.11) "G : u -> integral of g(x,u(x)) dx, continuous from V into R".
- V is the product of the L^{alpha_j}(Omega), with V* = L^{alpha_1'} x ... x L^{alpha_l'}(Omega), 1/alpha_j + 1/alpha_j' = 1 (p. 78); the exponents of Proposition 1.1 are finite (1 <= p < infinity), so alpha_j in [1, infinity) here (the book does not restate the range on p. 78; the Chapter IX proposition allows alpha in [1, infinity]).
- Proposition 1.2: under these hypotheses G*(v) = integral over Omega of g*(x, v(x)) dx for every v in V* (1.12), with g*(x,y) = sup_{eta in R^l} [y . eta - g(x,eta)] a.e. x (1.13).
- Conventions: the integral of an extended-real function g*(x,v(x)) is the usual extended integral (g*(x,v(x)) >= -g(x,0), which is integrable by (1.11) at u = 0, so its negative part is integrable and the integral is defined in ]-infinity, +infinity]).

## Note Statement and Lean compared with this

Note Statement: (X, mu) sigma-finite, E separable real inner product space, p, q Holder conjugate in [1, infinity], g Caratheodory with integrability of g(x,u(x)) for every u in L^p; G(u) = integral of g(x,u(x)); then G* at the pairing functional of v in L^q equals the extended integral of g*(x,v(x)) (positive part minus negative part, lower integrals). Lean (`Challenges/AnalysisBase/Convex/IntegralConjugate.lean`, `conjugate_integral`; solution in `lean/AnalysisBase/Convex/IntegralConjugate.lean`): the same, with `hint : ∀ u : Lp E p μ, Integrable (fun x => g x (u x)) μ`, `conjugate (fun u => ↑(∫ x, g x (u x) ∂μ)) ((innerSL ℝ).lpPairing μ q p v) = ↑(∫⁻ (conjugate (g x) (innerSL ℝ (v x))).toENNReal) - ↑(∫⁻ (-(conjugate …)).toENNReal)`.

Definitions opened: as in the sibling comparison for Conjugate-Extended-Integral: `conjugate` (`lean/AnalysisBase/Spec/Convex/Basic.lean`) is the sup over the space of ↑(pairing) minus the function; `lpPairing` is u -> integral of <v,u>; `EReal.toENNReal` is the positive part. Here the left integral is a Bochner integral of an integrable function by `hint`, so it is the genuine integral and never the junk 0 (a trap that is avoided by assuming `Integrable` for every u).

Differences from the source: Omega open in R^n and R^l become a sigma-finite measure space and a separable inner product space; the exponent range includes p = infinity (q = 1) in addition to the book's finite alpha (q = infinity is included when alpha = 1); g measurable in the a.e. strongly measurable form. My proof sketch that the generalisation is true: this statement is the special case of the statement of Conjugate-Extended-Integral in which g is integrable on L^p (so (i) of that note holds, and u_0 = 0 gives (ii)), together with the observation that for integrable x -> g(x,u(x)) the Bochner integral equals the difference of the lower Lebesgue integrals of its positive and negative parts; the sketch of that statement is in the comparison for Conjugate-Extended-Integral (Fenchel-Young for one inequality; dense sequence, sigma-finite exhaustion, monotone convergence with the integrable lower bound -g(x,0) for the other). For the interchange for finite alpha with Omega Lebesgue, it is the book's Proposition 1.2.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X, E (Type) | typing | Carriers. |
| [MeasurableSpace X] {μ : Measure X} | ruled | plan.md section 14: general measures; the book's Omega with Lebesgue measure is a special case; sketch above. |
| [SigmaFinite μ] | ruled | plan.md section 14 (The setting): general σ-finite measure space in place of the book's Lebesgue measure; needed in the sketch (exhaustion; duality of L^1 and L^infinity); the book's Lebesgue measure on an open subset of R^n is sigma-finite. |
| [NormedAddCommGroup E] [InnerProductSpace ℝ E] | ruled | section 14 (inner product space where its geometry is used): the book's R^l with the dot product; sketch above. |
| [SeparableSpace E] | ruled | plan.md section 14 (The setting): separable inner product space in place of the book's R^l; needed in the sketch; automatic for R^l. |
| p q : ℝ≥0∞, [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] | source | 1/alpha_j + 1/alpha_j' = 1 (p. 78). The case p = infinity goes beyond the finite alpha of Proposition 1.1 and is covered by Proposition IX.2.1 (alpha in [1, infinity]) and by plan.md section 14 "Endpoints" (decided 5 November 2026; the result holds at the endpoint, proved by the sketch). The Fact instances are typing. |
| g : X → E → ℝ | source | The Caratheodory mapping g. |
| hmeas : ∀ ξ, AEStronglyMeasurable (x ↦ g x ξ) μ | source | (1.7); the a.e. strongly measurable form is Lean's standard notion (typing for abstract measure spaces). |
| hcont : ∀ᵐ x, Continuous (g x) | source | (1.8). |
| hint : ∀ u : Lp E p μ, Integrable (x ↦ g x (u x)) μ | standing | G : V -> R is well defined and finite (Proposition 1.1's premise "G maps L^p into L^1", and (1.11)); this is the hypothesis under which the book defines G and speaks of G* at all. |
| v : Lp E q μ | source | v in V* = L^{alpha'} (1.12). |

## Constants and witnesses

No constants; an equation in EReal for a given v. The equality is stated for each v in L^q separately, as in the book (v in V*). For p = infinity the functional ℓ_v is an element of (L^infinity)* only through the embedding of L^1, and G* is the polar in the duality (L^infinity, L^1), as in Chapter IX; the Lean statement only evaluates G* at the pairing functional of v, which is exactly that duality.

## Traps

- Junk values: the Bochner integral `∫ x, g x (u x)` is genuine by `hint`; the right-hand side uses `∫⁻` of positive and negative parts in EReal, with the negative part finite (it is bounded by the positive part of g(x,0), integrable by `hint` at u = 0), so no top-minus-top; `toENNReal` of ⊥ gives 0, correct for a positive part; measurability of x -> g*(x,v(x)) holds for separable E and Caratheodory g (supremum over a dense sequence), so the lower integral coincides with the integral. No fderiv, eLpNorm or division.
- Vacuity: `hint` is satisfiable (g(x,xi) = |xi|^p on any measure space for finite p; g(x,xi) = 0; for p = infinity on finite measures) and non-trivial; the conclusion is not trivial.
- Whether the Statement stands alone: yes; the conjugate g*(x,y), the pairing functional and the two lower integrals are explained; wikilink to Fenchel-Conjugate for the definition of the conjugate on a normed space (the Statement says "evaluated at the linear functional"). Only LaTeX.
- Citation: the note says Chapter IV, Section 1.2, Proposition 1.2, printed p. 78, and Chapter IX Proposition 2.1, pp. 271-273; both exist as cited. Note that the book's Proposition 1.2 needs G to be finite on V, and the Statement correctly carries that as `hint`.
- Mathlib restatement: no.

Verdict: PASS

Reasons: the Lean is Proposition IV.1.2 with its standing hypotheses and a documented generalisation of the space, the target and the exponent range, each classified and sketched; the extended-real bookkeeping and the guard against the Bochner-integral zero are correct.
