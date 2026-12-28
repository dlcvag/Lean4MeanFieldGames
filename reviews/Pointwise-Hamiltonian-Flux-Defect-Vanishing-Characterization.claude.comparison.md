# Fidelity audit (claude): Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization

## Premises from the sources
Gomes and Ricciardi (literature/papers/GomesRicciardi2026/final_version.tex; the page and numbering cited by the note, Definition 2.4, Proposition 3.2, do not match this tex copy, so I checked the content, not the numbers): for a Hamiltonian H, H*(p*) = sup_p {p . p* - H(p)} and the Lagrangian is L(p*) := H*(-p*); the perspective term in the dual functional is m L(w/m) = m H*(-w/m) for m > 0, with the convention +infinity for m = 0, w not 0 and 0 for m = 0, w = 0 (the paper's flux equation is m_t + div w = 0). Ekeland and Temam Chapter I, Proposition 5.1 and Corollary 5.2: for convex F, p* is in the subdifferential of F at u iff F(u) + F*(p*) = <p*, u>, and for F differentiable at u the subdifferential is the gradient. The claim of the note is the pointwise equality case: with g the gradient of H at p, the defect m H(p) + Phi(m,w) + <w,p> vanishes with Phi finite iff w = -m g.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| E real inner product space (not nec. complete or finite dimensional) | ruled | section 14 generalization of R^d. Sketch: only convexity, the supporting hyperplane inequality at p and the first-order condition at a maximizer are used, none uses dimension or completeness (see proof below) |
| H : E -> R convex on E | source | convex Hamiltonian |
| p g with HasFDerivAt H (innerSL g) p | source | H differentiable at p with gradient g (only at the point p; weaker than the source's C^1) |
| m with 0 <= m | source | density |
| w : E | source | flux |
| perspective of the conjugate Lagrangian | source | Phi(m,w) = m H*(-w/m) for m > 0, 0 at (0,0), +infinity otherwise; equal to the paper's m L(w/m) with L(p*) = H*(-p*), as computed above |

## Proof of the statement (own)
Convexity and differentiability at p give the supporting inequality H(q) >= H(p) + <g, q - p> for all q (a convex function lies above its tangent at a differentiability point). Hence H*(g) = sup_q <g,q> - H(q) = <g,p> - H(p), finite. (2): for m > 0, Phi(m, -m g) = m H*(g) = m(<g,p> - H(p)); for m = 0, Phi(0,0) = 0 = 0; both give the stated real value. (1) (<=): w = -m g gives defect m H(p) + m(<g,p> - H(p)) - m <g,p> = 0 with Phi finite. (=>): if m = 0 then Phi(0,w) finite forces w = 0 = -0 g. If m > 0, let v = -w/m; the vanishing defect gives m H*(v) = -m H(p) - <w,p>, i.e. H*(v) = <v,p> - H(p), so the sup defining H*(v) is attained at p (H*(v) is the extended real that equals a real number, not minus infinity since it is at least <v,p> - H(p)). Then q -> <v,q> - H(q) has a maximum at p and is Frechet differentiable at p with derivative <v - g, .>, so v = g (derivative zero at a maximum in an inner product space: test q = p + s(v-g) and let s -> 0). So w = -m g. The EReal toReal is genuine because Phi < top and Phi > bottom.

## Note against Lean
Lean: perspective (hamiltonianLagrangian H) m w < top and m * H p + (perspective ...).toReal + inner w p = 0 iff w = -m * g, and the toReal of perspective at (m, -m g) = m * (inner g p - H p). perspective is defined with if 0 < m then m * L(-m^{-1} w) else if m = 0 and w = 0 then 0 else top, and hamiltonianLagrangian H v = conjugate (H as EReal) (innerSL v), the Fenchel conjugate H*(v). The "toReal" junk value (top maps to 0) is neutralized by bundling "Phi < top" into the left side of the iff, as the note says, and by the second conjunct being about a value shown finite. Matches the note. Vacuity: satisfiable (E = R, H = p^2/2). Constants: none.

## Remark
The Fidelity section lists differences from the sources and I verified the mathematics independently; the page numbers could not be matched against the literature copy.

Verdict: PASS
