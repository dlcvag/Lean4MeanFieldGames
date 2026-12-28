# Fidelity comparison: ABGU-Reconstructed-Value

Auditor: codex (OpenAI). Date: 2026-11-23.

## Source premises and quantifiers, recorded before opening the note or Lean

I first read the registered local source, `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, without reading the note, Lean, challenge, or any other comparison. The registry identifies this version by SHA-256 `f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`. The cited source is Almadeh, Bakaryan, Gomes and Üçer, *Ranking Mean-Field Planning Games*, citekey `almadehRankingMeanFieldPlanning2026`.

The source works on the rectangle Ω = (0,T) × (0,1), with T > 0 as the time-horizon convention, and its closure [0,T] × [0,1]. Coordinates t and x range over the corresponding closed intervals when the reconstruction is evaluated. Problem 1 (lines 280–300) takes a Hamiltonian H:[0,1] × ℝ → ℝ and positive initial/terminal densities m₀,mT. Assumption 1 (lines 412–421), used throughout the classical theory and explicitly in the Linking Lemma, requires H and DpH to be C¹, H(x,p)/|p| → +∞ as |p| → ∞ for every x∈[0,1], and DppH(x,p)>0 for all such x and every p. Assumption 2 (lines 465–467) requires C¹ strictly positive probability densities, each integrating to 1.

The Lagrangian is L(x,v) = sup over p∈ℝ of (−vp − H(x,p)), with x∈[0,1] and v∈ℝ (label `Legendre trans`, lines 262–265). For m>0, F(x,j,m)=m L(x,j/m), j∈ℝ (`non-sing pers func`, lines 326–330); its derivatives are Fj = DvL(x,j/m) and Fm = L(x,j/m) − (j/m)DvL(x,j/m) (`eq:pers-derivatives`, lines 439–445). Assumption 1 gives their classical regularity on positive masses (Remark following line 424).

The reconstruction formula appears in the introduction at lines 344–356 and precisely in Lemma 2.4, `Linking Lemma`, display `solutions`, lines 494–507. For every C² potential φ on the closed rectangle that solves the associated problem and has φx>0, set m(t,x)=φx(t,x) and

u(t,x) = −∫₀ˣ Fj(y,−φt(t,y),φx(t,y)) dy − ∫₀ᵗ Fm(0,−φt(s,0),φx(s,0)) ds.

Both signs are negative; the second integrand is evaluated at spatial coordinate 0 and its time coordinate varies over [0,t]. The boundary datum is φ=φ⁰ on ∂Ω. The source says that these functions solve the original planning problem. The converse quantifies over C²×C¹ classical solution pairs (u,m) with m>0 and u(0,0)=0, and produces a potential satisfying the same formulas (lines 509–510). The reconstruction itself is explicit, with no free additive constant: u(0,0)=0. The proof derives the spatial integral plus u(t,0), and then derives the time integral from the Hamilton–Jacobi equation at x=0 (`eq:u_from_phi` and `u(t,0)_from_phi`, lines 595–602). Classical regularity and positive mass make these ordinary finite integrals meaningful; the source does not declare their values to be 0 for nonintegrable inputs.

This note is being audited as the explicit reconstruction definition, not as a proof of the Linking Lemma. The source's classical-solution hypotheses provide the application domain; the formula also makes sense for any sufficiently regular positive-density potential, without needing the associated PDE merely to evaluate it.

## Source against note, then note against Lean

The note names the same explicit formula and correctly states its normalization. Its citation to `solutions` is correct; the complete second line occupies source lines 502–504, so the note's abbreviated range 498–503 does not encompass its last displayed line. The bibliography entry exists in `bibliography/mfgv10_nn.bib`; the source file's computed SHA-256 matches the registry above. No source correction or misprint interpretation is needed for this formula.

The note explicitly describes a total real-valued extension: it allows arbitrary T, H and φ, declares a nonintegrable interval integral to be 0, and restricts the claim of agreement with the paper to inputs for which the coefficients have the paper's meaning and the integrals are integrable. Its stated sufficient conditions—T>0, Assumption 1, C² regularity of φ on the closed rectangle, positive φx there, and evaluation inside that rectangle—are sufficient. The associated PDE and boundary data are needed for the Linking Lemma's solution conclusion, not for this definition or for the finiteness of the two integrals. The note does not claim the reconstruction solves the planning problem for arbitrary input.

In `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, lines 152–155, `reconstructU T H φ (t,x)` is exactly

`-(∫ y in 0..x, FjAlong T H φ (t,y)) - ∫ s in 0..t, FmAlong T H φ (s,0)`.

Unfolding lines 92–97 gives the source's spatial argument y in the first coefficient and 0 in the second; the flux argument is −φt, and the density argument is φx. Unfolding `Fj`, `Fm`, `DvL` and `lagrangian` (lines 66–89) preserves the negative-sign Legendre convention. There is no accidental plus sign, exchanged coordinate, missing boundary time integral, or free additive constant. `partialT` and `partialX` use `fderivWithin` on `closedRect T`, in directions (1,0) and (0,1), as the linked note specifies. No challenge target is associated with this definition, as the request states.

## Binder and hypothesis inventory

There are no universe binders, implicit project hypotheses, or structure arguments in `reconstructU`. The first four rows are its entire formal telescope. The remaining rows make the integration binders, local dependency closure, and the note's conditional source-meaning claim explicit. Repeated parameter names in the helper definitions below refer to the same data passed by the main definition; no additional assumptions are hidden there.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `reconstructU.T : ℝ` | standing | The source's time horizon. The note explicitly distinguishes the unrestricted total definition from the source case T>0. |
| `reconstructU.H : ℝ → ℝ → ℝ` | source | The source Hamiltonian. Currying and its values outside x∈[0,1] are representation details; only x in the interval is sampled on the claimed domain. |
| `reconstructU.φ : SpaceTime → ℝ` | source | The potential in `solutions`; ambient representatives of functions on the closed rectangle are specified by the linked Rectangle note. |
| `reconstructU.z : SpaceTime` | source | The evaluation point (t,x) of `solutions`; the source correspondence is asserted only inside the closed rectangle. |
| First integral's bound variable `y : ℝ`, from 0 to x | source | Exactly the spatial integration variable and limits in `solutions`. |
| Second integral's bound variable `s : ℝ`, from 0 to t | source | Exactly the time integration variable and limits in `solutions`. |
| `SpaceTime := ℝ × ℝ` and pair projections | typing | The source's ordered coordinates (t,x), encoded as a product. No project structure fields occur. |
| `closedRect.T : ℝ` | standing | Encodes [0,T]×[0,1], the closed source rectangle. |
| `partialT.T : ℝ` | standing | Fixes the source rectangle for its time derivative. |
| `partialT.f : SpaceTime → ℝ` | source | φ, whose time derivative the source uses. |
| `partialT.z : SpaceTime` | source | The point at which φt is evaluated. |
| `partialX.T : ℝ` | standing | Fixes the source rectangle for its spatial derivative. |
| `partialX.f : SpaceTime → ℝ` | source | φ, whose spatial derivative the source uses. |
| `partialX.z : SpaceTime` | source | The point at which φx is evaluated. |
| `FjAlong.T : ℝ` | standing | The same horizon passed to the partial derivatives. |
| `FjAlong.H : ℝ → ℝ → ℝ` | source | The same Hamiltonian. |
| `FjAlong.f : SpaceTime → ℝ` | source | The potential in Fj(y,−φt,φx). |
| `FjAlong.z : SpaceTime` | source | The point (t,y) in the first integral. |
| `FmAlong.T : ℝ` | standing | The same horizon passed to the partial derivatives. |
| `FmAlong.H : ℝ → ℝ → ℝ` | source | The same Hamiltonian. |
| `FmAlong.f : SpaceTime → ℝ` | source | The potential in Fm(0,−φt,φx). |
| `FmAlong.z : SpaceTime` | source | The point (s,0) in the second integral. |
| `Fj.H : ℝ → ℝ → ℝ` | source | The Hamiltonian determining the source Lagrangian. |
| `Fj.x : ℝ` | source | The spatial coordinate in `eq:pers-derivatives`. |
| `Fj.j : ℝ` | source | The source flux argument, instantiated with −φt. |
| `Fj.m : ℝ` | source | The source density argument, instantiated with φx. |
| `Fm.H : ℝ → ℝ → ℝ` | source | The same Hamiltonian. |
| `Fm.x : ℝ` | source | The source spatial coordinate. |
| `Fm.j : ℝ` | source | The source flux argument. |
| `Fm.m : ℝ` | source | The source density argument. |
| `DvL.H : ℝ → ℝ → ℝ` | source | The Hamiltonian determining L. |
| `DvL.x : ℝ` | source | The fixed source spatial parameter. |
| `DvL.v : ℝ` | source | The source velocity j/m. |
| `DvL` derivative variable `w : ℝ` | typing | Bound variable for the velocity derivative. |
| `lagrangian.H : ℝ → ℝ → ℝ` | source | H in `Legendre trans`. |
| `lagrangian.x : ℝ` | source | x in `Legendre trans`. |
| `lagrangian.v : ℝ` | source | v in `Legendre trans`. |
| `lagrangian` supremum variable `p : ℝ` | source | The supremum is over every real momentum, as printed. |
| Conditional correspondence: `0 < T` | standing | Nondegenerate positive time horizon of the source. |
| Conditional correspondence: `z ∈ closedRect T` | source | The formula is for points of the closed source rectangle. |
| Conditional correspondence: φ is C² on the closed rectangle | source | The regularity of the potential in Lemma 2.4(i). |
| Encoding the last condition by `ContDiffOn`, with within-set partial derivatives | ruled | Owner's recorded decision of 19 November 2026, `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, question 2 and Decisions, lines 135–138 and 178–184. |
| Conditional correspondence: φx>0 on the closed rectangle | ruled | Source positive-density assumption, with its boundary scope settled by the same recorded decision, question 1 and Decisions, lines 131–134 and 178–184. |
| Conditional Assumption 1's `DpH : ℝ → ℝ → ℝ` | source | The source derivative DpH, whose identification is checked in the next row. It is not an argument of `reconstructU`. |
| `HypothesisH.contDiffOn_H` | source | H is C¹ on [0,1]×ℝ (Assumption 1). |
| `HypothesisH.hasDerivAt_p`: every x∈[0,1] and every p∈ℝ has derivative DpH(x,p) | source | Identifies DpH as the actual source derivative, not free coefficient data. |
| `HypothesisH.contDiffOn_DpH` | source | DpH is C¹ on [0,1]×ℝ (Assumption 1). |
| `HypothesisH.superlinear`: every x∈[0,1], H(x,p)/abs(p)→+∞ as abs(p)→∞ | source | Assumption 1's pointwise-in-x superlinearity; no uniformity is smuggled in. |
| `HypothesisH.DppH_pos`: every x∈[0,1] and every p∈ℝ, `0 < deriv (DpH x) p` | source | Assumption 1's strict positivity of the second momentum derivative. |

The conditional Assumption 1 is not required to construct Lean's total value; it is required for the note's stated source correspondence. `HypothesisData` and `IsClassicalPotential` are not arguments or dependencies of this definition. The Fidelity section cites the latter as a sufficient application class; its PDE and boundary fields are not additional hypotheses of the definition or its stated continuity claim.

## Separate definition verdicts

- **Body: PASS.** Both oriented interval integrals, signs, evaluation points, and coefficient formulas agree exactly with the printed reconstruction on its intended domain. At (0,0), each integral has identical endpoints and the value is 0.
- **Carrier/type: PASS.** The output is real-valued. Total ambient functions implement functions on the closed rectangle; no values outside it enter the source-domain result. The note candidly describes the extension to arbitrary inputs, so it does not misidentify a default real number with an improper/infinite source integral.
- **Independence of representatives: PASS on the claimed domain.** If two ambient potentials agree on the closed rectangle, their within-rectangle derivatives agree at every point of that rectangle. Each integration segment stays in the rectangle when z does; hence the integrands and reconstructed values agree. The same holds if H is changed only for x outside [0,1]. This is also the content of `uniqMFP_reconstructU_congr` in `UniquenessMFP.lean`, lines 79–100. No quotient or almost-everywhere representative is claimed: these are classical, pointwise functions. For arbitrary a.e.-equal nonsmooth functions, pointwise differentiation need not be invariant, and the note makes no such claim.
- **Characterization of the source object: PASS.** For the stated regular positive-mass inputs this is the source's normalized reconstruction, not merely a function consistent with selected properties. The source does not impose an additional arbitrary time function; its boundary time integral fixes that function. Producing an MFP solution additionally requires the associated PDE and boundary conditions, and the note sends that assertion to the Linking Lemma notes instead of asserting it unconditionally here.
- **Arbitrary choice and default values: PASS for the claimed correspondence, with the explicit totalization caveat.** There is no project `Classical.choose` and no free reconstruction constant. Mathlib's `fderivWithin` internally selects a derivative when necessary; for T>0 the closed rectangle has unique derivatives and C² regularity supplies them, so the result cannot depend on that selection. For T=0 uniqueness of the full derivative can fail, and for bad inputs derivatives, division, suprema, or integrals may supply default values. The linked Partial Derivatives/Perspective notes and this note exclude these cases from the paper correspondence; this audit does not certify those values as classical reconstructions.

## Vacuity, defaults, regularity, and scope

The sufficient conditions have genuine instances. For any T>0, take H(x,p)=p²/2+x, DpH(x,p)=p, m₀=mT=1, and φ(t,x)=x. Then L(x,v)=v²/2−x, Fj along φ is 0, Fm along φ is −x, and the reconstruction is u=0. These data also satisfy the classical associated equation and boundary data, and (u,m)=(0,1) solves the ranking system. Thus the source interpretation is not supported only by an empty premise set.

For the intended smooth inputs, the proof of integrability is substantive: φt and φx are continuous on the compact closed rectangle, φx has a strictly positive minimum, and Assumption 1 makes L and DvL continuous on [0,1]×ℝ. Consequently the two coefficient compositions are continuous on the closed rectangle; their restrictions to both finite integration segments are interval-integrable. Superlinearity plus continuity makes the real supremum defining L finite and attained; strict positive Hessian gives the classical Legendre derivative. Therefore none of the relevant 0 fallbacks is used. These facts do not require φ to solve the associated PDE.

I independently checked the note's warning example. With T=1, H(x,p)=p²/2, and φ(t,x)=t+x², the within derivatives on the genuine rectangle are φt=1 and φx=2x. For y>0, Fj along φ is −1/(2y), which is not Lebesgue integrable on (0,1). At x=0 the encoded ratio −1/0 is 0, L(0)=0 and DvL(0)=0, so Fm along φ at (s,0) is 0. Accordingly both Lean integrals in the asserted value at (1/2,1) are 0. The ordinary spatial integral does not exist; the note explicitly says so. This is a valid counterexample to an *unqualified* reconstruction claim, but not to this note's carefully qualified Statement. Mathlib's `intervalIntegral.integral_undef` confirms the advertised fallback.

There is no weak theorem masquerading as the Linking Lemma: this is labelled a definition and makes the solution assertion only by referring to the separate theorem. No existential constants or witnesses occur in its formal conclusion; the value is fixed by T, H, φ and (t,x). The mathematical wording is readable, and the concrete one-dimensional rectangular setting matches the paper. The compact-support-on-a-restricted-measure, L∞ duality, vector-target, and L¹ weak-subsequence traps do not occur in this definition. The derivative, integral and zero-division traps do occur, and are addressed explicitly above.

## Mechanical warnings and scope of verification

The definition closure inspected directly is `reconstructU`, `FjAlong`, `FmAlong`, `Fj`, `Fm`, `DvL`, `lagrangian`, `partialT`, `partialX`, `closedRect`, and `SpaceTime`, together with Mathlib operations. It contains no project-defined nullary proposition or theorem disguised as a proposition-valued constant. The coordinating auditor ran read-only `python3 tools/mfg.py coherence`: it inspected 686 notes and exited 1 with six generated-state problems. This note's generated book fragment does not match the note; the other three requested notes have the same problem, and the built book edition and `docs/ledger.csv` are stale. Thus the generated book/ledger cannot serve as evidence for the current prose, and this comparison uses the actual note and Lean instead. Coherence printed no disguised-Prop or other semantic warning for this target. Its three unrelated proof-done/task-open warnings (`GPSM15-Lemma-Parameters`, `GPSM15-Remark-Threshold`, `GPSM16-Lemma-Parameters`) and 331 upstream declarations without notes do not add a hypothesis or alter this definition. No generated file was changed. No build was run and no proof-check claim is made by this comparison.

Verdict: PASS

The source formula, the qualified prose definition, and Lean agree. The note now exposes the nonintegrable-integral fallback in the Statement and states a sufficient classical domain where no junk value enters. The audit approves that explicit definition and its stated correspondence, not an unconditional solution theorem for arbitrary functions.
