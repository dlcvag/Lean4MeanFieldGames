# Fidelity audit: FGU-Periodic-Function

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

The source uses T^d throughout (lines 244–256 and 367). A function on the quotient R^d/Z^d corresponds exactly to a function on R^d invariant under every integer translation: for every x and every z in Z^d, f(x+z)=f(x). This is pointwise descent, with no measurability or regularity implicit in the definition of periodicity itself.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe u_1 | typing | Universe of the codomain |
| d : ℕ | standing | Finite torus dimension |
| X : Type u_1 | typing | Codomain of a function; descent requires no algebra or topology |
| f : Point d → X | typing | Lift of the source torus function |
| k : Fin d → ℤ | standing | Every lattice translation |
| x : Point d | standing | Every point of the lift |

Verdict: PASS

The note explicitly describes an encoding of the torus domain rather than a printed source definition. The Lean predicate quantifies over every integer vector k and every real vector x and asserts f(x+k)=f(x), exactly as the Statement. Quantifier order between these two universals is immaterial. No coordinate, fundamental-cell boundary, or negative integer translation is omitted.

Definition verdicts:
- Body: PASS. All lattice translations, not a single period or only almost-everywhere invariance, occur.
- Carrier/type: PASS. Point d is finite real coordinate space. An arbitrary Type-valued codomain is just the minimal typing of set-theoretic descent, with the immediate uses stated in Fidelity; it imposes no mathematical hypothesis on source functions.
- Representatives: PASS. If x and y represent the same torus point, y=x+k for an integer vector, hence f(y)=f(x). Conversely a function on the quotient pulls back to this predicate. Thus it is precisely independence of the point representative, not merely compatibility with one chosen fundamental cell. This is not a claim of invariance under arbitrary a.e. modifications of a nonperiodic lift.
- Characterization: PASS by the two directions of descent just proved. For d=0 the lattice and coordinate space are singletons and the condition is correctly automatic.
- Arbitrary choice: PASS. The body contains no choice, junk branch, integral or derivative. Constructing a quotient function from the invariance proof gives the same value for every representative.

Constant functions are periodic and a coordinate function x↦x_i is not in positive dimension, so the predicate discriminates the intended behavior. Smoothness and measurability are correctly separate requirements; it neither overstates Sobolev regularity nor substitutes for a paper theorem.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
