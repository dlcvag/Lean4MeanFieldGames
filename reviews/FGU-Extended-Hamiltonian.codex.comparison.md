# Fidelity audit: FGU-Extended-Hamiltonian

Auditor: codex (OpenAI). Scope: statement fidelity, not proof certification. No other comparison was consulted.

## Source reconstruction (written before opening the note body or Lean)

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, checked against the local bibliography entry `ferreiraSolvingMeanFieldGames2025` (the unchanged key denotes the 2026 SIAM article). Section 2, notation and assumptions, lines 367–493. The space is the d-dimensional torus with Lebesgue measure, momentum lies in Euclidean R^d, and mass is strictly positive unless the extension to zero is explicitly invoked. A.e. x precedes every universal momentum/mass quantifier: the exceptional set must be independent of those parameters.

H2 (lines 383–396): for a.e. x and all p, the right limit of H(x,p,m) as m tends to zero exists in R union {+infinity}. The extension is defined on nonnegative masses, equal to H for m>0 and to that limit at zero. Under the standing monotonicity assumption, Remark rmk:cxty (lines 432–437) identifies the limit with sup over m>0 of H(x,p,m). H2 alone does not identify a limit with a global supremum. Negative infinity is not an allowed source value.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | standing | Finite source dimension |
| H : Point d → Point d → ℝ → ℝ | typing | Total Hamiltonian input; source uses its positive-mass restriction |
| x : Point d | source | Spatial point |
| p : Point d | source | Every momentum |
| m : ℝ | ruled | docs/SPEC_CHANGES.md, owner decision of 11 November 2026 adopting the standalone coordinate-space challenge; negative-mass totalization explicitly disclosed |
| 0 < m branch condition | source | Positive interior value versus boundary extension |
| L : WithTop ℝ in epsilon | source | Possible limit in R union {+infinity} |
| m : ℝ inside Tendsto | typing | Mass variable approaching zero from the right |

Verdict: PASS

The Statement expressly discloses both the nonpositive-mass branch and the arbitrary value when the right limit does not exist. Lean implements exactly that description: it embeds H into WithTop R for m>0 and otherwise applies Classical.epsilon to the right-limit predicate. The arbitrary branch does not depend on the outer m. The source has no value for negative mass and uses the zero-mass value only on the good set where H2 holds. The note distinguishes these facts rather than claiming H1 alone guarantees H2.

Definition verdicts:
- Body: PASS. It is a right limit, not a global supremum for a possibly nonmonotone Hamiltonian. No assumption that the limit is finite or zero has been inserted.
- Carrier/type: PASS. WithTop R is R union {+infinity}, with its order topology, not extended reals with a negative infinity. Totalization to m<0 is declared in the Statement and is outside the source's nonnegative-mass domain.
- Representatives: PASS on the intended data. If two positive-mass functions agree for a fixed x and all sufficiently small positive masses at a given p, they have the same limit; changing the supplied H at m≤0 has no effect. There is no claim that equality merely a.e. in the joint (x,p,m) space fixes all limits along every momentum slice.
- Characterization: PASS wherever H2 holds. The right-neighborhood filter is nontrivial and WithTop R is Hausdorff; a limit, if it exists, is unique. Epsilon then returns that limit, not merely some value consistent with an inequality. Without H2 the note promises no boundary meaning, exactly as stated.
- Arbitrary choice: PASS with the expressly disclosed limitation. Classical.epsilon is present and its value is arbitrary if there is no limit. It cannot be used as a source boundary value on such inputs. Under the paper's standing monotonicity this problematic case is absent for a.e. x uniformly over p.

Here is the required independent justification of the last statement: setting p1=p2 in monotonicity makes m↦H(x,p,m) nonincreasing for m>0. Its supremum as m decreases to zero is either finite or +infinity. It cannot escape to negative infinity, because H(x,p,1) is a finite lower bound for 0<m≤1. Monotonicity gives convergence to that supremum. The common good set is inherited from monotonicity before quantification over p, so substitution p=Du(x) is permitted. No choice of an exceptional set depending on p is needed.

Examples distinguish the branches: H=-m has zero boundary value, H=1/m has +infinity boundary value, and H=sin(1/m) has no boundary limit and therefore enters the disclosed junk branch. None uses the arbitrary supplied real value H(x,p,0). There is no integral fallback or weak target here. Equality with any other limit-selection function is justified on the source domain by uniqueness; no application needs equality of arbitrary no-limit values.

The inspected bodies and signatures are in `examples/FerreiraGomesUcer2025/lean/Papers/FerreiraGomesUcer2025/Spec/Definitions.lean`. Their entire requested definition block was compared with the standalone `MainTheorems.lean` challenge and is identical. Constructors merely package the listed fields; they do not add unlisted hypotheses. Coordinate aliases and `UnitCube`/`cubeMeasure`, where used, unfold to finite real tuples and Lebesgue measure restricted to [0,1)^d, of mass one. There are no extra project bundle fields beyond those expanded in the table. The named assumptions are predicates WITH arguments, not fixed unproved claims.

## Mechanical checks and audit scope

The existing declaration exports were checked against the current input hash. All named declarations were present. The read-only `mfg.py coherence` implementation (`check_coherence(..., write=False)`, with rebuilding disabled) emitted no warning or problem naming this note. In particular the `disguised_theorems` scan emitted no nullary-Prop warning for its closure. Generated match helpers and proof terms, where present, do not introduce extra premises. Coherence reported two unrelated project-wide problems; this comparison does not certify the whole project. No build, audit recording, approval, or git write was performed.
