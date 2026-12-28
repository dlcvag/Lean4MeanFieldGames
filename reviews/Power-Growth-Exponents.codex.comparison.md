# Fidelity comparison: Power-Growth-Exponents

## Source reconstruction (written before reading the note or Lean)

The source is Ferreira, Gomes and Ucer, *Solving Mean-Field Games with
Monotonicity Methods in Banach Spaces*,
`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`,
lines 457–493, especially equation `eq:gamma`. The worktree has no literature
folder; the source was read from the main checkout's literature folder.

The growth assumptions quantify existentially over real constants C > 0,
alpha > 1 and beta > 0, for a Hamiltonian on the torus times real momentum
space times strictly positive densities. Their estimates hold for almost every
spatial point and every momentum and positive density. Congestion additionally
has tau in [0,1]; weak growth has a continuous majorant. The manuscript's
standing monotonicity and Hamiltonian regularity assumptions govern that PDE
context. None of H, C, dimension, tau, momentum, density, or spatial point enters
the exponent formulas.

Once any such parameters are fixed, equation `eq:gamma` defines beta-bar = beta+1
and gamma-bar = alpha*(beta+1)/beta. The next sentence declares primes to mean
conjugate exponents. Thus beta-bar-prime = (beta+1)/beta, since beta > 0 and
1/(beta+1) + beta/(beta+1) = 1. The exponents are finite real numbers greater
than one; gamma-bar = alpha*beta-bar-prime. The source does not assert conjugacy
at beta = 0 or for arbitrary negative beta. These are definitions parameterized
by the chosen growth exponents, not an existence theorem for a PDE solution.

## Source against note; note against Lean

Verdict: PASS

The note faithfully records the three formulas and explicitly separates their
total real-valued implementation from their interpretation as integrability
and conjugate exponents under the paper's growth assumptions. It does not
assert Hölder conjugacy at the totalized zero-denominator value. The citation
key exists in `bibliography/mfgv10_nn.bib:6971` and identifies the same title and
authors as the source. The key and note use the 2025 preprint year; the
bibliography records the 2026 journal publication. The audit uses the revised
TeX passage actually cited, not an inferred journal equation number.

The bodies at `lean/MFG/Spec/Systems/PowerGrowth.lean:72`,
`lean/MFG/Spec/Systems/PowerGrowth.lean:75` and
`lean/MFG/Spec/Systems/PowerGrowth.lean:78` are respectively
`β + 1`, `α * (β + 1) / β`, and `(β + 1) / β`, all in the namespace
`MFG.Systems.PowerGrowth`. There is no challenge. The preceding file-level
`variable {d : ℕ}` does not become a binder of any of these definitions: none
uses d. Nor does any of these definitions use a project structure or bundle.
The other structures in the same file are not dependencies of these formulas.

The source chooses alpha and beta as growth witnesses; the definitions take
them as explicit arguments, which allows any such choice. Omitting H and its
analytic hypotheses from arithmetic definitions loses no dependence: the
formulas depend only on the displayed real parameters. Keeping total real
operations is not a claim that arbitrary real inputs are admissible PDE
exponents. The note expressly documents that distinction. No new mathematical
setting or generalized PDE theorem is being asserted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `betaBar`: explicit `β : ℝ`, the source density-growth parameter | source |
| `gammaBar`: explicit `α : ℝ`, the source momentum-growth parameter | source |
| `gammaBar`: explicit `β : ℝ`, the source density-growth parameter | source |
| `betaBar'`: explicit `β : ℝ`, the source density-growth parameter | source |

There are no implicit parameters, typeclass binders, propositional hypotheses,
or structure fields in the three declarations. The real arithmetic instances
are fixed upstream instances, not quantified assumptions. Source restrictions
alpha > 1 and beta > 0 are the domain of the exponent interpretation, not Lean
hypotheses hidden inside these definitions. They are stated in the note and
appear explicitly in the relevant property theorems.

## Separate definition checks

| Definition | Body | Carrier/type | Independence of representatives | Characterization | Arbitrary choice |
|---|---|---|---|---|---|
| `betaBar` | PASS: exactly beta+1 | PASS: real to real | PASS: no quotient or representative | PASS: exactly the density exponent on the source domain | PASS: no choice or fallback |
| `gammaBar` | PASS: exactly alpha*(beta+1)/beta | PASS: two reals to real | PASS: no quotient or representative | PASS: exactly the gradient exponent on the source domain | PASS: standard total division only; beta=0 is explicitly excluded from the source interpretation |
| `betaBar'` | PASS: exactly (beta+1)/beta | PASS: real to real | PASS: no quotient or representative | PASS: the unique finite conjugate of beta+1 when beta>0 | PASS: standard total division only; the zero value at beta=0 is documented, not claimed to be a conjugate |

For characterization, beta > 0 implies beta+1 > 1 and
(beta+1)/beta = 1+1/beta > 1. Their reciprocals add to one. Conversely, solving
1/(beta+1)+1/q=1 for a finite q>1 yields q=(beta+1)/beta, so the definition is
not merely consistent with conjugacy. Alpha > 1 then makes gamma-bar > 1.
The identity gamma-bar = alpha*beta-bar-prime is associativity of real division
and multiplication, valid even for beta=0 in Lean. The definition docstring
“Conjugate exponent for the potential” is interpreted in the source's growth
regime, which the note explicitly supplies.

## Vacuity, endpoints, dependencies and traps

The definitions have no hypotheses and therefore cannot hide an inconsistent
premise. A concrete admissible choice is alpha=2, beta=1, giving beta-bar=2,
gamma-bar=4, and beta-bar-prime=2. At beta=0 Lean gives beta-bar=1 and the other
two values zero. Zero is not the usual conjugate of one (the endpoint would
require infinity); the note explicitly describes this totalization and only
claims conjugacy for beta>0. At beta=-1, beta-bar and beta-bar-prime are both
zero, likewise outside that claim. Alpha=1 yields gamma-bar=beta-bar-prime
when beta>0; alpha>1 is required where the paper uses its stronger growth
regime. No endpoint is silently included in the paper interpretation.

There are no derivatives, integrals, infima, suprema, arbitrary witnesses,
`Classical.choose`, or quotient representatives in these definitions. The
outputs depend only on beta (density and dual density) or alpha and beta
(gradient), exactly as the source prescribes. There is no theorem conclusion
with an existential constant or witness to audit here.

The note's supplementary claims match the signatures and proofs in
`lean/MFG/Systems/PowerGrowth.lean:51` through line 85: positivity of beta
suffices for density conjugacy and cancellation, alpha>1 and beta>0 imply the
gradient bound, and the algebraic identity `gammaBar_eq` has no hypotheses.
The drift identity uses alpha>1 to exclude alpha=0, and needs no restriction
on beta. These checks support the wording; they do not certify the rest of the
power-growth PDE theory.

The target is intentionally a definition of three exponents, not a weak lemma
substituted for the paper's solution-existence theorem. The notation and
parameters have direct uses in the product spaces and Hölder pairings named
in the note. The compact-support, L-infinity duality, vector-target, and weak
L1 compactness traps do not arise in scalar arithmetic definitions.

## Mechanical checks

`mfg.py coherence` completed with one global problem: `docs/ledger.csv` is out
of date. It also reported 367 upstream declarations without notes. It printed
no statement-specific warning for these three definitions, and no zero-argument
Prop warning. Direct inspection confirms their closures contain real arithmetic,
not a project Prop-valued assumption. The global ledger finding is not a
counterexample to their fidelity; no generated record was changed.

`mfg.py audit-form` checks this comparison's verdict and binder table. This
is a source and declaration audit; no compilation or audit-recording command
was run, and no other system's comparison was read.
