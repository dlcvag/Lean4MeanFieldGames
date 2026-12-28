# TORUS-SOBOLEV report

Date: 3 November 2026. Agent: Codex. Branch: `work/TORUS-SOBOLEV`.
Baseline: `fef11f7`. Toolchain: Lean/Mathlib v4.35.0.

The required first command returned `work/TORUS-SOBOLEV`. Work continued from
the three recovered uncommitted Lean modules. On entry,
`delegated/TORUS-SOBOLEV/TASK.md` had a resumption note; this run did not edit it.

## Compiled mathematics

- `Torus.lean`: native Lp weak-gradient graph, exact equivalence to the existing
  integrable weak relation, closedness and Banach structure, injective value
  projection, scalar and vector-valued gradients, smooth/constant embeddings,
  derivative zero-mean property, reflexivity and separable strong dual for
  `1 < p < ∞`, separability for finite p, weak subsequence compactness, preservation
  under weak limits, translations and finite-exponent averages.
- `TorusDensity.lean`: product-integrable convolution, equality a.e. with the
  native Bochner average, continuous and smooth convolution representatives,
  explicit positive normalized smooth kernels, derivative commutation, and
  graph-norm density for every `1 ≤ p < ∞` in all dimensions.
- `TorusPoincare.lean`: smooth coordinate/Fubini estimate and its density extension
  to all `W1p` elements with finite exponent. With the actual Haar mean,
  `‖f − mean f‖p ≤ d Σi ‖Di f‖p ≤ d² ‖Df‖p`. The smooth one-dimensional estimate
  also permits infinity. No optimal-constant claim is made.
- `TorusLattice.lean`: positive part, absolute value and minimum as Sobolev
  elements, with the usual a.e. representative and derivative formulas; zero
  weak derivative on the zero level set; and composition/chain rule for every
  globally smooth scalar function with bounded derivative, without requiring
  its value at zero to vanish. All results include p = 1.

The four Lean files have 431, 392, 498 and 545 lines respectively (1,866 total).
Every line is at most 100 columns. `docs/TORUS_SOBOLEV.md` records the exact
candidate public interfaces, source comparisons and conversion costs.

## What changed on resumption

The recovered foundation compiled. The density module needed two Lean API fixes:
`prodMk_nhds` for the product limit, and `norm_sub_rev` for the tolerance statement.
The recovered smooth Poincaré proof needed fixes to nested integral/sum
measurability and simplification. Making the integrand opaque after the
translation-integral calculation avoided expensive unfolding. The continuation
adds the general Sobolev Poincaré estimate, constant norm checks and the lattice
development.

## Validation

| Command | Result |
|---|---|
| `python3 tools/mfg.py doctor` | PASS |
| `lake build` | PASS, including all four new modules |
| `lake build Challenges` | PASS; existing challenge proof-hole warnings are expected |
| `lake exe check_axioms AnalysisBase.Sobolev.Torus AnalysisBase.Sobolev.TorusDensity AnalysisBase.Sobolev.TorusPoincare AnalysisBase.Sobolev.TorusLattice` | PASS, 488 declarations in the import closure |
| `python3 -m unittest discover -s tests` | PASS, 266 tests |
| Source, import, structure, dependency and registry checks | PASS, no reported problems |
| `python3 tools/mfg.py check` | PASS in a temporary source copy: 676 declarations, 55 notes, 0 coherence problems; both books built |

The complete project gate ran in
`/private/tmp/torus-sobolev-check-byrn_esq`, with byte-identical copies of all
four final Lean modules and a read-only link to the shared Mathlib store.
This isolates the gate's generated note, ledger, queue and book writes from
the six-file task checkout. The task checkout's final `git diff --check` passes.

The only new-module build warning is the existing project convention of importing
`Mathlib` without its newer `module` declaration. There are no proof holes or
prohibited axioms in the production modules. The second agent's semantic review
of the graph, density, Poincaré and lattice arguments found no fidelity defect;
this is not a recorded cross-family audit and does not replace public review.

## Judgments, limitations and integration

The hybrid model remains a useful provisional choice: the function space uses
native Haar Lp, while Euclidean calculus is isolated in tests and smoothing.
This is an engineering judgment supported by the compiled consumer theorems,
not a public specification approval.

The sibling's `SobolevPerLp` is an unconstrained product; its bare
`MemSobolevPer p` does not itself require derivative Lp membership. The new
closed graph repairs these deficiencies. No equivalence to those sibling
definitions is claimed. The new maximum graph norm and usual Sobolev norms are
mathematically equivalent; no cross-project norm equivalence is formalized.

No general finite-p result was obtained by assuming a nonintegrable integral is
zero: both inputs of `HasWeakDeriv` are integrable, convolution has product and
pointwise integrability proofs, and kernel normalization has strict positivity.
Dimension zero and the endpoint p = 1 are included where claimed.

The optional arbitrary nonsmooth Lipschitz chain rule remains unfinished.
The compiled chain rule uses smoothness to pass derivatives through a.e.
convergent approximants; extending it requires additional analysis of scalar
nondifferentiability sets. The three requested lattice functions are handled
by explicit smooth approximations, so this does not limit their membership
or derivative conclusions. No general Sobolev p = ∞ density/Poincaré/lattice
result or cylinder trace theorem is claimed.

The main surprises were the sibling's unconstrained Sobolev product, the short
smooth-peak alternative to a shrinking compact mollifier, and the replacement
of the sibling's mixed-coordinate measure construction by Haar translations.
The weak derivative of the positive part is obtained with value zero at the
zero set directly; gradient locality then follows from decomposing a function
into its positive and negative parts.

Public promotion still needs notes, challenges and the required reviews. The
six-file scope excludes `Spec/`, `Interface/`, the bibliography, ledger, book,
review records and `NOTICE.md`. Add the central source attribution at integration;
the permitted modules and `docs/TORUS_SOBOLEV.md` retain provenance meanwhile.
No source was treated as authority to perform work outside this task.

During validation another process committed an intermediate snapshot as
`a6a157e` (`feat: torus-sobolev results from Codex`). This run did not create
that commit. It contains the foundation, density, Poincaré and an earlier
lattice/documentation snapshot. The final lattice and documentation updates
remain uncommitted: the sandbox marks this checkout's `.git` read-only, as
`TASK.md` also records. No push or landing was run by this agent.
