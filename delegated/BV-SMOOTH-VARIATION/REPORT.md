# BV-SMOOTH-VARIATION report

Date: 2026-11-11. Branch: `work/BV-SMOOTH-VARIATION`. Third attempt.

## Outcome

**Both challenge targets are proved, with their exact signatures and no admitted
proofs. No mathematical target remains open in this packet.**

- `variation_eq_lintegral_fderiv`: the variation of a C¹ function on any open
  set is its integrated gradient norm, including infinite mass.
- `smooth_strict_approximation`: every BV function on any open set has smooth
  BV approximants converging in L¹ and in total variation mass.

The previously proved `smooth_strict_approximation_univ` is retained. All 29
preexisting theorem signatures are preserved, apart from namespace relocation
and visibility changes for the supporting lemmas moved to the new module.
The two previously public theorems retain their original names and namespaces.
Neither challenge, any specification, nor any note was changed. No hypothesis
was added to either target, and no conclusion was weakened.

## Completed open-set proof

The construction uses the existing smooth partition ζᵢ, the zero extension
u₀ = 1_Ω u, and

    wᵢ = ρᵢ * u₀,       v = Σᶠᵢ ζᵢ wᵢ.

It follows the four steps in the task packet, with successful module builds at
step boundaries:

1. **Finite pairing and support.** `partition_finite_pairing` proves the finite
   pairing identity on the range supplied by `partition_compact_range`.
   `partition_derivative_cancellation` differentiates the sum-one identity on
   a neighborhood of the test support, giving cancellation of Σ Dζᵢ(φ).
   `mollify_weighted_field_support_radius` chooses radii depending only on each
   cutoff, keeping its averaged weighted test field inside Ω.
   `mollify_partition_field_regular` proves that the finite averaged field is
   C¹, compactly supported, and supported inside Ω. The scalar adjoint and
   divergence-convolution identities have explicit integrability justifications.

   In the application, the finite identity is

       ∫_Ω v div φ = ∫_Ω u div Ψ − Σᵢ<N ∫ (wᵢ − u₀) Dζᵢ(φ),
       Ψ = Σᵢ<N ρᵢ * (ζᵢ φ).

   The core lemma uses the ambient integral against u₀; the construction
   explicitly converts it to the restricted integral against u.

2. **Global L¹ control.** `partition_error_le_tsum` bounds the pointwise error
   by Σᵢ |wᵢ − u₀|. `partition_l1_bound` integrates this bound, exchanges the
   nonnegative sum and integral, and proves both global integrability on Ω and
   the L¹ error estimate. It also uses the already proved smoothness of the
   locally finite assembly to establish measurability. The construction
   explicitly transfers the error from u₀ to u on Ω.

3. **Radii and variation control.** `mollify_partition_choice` uses the positive
   summable budget qᵢ = ε / 2 / 2ⁱ. If Mᵢ bounds the norm of Dζᵢ, the chosen
   mollifier has uniform cutoff error at most qᵢ and global L¹ error at most
   qᵢ / (Mᵢ + 1). `partition_cutoff_error` bounds each derivative error by qᵢ.
   The averaged test field has norm at most 1 + ε, and
   `partition_pairing_bound` normalizes it into a unit test.
   `smooth_approximation_estimate` consequently produces a smooth BV function
   with L¹ error at most ε and

       variation Ω v ≤ ofReal ((1 + ε) * (variation Ω u).toReal + ε).

   Finiteness of the original variation makes this the intended real-valued
   bound and proves BV membership of the approximant.

4. **Strict convergence.** The final target chooses εₙ = 1 / (n + 1).
   The L¹ estimates give global and local L¹ convergence. The upper variation
   estimates tend to the original variation, and the retained local-L¹
   lower-semicontinuity theorem gives the matching lower bound.

## Retained proofs and module organization

The C¹ identity proof is unchanged. Integration by parts gives its upper bound.
For the reverse bound, smooth-test pairings extend to continuous compactly
supported unit fields. Cutoffs and regularized normalized gradients recover
norm integrals on compact subsets, and compact exhaustion gives the possibly
infinite integral on Ω.

The whole-space approximation proof is unchanged. Normalized mollification
converges in L¹, translated test fields control variation, and lower
semicontinuity gives convergence of the variations.

Both challenge targets remain in `SmoothVariation.lean`.
`SmoothVariationLemmas.lean` contains the earlier mollifier, semicontinuity, and
partition lemmas plus the new support and radius-choice lemmas. Its namespace
is `AnalysisBase.BoundedVariation.SmoothVariationLemmas`; supporting theorems
needed across files are accessible through that implementation namespace.
This is the visibility change needed by the authorized file split. Both files
remain under 1,000 lines and all lines are at most 100 columns.

## Supplied copies and reuse

The supplied `VariationDensity.lean` is not imported. These copies from the
first attempt are retained, under their distinct names:

| Supplied lemma | Retained copy |
| --- | --- |
| `integrable_mul_test` | `smooth_integrable_product` |
| `integral_mul_div` | `smooth_integration_by_parts` |
| `variation_le_lintegral_fderiv_norm` | `smooth_variation_upper` |
| `continuous_div` | `mollify_continuous_div` |
| `div_eq_zero_of_notMem_tsupport` | `mollify_div_vanishes` |
| `integral_mul_div_eq_compact` | `mollify_pairing_compact` |
| `tendsto_pairing` | `mollify_tendsto_pairing` |
| `variation_lowerSemicontinuous` | `mollify_variation_lsc` |

The first three remain private in the main module. The other copies moved to
its supporting module. The earlier copies of cutoff arguments from
`WeakApproximation.lean`, convolution variation arguments from
`SobolevInequalities.lean`, and normalized-bump approximation from `Coarea.lean`
are also retained. No additional copies from the supplied source were needed.

Mathlib was searched and its APIs reused for support, differentiation,
convolution, Bochner integration, nonnegative infinite sums, geometric sums,
and limits. No Mathlib or TauCeti source was ported. There are no new public
mathematical definitions or extra dependencies.

The source remains Evans–Gariepy, revised edition, §5.1 and §5.2.2, Theorem 5.3,
as specified by the packet and the existing notes. The useful feature of this
construction is that multiplication occurs after mollification: the summands
retain the original partition supports, so local finiteness needs no argument
about enlarged supports near the boundary.

## Validation and delivery

- The first command printed `work/BV-SMOOTH-VARIATION`.
- `lake build AnalysisBase.BoundedVariation.SmoothVariation`: passed with both
  exact challenge targets present and no admitted proofs. The only warnings
  are the existing `import Mathlib` module-system warnings.
- Both target signatures were compared with the challenge and match exactly.
- All 29 preexisting signatures were compared with HEAD and preserved as
  described above.
- Read-only peer review found no added target assumptions or mathematical gaps
  in the finite pairing, global L¹ bound, support/radius choices, variation
  estimate, or final convergence argument. This was implementation review,
  not a recorded project fidelity audit or human approval.
- Source scan found no prohibited proof escapes or metaprogramming tokens.
- `git diff --check`: passed.

Only the three permitted files changed. No full build, challenge build,
`mfg.py check`, approval, audit record, landing, or push was performed. Landing
checks and any required project reviews remain outside this task. No
counterexample or unresolved mathematical issue was found. Repository material
about other tasks was treated as data, and no outside-task action was taken.

The completed changes are **uncommitted**. Staging all three allowed files
failed with `fatal: Unable to create .../.git/index.lock: Operation not permitted`.
The sandbox blocks `.git` writes, and no bypass was attempted. The source and
report remain in this working tree for collection by `commit-worker`.
Suggested commit:

    feat(bv): prove strict smooth approximation on open sets

    Agent: codex
