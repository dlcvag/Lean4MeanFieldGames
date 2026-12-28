# AshrafyanGomes2026

The companion package for Ashrafyan and Gomes, *Quantifying and minimizing collision intensity in stationary crowd flow* (arXiv:2611.07837). Its record is `paper_registry/AshrafyanGomes2026.toml`, its notes are in `vault/Papers/AshrafyanGomes2026/`, and "Paper packages" in section 2 of `plan.md` gives the rules.

| Path | Holds |
|---|---|
| `Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean` | The statement: every definition and the main theorems, in one file that imports Mathlib only |
| `lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean` | An identical copy of those definitions, in the same order, for the proofs to use |
| `lean/Papers/AshrafyanGomes2026/` | Proofs, which may use the Lean4MFG library |

Build it from this folder, after the library is built:

```bash
lake build
```

<!-- paper-status:start -->
## Status

Written by `python3 tools/mfg.py papers --write` from `docs/ledger.csv` and `paper_registry/AshrafyanGomes2026.toml`: don't edit between the markers. The same facts are in `formalization.yaml`, for a program to read.

Of the 32 results tracked here, 32 are proved, 32 pass the comparison with the challenge, and 32 have an approved statement.

| Result | Lean declaration | Proof | Challenge comparison | Statement review | Correspondence with the paper |
|---|---|---|---|---|---|
| [The BD norm of D^$^\perp$$\psi$ (equation 4.12)](../../vault/Papers/AshrafyanGomes2026/AG-BD-Norm-Identity.md) | `CrowdCollision.bdNorm_perpGrad` | Proved | pass | approved | generalized |
| [The admissible class lies in the relaxed class (Section 5.1)](../../vault/Papers/AshrafyanGomes2026/AG-Class-Inclusion.md) | `CrowdCollision.classA_subset_classB` | Proved | pass | approved | generalized |
| [Coercivity of $TD^2$ modulo the kernel (Proposition 4.4)](../../vault/Papers/AshrafyanGomes2026/AG-Coercivity.md) | `CrowdCollision.dense_coercivity` | Proved | pass | approved | exact |
| [Closed form of the collision integral (Proposition 3.2)](../../vault/Papers/AshrafyanGomes2026/AG-Collision-Integral-Closed-Form.md) | `CrowdCollision.collisionIntegral_closedForm` | Proved | pass | approved | exact |
| [Duality and optimality (Proposition 5.7)](../../vault/Papers/AshrafyanGomes2026/AG-Dense-Duality.md) | `CrowdCollision.dense_duality_optimality` | Proved | pass | approved | generalized |
| [Pointwise energy identities for the dense flow (Section 4.2)](../../vault/Papers/AshrafyanGomes2026/AG-Dense-Energy-Density.md) | `CrowdCollision.charpoly_symVelGrad` | Proved | pass | approved | exact |
| [The total collision functional of a dense flow is J (Section 4.2)](../../vault/Papers/AshrafyanGomes2026/AG-Dense-Energy-Reduction.md) | `CrowdCollision.tendsto_influx_div_perpGrad` | Proved | pass | approved | exact |
| [Failure of coercivity on a disk (Example 4.3)](../../vault/Papers/AshrafyanGomes2026/AG-Disk-Coercivity-Failure.md) | `CrowdCollision.disk_coercivity_failure` | Proved | pass | approved | exact |
| [The saddle flow on a disk (Section 6.4)](../../vault/Papers/AshrafyanGomes2026/AG-Disk-Saddle.md) | `CrowdCollision.hasDerivAt_saddle_trace` | Proved | pass | approved | exact |
| [The saddle problem on a disk has a minimizer (Section 6.4)](../../vault/Papers/AshrafyanGomes2026/AG-Disk-Saddle-Attained.md) | `CrowdCollision.diskSaddle_min_attained` | Proved | pass | approved | exact |
| [Two readings of the relaxed energy (Section 5.1)](../../vault/Papers/AshrafyanGomes2026/AG-Energy-Reading.md) | `CrowdCollision.energyB_eq_energyA` | Proved | pass | approved | exact |
| [Compactness with a fixed trace (Claim in Section 4.4)](../../vault/Papers/AshrafyanGomes2026/AG-Fixed-Trace-Compactness.md) | `CrowdCollision.fixedTrace_compactness` | Proved | pass | approved | exact |
| [Small-radius asymptotics of the influx (Lemma 3.1)](../../vault/Papers/AshrafyanGomes2026/AG-Influx-Asymptotics.md) | `CrowdCollision.influx_smallRadius` | Proved | pass | approved | generalized |
| [Geometry of the zero-trace kernel (Proposition 4.2)](../../vault/Papers/AshrafyanGomes2026/AG-Kernel-Geometry.md) | `CrowdCollision.zeroTraceKernel_geometry` | Proved | pass | approved | generalized |
| [The distributional kernel of TD$^2$ (Lemma 4.1)](../../vault/Papers/AshrafyanGomes2026/AG-Kernel-Lemma.md) | `CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc` | Proved | pass | approved | exact |
| [P$_0$ is a continuous linear projection onto the kernel (Proposition 4.4)](../../vault/Papers/AshrafyanGomes2026/AG-Kernel-Projection-Properties.md) | `CrowdCollision.kernelProj_isProjection` | Proved | pass | approved | generalized |
| [Interpretation of the disk normalization (Remark 4.5)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Interpretation.md) | `CrowdCollision.diskNormalization_unique` | Proved | pass | approved | generalized |
| [Invariance under the disk normalization (equation 4.16)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance.md) | `CrowdCollision.diskNormalization_invariance` | Proved | pass | approved | generalized |
| [Invariance under the normalization on any domain (equation 4.16)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance-Domains.md) | `CrowdCollision.normalization_invariance` | Proved | pass | approved | generalized |
| [The relaxation identity (Theorem 5.6)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxation-Identity.md) | `CrowdCollision.relaxation_identity_min` | Proved | pass | approved | generalized |
| [Limits of sequences with bounded energy (Lemma 5.1)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Closedness.md) | `CrowdCollision.relaxed_closedness` | Proved | pass | approved | generalized |
| [Compactness after normalization (Proposition 5.2)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Compactness.md) | `CrowdCollision.relaxed_compactness` | Proved | pass | approved | exact |
| [Lebesgue decomposition of the relaxed energy (Section 5.1)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Energy-Lebesgue.md) | `CrowdCollision.energyB_lebesgue` | Proved | pass | approved | exact |
| [Existence of a minimizer in $\mathcal B$ (Theorem 5.4)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Existence.md) | `CrowdCollision.relaxed_existence` | Proved | pass | approved | exact |
| [Compactness of relaxed energy sublevels (Corollary 5.3)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md) | `CrowdCollision.relaxed_sublevels` | Proved | pass | approved | generalized |
| [Radial flow through a curved passage (Proposition 6.1)](../../vault/Papers/AshrafyanGomes2026/AG-Sector-Radial-Flow.md) | `CrowdCollision.sectorStream_isMin` | Proved | pass | approved | exact |
| [Radial flow through a curved passage, either direction (Proposition 6.1)](../../vault/Papers/AshrafyanGomes2026/AG-Sector-Radial-Flow-Sign.md) | `CrowdCollision.sectorStream_isMin_of_ne` | Proved | pass | approved | exact |
| [Smooth sufficient condition for optimality (Proposition 5.8)](../../vault/Papers/AshrafyanGomes2026/AG-Smooth-Optimality.md) | `CrowdCollision.smooth_optimality` | Proved | pass | approved | exact |
| [Non-uniqueness on the square (Proposition 6.3)](../../vault/Papers/AshrafyanGomes2026/AG-Square-Nonuniqueness.md) | `CrowdCollision.squareFamily_nonuniqueness` | Proved | pass | approved | exact |
| [Boundary-preserving strict TD$^2$-recovery (Theorem 5.5)](../../vault/Papers/AshrafyanGomes2026/AG-Strict-Recovery.md) | `CrowdCollision.strict_recovery` | Proved | pass | approved | generalized |
| [Collision integral of a traceless matrix (Remark 3.3)](../../vault/Papers/AshrafyanGomes2026/AG-Traceless-Collision-Integral.md) | `CrowdCollision.collisionIntegral_of_trace_eq_zero` | Proved | pass | approved | exact |
| [Zero-energy minimizers (Corollary 6.2)](../../vault/Papers/AshrafyanGomes2026/AG-Zero-Energy-Minimizers.md) | `CrowdCollision.zeroCollision_minimizers` | Proved | pass | approved | generalized |

**Proof** says whether a proof with the challenge's exact name and statement compiles here, using no axiom but `propext`, `Classical.choice` and `Quot.sound`. **Challenge comparison** is `check_challenge`: the proved statement is the challenge's, which states its own definitions and imports Mathlib only. **Statement review** is the audit of the statement against the paper by model families that didn't write it (section 7 of `plan.md`). **Correspondence** is the registry's record: `exact`, `restricted`, `generalized` or `mismatch`.

The statements rest on 44 definitions of this package, 44 of them approved: `vault/Papers/AshrafyanGomes2026/`.

### Where a statement differs from the paper

- **lem:Fr_asymptotics**, [Small-radius asymptotics of the influx (Lemma 3.1)](../../vault/Papers/AshrafyanGomes2026/AG-Influx-Asymptotics.md) (generalized): Stated for every radius whose closed sup-norm neighbourhood of K lies in the domain, which includes the paper's range; A1 is read on compact subsets, and the limit in the paper's displayed consequence is a second part.
- **prop:dense_kernel_geometry**, [Geometry of the zero-trace kernel (Proposition 4.2)](../../vault/Papers/AshrafyanGomes2026/AG-Kernel-Geometry.md) (generalized): The Lipschitz boundary is replaced by the weaker condition that the boundary lies in the closure of the interior of the complement, and simple connectivity is not assumed.
- **eq:dense_normalization_invariance**, [Invariance under the disk normalization (equation 4.16)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance.md) (generalized): AG-Normalization-Invariance states it on a disk. AG-Normalization-Invariance-Domains (normalization_invariance and normalization_energy, added on 20 December 2026) states it for the projection of any set, with the paper's remark that off disks the normalization is the identity; no boundedness, connectedness or Lipschitz boundary is assumed.
- **rem:dense_normalization_interpretation**, [Interpretation of the disk normalization (Remark 4.5)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Interpretation.md) (generalized): Stated for psi in L^1, where the paper assumes W^{1,1}; uniqueness is equality almost everywhere.
- **lem:relaxed_dense_closedness**, [Limits of sequences with bounded energy (Lemma 5.1)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Closedness.md) (generalized): Stated on any open set and any psi_b, since the proof uses only openness. Weak-* convergence is tested against continuous compactly supported fields through representing measures.
- **cor:relaxed_sublevels**, [Compactness of relaxed energy sublevels (Corollary 5.3)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxed-Sublevels.md) (generalized): The unboundedness on a disk is proved in L^1, as the revision of 21 December 2026 states, and M is any finite value in [0, infinity). Compactness is sequential compactness. Depends on the library's BD compact embedding.
- **thm:TD_strict_recovery**, [Boundary-preserving strict TD$^2$-recovery (Theorem 5.5)](../../vault/Papers/AshrafyanGomes2026/AG-Strict-Recovery.md) (generalized): Stated on any open set, as the paper remarks that the proof uses only that Omega is open (line 1647). Weak-* convergence through representing measures; smoothness is on Omega.
- **thm:relaxed_dense_relaxation_identity**, [The relaxation identity (Theorem 5.6)](../../vault/Papers/AshrafyanGomes2026/AG-Relaxation-Identity.md) (generalized): Both equalities are stated on any open set and any psi_b. The paper writes min over B; the formal target states the equality of the infima, and attainment is Theorem 5.4.
- **prop:dense_duality**, [Duality and optimality (Proposition 5.7)](../../vault/Papers/AshrafyanGomes2026/AG-Dense-Duality.md) (generalized): The three assertions, joined in the one target dense_duality_optimality, are stated on any open set, for the lifting psi_b in A. The equality of min over B with the other two values is not repeated, since it is Theorems 5.4 and 5.6.
- **cor:zero_collision_minimizers**, [Zero-energy minimizers (Corollary 6.2)](../../vault/Papers/AshrafyanGomes2026/AG-Zero-Energy-Minimizers.md) (generalized): Part (i) is stated on any bounded open set, and part (ii) for a connected one under the boundary condition of AG-Kernel-Geometry in place of a Lipschitz boundary (the revision of 21 December 2026 drops simple connectivity, as the Lean does); the minima are stated as characterizations that imply the paper's equalities.
- **eq:dense_BD_norm**, [The BD norm of D^$^\perp$$\psi$ (equation 4.12)](../../vault/Papers/AshrafyanGomes2026/AG-BD-Norm-Identity.md) (generalized): The identity is stated in [0, infinity] for every integrable psi with an integrable weak gradient, without assuming that TD^2 psi is a measure.
- **prop:dense_coercivity**, [P$_0$ is a continuous linear projection onto the kernel (Proposition 4.4)](../../vault/Papers/AshrafyanGomes2026/AG-Kernel-Projection-Properties.md) (generalized): P_0 is linear, maps into K_0 and fixes K_0 a.e.; continuity is stated as a bound of the W^{1,1} norm of P_0 u by the L^1 norm of u, which implies continuity on W^{1,1}.
- **eq:dense_normalization_invariance**, [Invariance under the normalization on any domain (equation 4.16)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance-Domains.md) (generalized): For the projection of any set, with no boundedness, connectedness or Lipschitz boundary assumed; off disks the normalization is the identity.
- **eq:relaxed_class_B**, [The admissible class lies in the relaxed class (Section 5.1)](../../vault/Papers/AshrafyanGomes2026/AG-Class-Inclusion.md) (generalized): On every open set and for every lifting; the paper states it under A2-A3.

### Examples and witnesses

- [Failure of coercivity on a disk (Example 4.3)](../../vault/Papers/AshrafyanGomes2026/AG-Disk-Coercivity-Failure.md) (proved): On a disk, adding multiples of $q_0$ keeps the trace and the energy but sends the $L^1$ norm to infinity. It concerns [Invariance under the disk normalization (equation 4.16)](../../vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance.md), [Geometry of the zero-trace kernel (Proposition 4.2)](../../vault/Papers/AshrafyanGomes2026/AG-Kernel-Geometry.md).

### Findings about the source

`paper_registry/AshrafyanGomes2026.toml` records 2 findings about the paper, 1 of them open. Misprints are in `paper_registry/misprints/AshrafyanGomes2026.md`.

- `AG-EXTERIOR-CONDITION` (deviation): prop:dense_kernel_geometry and cor:zero_collision_minimizers

### Check it yourself

From the top of the repository, once the pinned dependencies are in place (`docs/SETUP.md`):

```bash
python3 tools/mfg.py verify-paper AshrafyanGomes2026
```

It builds this package against the library, compares each proved theorem with its challenge, and lists the axioms the proofs use. It changes no record.
<!-- paper-status:end -->

`CONVENTIONS.md` lists every reading of the paper the statements make, and `FINDINGS.md` every departure from the paper's proofs. Both were written while the package was formalized privately, from the authors' file of 29 November 2026.
