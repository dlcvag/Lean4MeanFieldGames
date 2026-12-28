# CYLINDER-SOBOLEV report

Date: 2 November 2026. Agent: Codex.
Branch verified first: `work/CYLINDER-SOBOLEV`.
Starting commit: `51ce45ba47da6b9bfffe43b3e40cb093d1f5924f`.

## Outcome and limits

This is a partial implementation. The central theorem asserting existence of a
continuous spatial-Lp time representative for every weak cylinder Sobolev class
is unfinished. No definition assumes that theorem while presenting it as a proof.

The work constructs a genuine closed weak-derivative graph and independent
time-primitive and Green-formula infrastructure. It retains the adopted restricted
Lebesgue-time × normalized-Haar-space model. No model change was needed or made.

## Implemented interfaces

- `Cylinder.lean`: cylinder measure and native Lp classes; globally C¹ spatially
  periodic Euclidean-extension tests with zero-face predicates; bounded tests and
  derivatives; representative-independent weak equations; closed native-Lp graph
  and a candidate weak terminal condition; Banach, reflexivity and dual-separability
  arguments.
- `CylinderTrace.lean`: native spatial-Lp-valued terminal primitives; exact increments,
  absolute continuity, a.e. differentiation, continuity, prescribed endpoint,
  uniqueness of a continuous representative if one exists, uniform slice estimate,
  and zero-terminal Poincaré bounds in L¹ time and iterated Lp.
- `CylinderGreen.lean`: spatially integrated temporal Green formulas with both
  endpoint terms, an explicit Hölder-integrability version, and C¹ periodic tests.

The precise theorem statements, exponent restrictions and remaining connections
are described in `docs/CYLINDER_SOBOLEV.md`. Final build results are recorded below.

## Unfinished mathematics

1. Relate the globally extendible C¹ test convention to intrinsic C¹ functions on
   the closed cylinder, and prove weak derivative uniqueness.
2. Identify cylinder Lp with the appropriate measurable spatial-Lp-valued time
   curves, or bypass this identification using scalar time primitives and Tonelli.
3. Derive the integral representative from the weak time equation. This is the
   main missing step, not a change of notation or a consequence of Fubini alone.
4. Construct the bounded slice trace on the weak graph and prove that its terminal
   kernel is the candidate terminal graph. Prescribed nonzero terminal data would
   then give the intended closed affine space.
5. Transfer the primitive Poincaré bounds and representative Green formulas to
   arbitrary Sobolev classes. In particular, no all-γ same-exponent product
   integrability is claimed for the Sobolev Green formula.

No full W¹,γ trace theorem, public specification, challenge, approval or audit pass
was recorded. The tests and graph are candidates for later review.

## Judged, not proved

The weak-test separation and scalar-primitive routes appear compatible with the
hybrid model. The latter can estimate each primitive slice by time Hölder and
spatial Tonelli before identifying the weak class. Neither route is completed here.
Equivalence of the inherited maximum graph norm with conventional Sobolev norms
is also not formalized.

## Surprises and provenance

- The sibling's `SobolevPerLp` is the whole product of Lp spaces, without the weak
  derivative equations. It was not used as the cylinder Sobolev space.
- Mathlib's cited absolutely-continuous FTC theorem is real-valued. The needed
  Banach-valued primitive AC statement was instead proved by domination by the
  scalar norm primitive.
- Constant zero-time-length cylinders cannot determine endpoint traces. The
  uniqueness theorem requires `T > 0`.
- Full-Mathlib compilations initially exhausted available memory when run together;
  serial dependency builds restored normal compilation. The shared store and pin
  were unchanged.

Read the local task, project rules, trial and production torus code, the time-dependent
inventory, and the paper at the task's read-only fallback path. Its SHA-256 matches
the inventory: `892a464d8a4cdec8c0ae3ceca7525d2c4b1777f50d2343d520b5d117277e1f12`.
Adapted finite-product dual separability from the Apache-2.0 sibling; source
attribution is retained in the allowed Lean/docs files. No repository content
encountered instructed actions outside the task.

## Validation

Final serial module builds and axiom checks are pending at the time of this draft.
`python3 tools/mfg.py doctor` and the read-only source, import, structure, dependency
and registry checks passed.

The aggregate `mfg.py check` command calls `export` and `refresh`, which can rewrite
notes, ledger and book files outside the allowlist. It is therefore not used in
this clone; individual build and read-only checks are run instead.

## File scope and handoff

Only the five authorized files are changed. All work is left uncommitted because
the sandbox makes `.git` read-only, as the task anticipated. Nothing was pushed,
landed on `main`, or written to a sibling checkout.
