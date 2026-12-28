# Dependency probe: Mathlib, TauCeti and EllipticPDE at one commit

**Note, 17 November 2026.** As far as it concerns EllipticPDE, this probe is withdrawn by the owner's decision: EllipticPDE is no longer a dependency or a source. See `NOTICE.md` and section 14 of `plan.md`.

Run on 7 November 2026, in scratch projects under `~/WorkLocal/lean4mfg/probe/`, with one Lean process and `LEAN_NUM_THREADS=4`. Neither the repository nor the shared Mathlib store was changed.

## Question

Can Lean4MFG depend on TauCeti and EllipticPDE directly, instead of porting from them? Lake needs every dependency to build against the same Mathlib commit.

## Pins tested

| Package | Version | Commit |
|---|---|---|
| Lean | v4.35.0 | |
| Mathlib | the commit TauCeti's `v4.35.0` tag uses | `074063781836` |
| TauCeti | tag `v4.35.0` | `1f9b4414105d` |
| EllipticPDE | tag `v0.2.0`, subdirectory `lean` | `db4e711b95f0` |

Our current pin is Mathlib `56a005855ea1`, Mathlib's own `v4.35.0` tag. TauCeti's commit is 36 commits after it, with none of ours missing. EllipticPDE v0.2.0 is pinned to `56a005855ea1`.

## Results

| Build | Result | Time |
|---|---|---|
| Resolve dependencies and download Mathlib's compiled files | Succeeded | about 1 minute |
| TauCeti's 96 `TauCeti.Analysis.Sobolev.*` modules and their closure | Succeeded with no change | about 2 minutes |
| EllipticPDE v0.2.0, all 214 modules | One error, fixed by one line | about 2 minutes |
| Both together, 3,756 jobs | Succeeded | |
| Lean4MFG at `main` `59b948a`, 9,161 jobs | Two errors, each fixed by one line | |
| `Challenges`, 9,125 jobs | Succeeded with no change | |

The probe project's `.lake` is 8.4 GB, and our library's build at the new commit is 1.2 GB.

### The three fixes

All three come from the 36 Mathlib commits between the two pins.

1. **EllipticPDE, `EllipticPdes/Embedding/Morrey.lean:546`.** A lambda with a type ascription is no longer read as a set inclusion. Fix: `(show W ⊆ Gᶜ ∩ B from fun z hz => ⟨hcon z hz, hWB hz⟩)`. This belongs upstream, in EllipticPDE's next release.
2. **Ours, `lean/AnalysisBase/Lp/Vitali.lean:44`.** Mathlib's Egorov theorem `tendstoUniformlyOn_of_ae_tendsto'` now takes `AEStronglyMeasurable` functions and no measurability of the limit. Fix: pass `fun n => (hf n).aestronglyMeasurable` and drop `hg`. Our theorem's hypothesis `hg` then becomes unused, so under the most-general rule its statement can later drop it.
3. **Ours, `lean/AnalysisBase/Convex/CouplingPrimitive.lean:45`.** A projection on a binder whose type is no longer inferred. Fix: annotate the binder `(hx : _ ∈ Ioo 0 m)`.

## Not yet checked

- **Axioms and `sorry` in the imported closures.** TauCeti has 8 files containing `sorry`, all in algebraic geometry, group theory and ring theory, none in its analysis. The gate's kernel replay and axiom check must be extended to the imported dependency modules before anything imports them.
- **Lint.** TauCeti builds with warnings as errors in its own CI. It built here without error, but our gates don't yet run its linters.
- **Vendoring Scott Armstrong's repositories.** They're on older Lean versions, for example DeGiorgi on v4.29.0-rc6, and weren't part of this probe. Each needs its own build fixes.

## Proposal

1. **Move the pin** to Mathlib `074063781836` with TauCeti `v4.35.0`, and upgrade them together at each stable release from now on. This is a Mathlib-upgrade task under section 12 of `plan.md`, so it creates a new store rather than altering the old one.
2. **Depend on TauCeti and EllipticPDE, and port from neither.** Carry the Morrey fix as a recorded patch until EllipticPDE releases it.
3. **Vendor Scott Armstrong's repositories** unchanged in a `vendor/` folder, each at a pinned commit with its headers and NOTICE, and with only recorded build fixes.
4. **Keep the interface layer.** Statements, challenges and notes refer only to `Spec/` and `Interface/`, whose definitions the owner approves. Bridges connect each source's definitions to the canonical one.
5. **Extend the gates** to replay and axiom-check every imported dependency module, and to allow imports of `TauCeti`, `EllipticPdes` and `vendor/` only from the interface layer.
