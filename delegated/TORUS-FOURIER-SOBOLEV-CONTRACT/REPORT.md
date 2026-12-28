# TORUS-FOURIER-SOBOLEV-CONTRACT report

Date: 2026-11-10. Agent: codex.

## Completed

Verified before any other command that the branch was
`work/TORUS-FOURIER-SOBOLEV-CONTRACT`. Added the four requested notes, each with
JSON-valued front matter, the four required sections, and no generated section:

| Note in `vault/AnalysisBase/Sobolev/` | Proved declaration in `AnalysisBase.Sobolev` |
| --- | --- |
| `Torus-Fourier-Coefficient-Weak-Derivative.md` | `torus_mFourierCoeff_gradient` |
| `Torus-H1-Fourier-Characterization.md` | `torus_h1_fourier_characterization` |
| `Torus-Gradient-Parseval.md` | `torus_gradient_parseval` |
| `Torus-Poincare-Sharp-L2.md` | `torus_poincare_sharp_l2` |

Added `Challenges/AnalysisBase/Sobolev/TorusFourier.lean` and its `.json`
configuration. The challenge contains all four production signatures, copied
exactly in their original namespace, with `sorry` proofs. It imports only
`Mathlib` and `AnalysisBase.Spec.Sobolev.Torus`; the configuration names
`AnalysisBase.Sobolev.TorusFourier` as its solution module.

No results were omitted. All four requested results are proved, and every
project definition needed by their signatures is available through the allowed
Spec/Interface layer. No production proof, existing challenge, definition,
bibliography entry, review record, ledger, or generated book file was changed.

## Verification

- `lake build Challenges.AnalysisBase.Sobolev.TorusFourier` passed. This was the
  sole build command, run once, without concurrent Lean builds. Lake also built
  the required domain and Spec/Interface dependencies. It emitted the expected
  four target `sorry` warnings and Mathlib module-system import warnings.
- A read-only Python check confirmed byte-for-byte equality of the four
  theorem signatures, exact target/note coverage, the permitted imports,
  JSON-valued note metadata, required section order, existing bibliography keys,
  resolving wiki links, definition links within each Statement, and Lean lines
  of at most 100 columns.
- Internal read-only review checked the notes against the signatures and Spec
  definitions. This was not a recorded fidelity audit or approval.
- The source pages were visually checked in the owner's local
  `literature/books/foundations/Evans2010.pdf` and `Brezis2011.pdf`: Evans printed
  pp. 297–298 (PDF pages 312–313), printed p. 290 (PDF page 305), and Brezis
  printed pp. 312–313 (PDF pages 327–328), using one-based PDF page numbers.
- No full library build, `mfg.py check`, `mfg.py refresh`, audit, approval, or
  landing was run. Compiled challenge/solution comparison and the other landing
  gates remain for landing.

## Fidelity and limitations

Evans §5.8.5, Theorem 8 and formula (21) concern complex-valued Sobolev functions
and the Fourier transform on Euclidean space. The notes explicitly identify
the first-order, real-valued, periodic adaptations and the normalization
giving the factors $2\pi$ and $4\pi^2$. The coefficient identity includes
$p=\infty$. Gradient Parseval is an exact energy identity, whereas Evans's
Theorem 8(ii) states a norm equivalence. The coordinate square-sum is not the
project's maximum graph norm.

The important naming limitation is that `torus_poincare_sharp_l2` proves the
bound with constant $(2\pi)^{-1}$, without asserting optimality or equality
cases. All four declarations allow dimension zero; in that case the Poincaré
inequality is trivial and does not have this as its optimal constant. The note
states only the proved inequality. Its sources are explicitly contextual:
Evans §5.8.1, Theorem 1, and Brezis Chapter 9, Comment 3(A). No direct
bibliography source for this precise periodic constant was identified, so no
new key was invented.

The notes also record why Fourier and mean integrals are integrable and why
the Parseval series is summable; no junk-value problem was found. No unresolved
signature or definition-availability issue remains. No repository content was
used to authorize work outside this packet.

## Delivery

The seven allowed files are the entire change. Staging them with `git add`
failed because the sandbox could not create `.git/index.lock` (`Operation not
permitted`). The work is therefore left uncommitted on
`work/TORUS-FOURIER-SOBOLEV-CONTRACT`; no commit was created. Nothing was pushed
or landed.
