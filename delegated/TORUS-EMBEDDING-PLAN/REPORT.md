# Report: `TORUS-EMBEDDING-PLAN`

## What Was Done

1. **Verified isolated branch and scope:** Confirmed `git branch --show-current` is
   `work/TORUS-EMBEDDING-PLAN` in `~/WorkLocal/lean4mfg/delegated/TORUS-EMBEDDING-PLAN`.
   Only the two allowed files (`docs/TORUS_EMBEDDING_PLAN.md` and
   `delegated/TORUS-EMBEDDING-PLAN/REPORT.md`) were created/modified.
2. **Audited paper requirements and textbook sources:**
   - Traced exact `.tex` line citations across `GomesPimentelSanchezMorgado2016` (`super-April2015.tex`),
     `GomesPimentelSanchezMorgado2015` (`cpde_final.tex`), `FerreiraGomesTada2021` (`FGT_Jan2020.tex`),
     `GomesUcer2026` (`main.tex`), `FerreiraGomesUcer2025` (`FGU-monotone_revised.tex`), and
     `WeakStrongUniqueness` (`paper/main.tex`).
   - Read the page images of L. C. Evans, *Partial Differential Equations*, 2nd ed. (`Evans2010.pdf`,
     Sections 5.6–5.8 and Section 5.10 Problems, printed pp. 275–309) directly to avoid OCR-layer
     formula corruption.
3. **Inventoried existing declarations and evaluated port vs. reproof:**
   - Verified exact declaration names in pinned Mathlib (`v4.35.0`,
     `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`), in this clone's `lean/AnalysisBase/Sobolev/`,
     on `main` (`Spec/Sobolev/Torus.lean`, `SobolevInequalitiesC1.lean`, `MorreyC1.lean`,
     `TorusLipschitz.lean`, `TorusFourier.lean`, `TorusRellich`), and in the read-only sibling
     `WeakStrongUniqueness/WeakStrongMFG/Quadratic/SobolevEmbedding.lean` (1,059 lines).
   - Recommended adapting the sibling's smooth cutoff-and-cell-folding proof architecture directly
     onto `Torus.W1p` rather than verbatim porting: combining `SobolevInequalitiesC1` with
     `TorusDensity.denseRange_ofSmooth` and `TorusPoincare.poincare` shrinks ~1,059 lines (which only
     treated smooth functions and $p = 2$ at the top level) to ~300 lines covering all $1 \le p \le \infty$
     on `Torus.W1p d p`.
4. **Compiled all six Group E1 Lean 4 target statements with `sorry`:**
   - Wrote `~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/TorusEmbeddingScratch.lean`
     outside the repository and compiled all six statements (`torus_sobolev_embedding_lt`,
     `torus_sobolev_poincare_lt`, `torus_sobolev_embedding_eq_dim`, `torus_sobolev_poincare_eq_dim`,
     `torus_h1_embedding_two_star`, and `torus_sobolev_embedding_clm`) via `lake env lean` against
     the pinned Mathlib and `AnalysisBase.Sobolev.Torus` with **0 errors** (only the 6 expected
     `sorry` warnings).
   - Verified that Group E1 requires **zero** new `Spec/` definitions and complies with the
     `Challenges/` import rule on `main` (`import Mathlib` + `import AnalysisBase.Spec.Sobolev.Torus`).
5. **Structured four deliverable groups (Groups E1–E4, 4–6 results each)** mapped to
   `book/structure.toml` (`AnalysisBase/Sobolev`, and `AnalysisBase/Holder` for higher-order Banach
   Hölder spaces in Group E4) and recorded five source imprecisions neutrally in Section 5.

## What Remains Open / Owner Choices

- **Higher-order Sobolev representation in Group E4 (`FerreiraGomesTada2021` vs. general Evans §5.6.3):**
  Groups E1–E3 need **no** new `Spec/` definitions. When Group E4 is scheduled, the owner should
  decide whether `Spec/Sobolev/TorusHigher.lean` defines general $W^{k,p}(\mathbb{T}^d)$ via an
  inductive/multi-index weak-derivative graph (`Wkp d k p`) from the start, or also exposes a
  Fourier-weighted Hilbertian space `Hm d m` (`p = 2`), since `FerreiraGomesTada2021` uses only
  $p = 2$ ($H^{2k}(\Omega_T)$) where Morrey (`s > d/2 + m`, Evans §5.10 Problem 20) and higher-order
  Gagliardo–Nirenberg (`eqvp-4`) have short Fourier proofs.
- **Torus distance vs. Euclidean-lift `HolderWith` in Group E2:** Following `TorusLipschitz.lean` on
  `main`, Group E2 states Hölder regularity on `fun x => U (torusQuotient d x)` via Mathlib's
  `HolderWith`, avoiding any new `Spec/` definition; if an intrinsic quotient-metric `HolderWith` on
  `UnitAddTorus (Fin d)` is also desired, it follows as a short corollary once the quotient metric
  on `AddCircle` is linked to `torusSection`.

## Surprises

1. **How much foundation is already proved on `main`:** `TorusPoincare.poincare` ($1 \le p < \infty$),
   `TorusLipschitz` ($p = \infty$ Morrey/Lipschitz endpoint and $L^\infty$ compactness),
   `SobolevInequalitiesC1` (Euclidean $C^1_c$ GNS), `MorreyC1` (Euclidean $C^1$ Morrey), and
   `TorusFourier` are all already proved on `main`. Consequently, Group E1 and Group E2 reduce to
   thin periodic cutoff + density bridges rather than multi-thousand-line developments.
2. **Elementary nature of `GPS2015`'s Gagliardo–Nirenberg lemma (`c91`):** Although `GPS2015` as a
   whole uses maximal regularity elsewhere, its torus Gagliardo–Nirenberg step (`cpde_final.tex`
   lines 1580–1596, $\|Du\|_{L^{2p}(\mathbb{T}^d)} \le C \|D^2 u\|_{L^p(\mathbb{T}^d)}^{1/2} \|u\|_{L^\infty(\mathbb{T}^d)}^{1/2}$)
   is an exact periodic match for Evans §5.10 Problem 10(b) and follows in ~50 lines from periodic
   integration by parts with no Calderón–Zygmund or Besov machinery, and without needing zero mean
   on $u$.
