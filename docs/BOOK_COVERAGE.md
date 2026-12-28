# Book coverage scout

**Date:** 3 November 2026. **Scope:** all 250 supplied Brezis rows and all 150
non-definition Evans-Gariepy 2015 rows. The 73 Evans-Gariepy definition headings in
[EvansGariepy2015.csv](../paper_registry/inventory/EvansGariepy2015.csv) are
excluded. These are source-search classifications, not a certified count of
formalized book theorems.

The row-level evidence is in
[Brezis2011-classified.csv](../paper_registry/inventory/Brezis2011-classified.csv)
and
[EvansGariepy2015-classified.csv](../paper_registry/inventory/EvansGariepy2015-classified.csv)
(with the full 223-row 2015 inventory, including definitions, in
[EvansGariepy2015.csv](../paper_registry/inventory/EvansGariepy2015.csv)).
Counts below are computed from the two classified files. Overlapping results between
books are counted in each inventory, so the combined total is not a count of distinct
facts.

## Reading the classifications

| Field / value | Meaning |
|---|---|
| `mathlib` | A candidate covering the result was found upstream; exact declaration names were searched at the pin. `name-only` entries still need statement comparison. |
| `partly-mathlib` | Substantial upstream components exist, but clauses, hypotheses, encodings, or assembly remain. The `where` field records the gap. |
| `project` | A local declaration supplies the result or a substantial part. Explicitly restricted or unassembled entries are not full coverage. |
| `sibling` | A located source worth considering for a port. Its restrictions are recorded; it has not been replayed here. |
| `missing` | No suitable full result or substantial direct source was located after searches using multiple names/content terms. This is a search outcome, not proof of absence. Related but inadequate leads can appear in `where`. |
| `checked` | The source statement and a located Lean statement/component were compared by reading. This is neither compilation nor a passing fidelity audit. |
| `name-only` | The correspondence remains provisional, including negative searches where no Lean statement exists to compare. |
| `used_by` | Semicolon-separated registry slugs inferred from `paper_registry/ROADMAP.md`; these are planning links, not extracted proof dependencies. Blank means no specific paper use was established. |

Brezis already has a numeric `chapter` column. It is preserved as `book_chapter`
to avoid duplicate CSV headers; the new `chapter` column is the project folder.
All other source values are preserved, including blank names and extraction errors.
Evans-Gariepy keeps all five source columns (`section,kind,number,book_page,title`)
from the 2015 revised edition (`literature/books/foundations/EvansGariepy2015.pdf`,
printed page = PDF page minus 16), where `section` records the Table of Contents
section or subsection (`1.1.1` through `6.6.3`) and `number` is numbered
consecutively within each chapter (`1.1`–`1.46` for theorems, `1.1`–`1.2` for
lemmas, and `1.1`–`1.34` for definitions in Chapter 1, and similarly in Chapters
2–6; all 14 corollaries and 3 propositions from the 1992 first edition are promoted
to `theorem`s in the 2015 revision). Project folders come from `book/structure.toml`;
`Elliptic` and `Parabolic` belong to `PDEBase`, and the other folders used here
belong to `AnalysisBase`. Abstract evolution results go in `TimeSpaces`.
Wave-equation results use the existing `Parabolic` evolution chapter; there is no
separate hyperbolic chapter in the current map.

Names beginning `Mathlib/` are relative to `.lake/packages/mathlib/`.
Sibling paths begin `LpSpaces/`, `stationary MFG/`, or `DeGiorgi/`, relative to
`<sibling folders>/`. A declaration accompanied by a file
may be given by its local name. These are read-only provenance references. Future
ports should use native `Lp` and `MemLp`, without carrying over predicate wrappers.

The search pin is Mathlib **v4.35.0**, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, confirmed against both the manifest and
Mathlib checkout. Search order was Mathlib, project `lean/`, then the three named
sibling source trees. Both Brezis and the 2015 revised edition of Evans-Gariepy were
read through their PDF text layers and spot-checked against rendered pages. Searches
included names and structural alternatives, for example Rellich/Kondrachov/compact
Sobolev, coarea/fiber/Hausdorff preimage, capacity/capacitary, BV/distributional
gradient/variation measure, $\pi$-$\lambda$/Dynkin systems, uniform integrability/biting,
and disintegration/conditional kernels/Young measures.

## Counts

| Chapter / inventory | on-main / project | unlanded | mathlib | mathlib-partial / partly-mathlib | sibling | missing | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Brezis 2011 | 124 | 0 | 50 | 8 | 0 | 68 | 250 |
| Evans-Gariepy 2015 | 39 | 3 | 35 | 14 | 0 | 59 | 150 |
| Ekeland-Temam 1999 | 51 | 0 | 4 | 6 | 2 | 98 | 161 |
| Combined rows | 214 | 3 | 89 | 28 | 2 | 225 | 561 |

There are **154 `checked` comparisons and 246 `name-only` classifications**:
Brezis 78/172 and Evans-Gariepy 76/74 (plus 161 `checked` in Ekeland-Temam). This task adds no Lean proofs or review
records. In particular, neither the 89 `mathlib` rows nor the 214 `on-main / project` rows
should be advertised as newly certified book coverage. Under section 10 of
`plan.md`, restricted cases do not count, and a different formulation needs a
checked Lean corollary/equivalence plus fidelity review. No whole-book proved
percentage can be certified from this scout alone.

### By source chapter

| Chapter / inventory | on-main / project | unlanded | mathlib | mathlib-partial / partly-mathlib | sibling | missing | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Brezis 1 | 8 | 0 | 5 | 0 | 0 | 0 | 13 |
| Brezis 2 | 14 | 0 | 6 | 0 | 0 | 1 | 21 |
| Brezis 3 | 23 | 0 | 8 | 0 | 0 | 2 | 33 |
| Brezis 4 | 24 | 0 | 9 | 0 | 0 | 0 | 33 |
| Brezis 5 | 6 | 0 | 7 | 0 | 0 | 4 | 17 |
| Brezis 6 | 8 | 0 | 4 | 0 | 0 | 1 | 13 |
| Brezis 7 | 1 | 0 | 0 | 0 | 0 | 9 | 10 |
| Brezis 8 | 16 | 0 | 0 | 1 | 0 | 5 | 22 |
| Brezis 9 | 0 | 0 | 0 | 7 | 0 | 30 | 37 |
| Brezis 10 | 0 | 0 | 0 | 0 | 0 | 14 | 14 |
| Brezis 11 | 24 | 0 | 11 | 0 | 0 | 2 | 37 |
| Evans-Gariepy 1 | 15 | 3 | 25 | 4 | 0 | 1 | 48 |
| Evans-Gariepy 2 | 4 | 0 | 3 | 1 | 0 | 5 | 13 |
| Evans-Gariepy 3 | 4 | 0 | 3 | 4 | 0 | 9 | 20 |
| Evans-Gariepy 4 | 7 | 0 | 2 | 4 | 0 | 9 | 22 |
| Evans-Gariepy 5 | 9 | 0 | 0 | 0 | 0 | 23 | 32 |
| Evans-Gariepy 6 | 0 | 0 | 2 | 1 | 0 | 12 | 15 |
| Ekeland-Temam I | 24 | 0 | 4 | 3 | 2 | 3 | 36 |
| Ekeland-Temam II | 11 | 0 | 0 | 0 | 0 | 0 | 11 |
| Ekeland-Temam III | 14 | 0 | 0 | 0 | 0 | 11 | 25 |
| Ekeland-Temam IV | 1 | 0 | 0 | 0 | 0 | 17 | 18 |
| Ekeland-Temam V | 0 | 0 | 0 | 0 | 0 | 32 | 32 |
| Ekeland-Temam VI | 1 | 0 | 0 | 3 | 0 | 13 | 17 |
| Ekeland-Temam VII | 0 | 0 | 0 | 0 | 0 | 22 | 22 |

### By project chapter

| Chapter / inventory | on-main / project | unlanded | mathlib | mathlib-partial / partly-mathlib | sibling | missing | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Lp | 40 | 3 | 25 | 1 | 0 | 0 | 69 |
| FunctionalAnalysis | 73 | 0 | 42 | 0 | 0 | 8 | 123 |
| GeometricMeasure | 11 | 0 | 15 | 8 | 0 | 30 | 64 |
| Sobolev | 19 | 0 | 2 | 7 | 0 | 30 | 58 |
| BoundedVariation | 9 | 0 | 0 | 0 | 0 | 28 | 37 |
| Convex | 46 | 0 | 4 | 7 | 2 | 37 | 96 |
| FixedPoints | 0 | 0 | 1 | 0 | 0 | 0 | 1 |
| Monotone | 11 | 0 | 0 | 0 | 0 | 13 | 24 |
| TimeSpaces | 1 | 0 | 0 | 0 | 0 | 2 | 3 |
| Elliptic | 4 | 0 | 0 | 5 | 0 | 55 | 64 |
| Parabolic | 0 | 0 | 0 | 0 | 0 | 12 | 12 |
| Control | 0 | 0 | 0 | 0 | 0 | 10 | 10 |

## What the 2015 revised edition adds and changes

Compared with the 1992 first edition (216 total headings: 142 non-definition rows and
74 unnumbered definition headings), the 2015 revised edition has **223 headings**
(**150 non-definition rows**—129 `theorem`s and 21 `lemma`s—and **73 numbered
`definition`s**). Beyond renumbering every kind consecutively per chapter, promoting
all corollaries and propositions to titled theorems, and numbering subsections in the
Table of Contents, the revision makes the following mathematical additions and edits:

1. **Section `1.1.2` (*Systems of sets*, pp. 5–9) and Section `1.4` (`Theorem 1.23`, p. 34): $\pi$-$\lambda$ theorem and product Lebesgue measure.**
   - Splits the 1992 basic measure theorem (`1.1 Theorem 1`) into `Theorem 1.1`
     (*Elementary properties of measures*, p. 2), `Theorem 1.2` (*Sequences of
     measurable sets*, p. 3), and `Theorem 1.3` (*Measurable sets as a $\sigma$-algebra*,
     p. 6), all covered in Mathlib.
   - Adds $\pi$-systems (`Definition 1.7`), $\lambda$-systems (`Definition 1.8`), and
     Dynkin's **`Theorem 1.4` (*$\pi$-$\lambda$ Theorem*, p. 7)**, which is in Mathlib
     as `MeasurableSpace.DynkinSystem.generateFrom_eq` and
     `MeasurableSpace.induction_on_inter` (`status = mathlib`).
   - Adds **`Theorem 1.5` (*Borel measures and rectangles*, p. 8)**, showing that two
     finite Borel measures on $\mathbb{R}^n$ agreeing on closed rectangles agree on all
     Borel sets (`status = partly-mathlib` via
     `MeasureTheory.ext_of_generateFrom_of_iUnion` and `MeasureTheory.Measure.ext_of_Icc`,
     with the $n$-dimensional extended closed-rectangle specialization unassembled).
   - Uses `Theorem 1.5` in Section `1.4` to prove **`Theorem 1.23` (*Another
     characterization of Lebesgue measure*, p. 34)**, $\mathcal{L}^n =
     \mathcal{L}^{n-k} \times \mathcal{L}^k$, covered in Mathlib by
     `MeasureTheory.volume_preserving_piEquivPiSubtypeProd` and
     `MeasureTheory.volume_measurePreserving_sumPiEquivProdPi` (`status = mathlib`).
   - Splits 1992 `1.1 Theorem 6` into `Theorem 1.10` (*Inverse images*, p. 16) and
     `Theorem 1.11` (*Properties of measurable functions*, p. 17), both `mathlib` and
     now `checked`.

2. **Section `1.9.3` (*Weak convergence in $L^1$*, pp. 70–75): uniform integrability, de la Vallée-Poussin, and the Biting Lemma.**
   - **`Theorem 1.43` (*Uniform integrability and weak convergence*, p. 70):** On a
     bounded open set $U \subset \mathbb{R}^n$, any $L^1(U)$-bounded sequence $\{f_k\}$
     satisfying the uniform high-value truncation-tail condition
     $$\lim_{l \to \infty} \sup_k \int_{\{|f_k| \ge l\}} |f_k|\,dx = 0 \qquad (\star\star)$$
     has a subsequence converging weakly in $L^1(U)$ against $L^\infty(U)$ test
     functions (`status = partly-mathlib`).
     - **Relation to the project's `Dunford-Pettis` (`Challenges/AnalysisBase/Lp/DunfordPettis.lean`):**
       The project states `AnalysisBase.Lp.exists_subseq_weakL1_tendsto` (vault note
       `Dunford-Pettis`, task `DUNFORD-PETTIS`) on any $\sigma$-finite measure space
       under $L^1$ boundedness, Mathlib's `MeasureTheory.UnifIntegrable f 1 μ`, and
       tightness (`htight`). On a bounded domain $U \subset \mathbb{R}^n$, tightness is
       automatic because $\mathcal{L}^n(U) < \infty$, and Mathlib's
       `MeasureTheory.unifIntegrable_of` and `MeasureTheory.uniformIntegrable_iff`
       establish the equivalence between Evans-Gariepy's truncation-tail condition
       $(\star\star)$ and `UnifIntegrable` / `UniformIntegrable`. Crucially,
       Evans-Gariepy's proof of `Theorem 1.43` (pp. 70–71) truncates $f_k$ at levels
       $l \in \mathbb{N}$, applies weak compactness in $L^2(U)$ (`Theorem 1.42`,
       already proved in `lean/AnalysisBase/Lp/Reflexive.lean` as
       `AnalysisBase.Lp.exists_subseq_weakly_tendsto_lp`) to extract a diagonal
       subsequence, and uses $(\star\star)$ to pass from the $L^2$-weak limit of the
       truncations to the $L^1$-weak limit—giving a direct, elementary proof strategy
       for `Dunford-Pettis` using the project's existing $L^2$ reflexivity machinery.
     - **Contrast with `HasUniformLpTails` (`lean/AnalysisBase/Lp/Tails.lean`):** The
       project's `AnalysisBase.Lp.HasUniformLpTails` (vault note `Uniform-Lp-Tails`)
       controls *spatial* tails outside large balls ($\|f_i\|_{L^p(\{|x|>R\})} < \varepsilon$,
       which is the Euclidean tightness condition in Kolmogorov-Riesz and corresponds to
       `htight` in `Dunford-Pettis`), whereas Evans-Gariepy's $(\star\star)$ controls
       *value* (truncation) tails on $\{|f_k| \ge l\}$.
   - **Unnumbered *Application* (de la Vallée-Poussin criterion, pp. 71–72):**
     Immediately after the proof of `Theorem 1.43`, Evans-Gariepy proves that if
     $\psi : [0, \infty) \to [0, \infty)$ is continuous with
     $\lim_{s \to \infty} \psi(s)/s = \infty$ and $\sup_k \int_U \psi(|f_k|)\,dx < \infty$,
     then $\{f_k\}$ is bounded in $L^1(U)$ and satisfies $(\star\star)$, hence has a
     weakly convergent subsequence in $L^1(U)$. This is the forward direction of the
     project's **`Vallee-Poussin`** challenge
     (`AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le` in
     `Challenges/AnalysisBase/Lp/ValleePoussin.lean`), which is used in
     `FerreiraGomesUcer2025` and `GomesUcer2026` when $L^\beta$ or entropy bounds on
     MFG densities provide uniform integrability. (The project also states the converse,
     `Vallee-Poussin-Converse`, `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`,
     from Brezis Problem 23.) Because the criterion appears under an unnumbered
     `Application.` heading rather than a numbered theorem or lemma, it is not a
     separate CSV row.
   - **`Theorem 1.44` (*Biting Lemma*, p. 72):** The Brooks-Chacon biting lemma shows
     that any bounded sequence in $L^1(U)$ ($U$ bounded), even without uniform
     integrability, admits a subsequence converging weakly in $L^1(U \setminus E_r)$
     outside measurable sets $E_r$ of arbitrarily small measure. This is `missing` in
     both Mathlib and the project.

3. **Section `1.9.4` (*Measures of oscillation*, pp. 75–78): disintegration and Young measures.**
   - **`Theorem 1.45` (*Slicing measures*, p. 75):** Disintegrates a finite Radon
     measure $\mu$ on $\mathbb{R}^n \times \mathbb{R}^m$ with first-coordinate
     projection $\sigma = \pi_\#\mu$ (`Definition 1.33`, `MeasureTheory.Measure.fst`)
     into $\sigma$-a.e. probability Radon measures $\nu_x$ on $\mathbb{R}^m$ such that
     $\int_{\mathbb{R}^n \times \mathbb{R}^m} f\,d\mu = \int_{\mathbb{R}^n} (\int_{\mathbb{R}^m} f(x,y)\,d\nu_x(y))\,d\sigma(x)$.
     Mathlib covers this in full generality for finite measures on products with a
     standard Borel factor via `MeasureTheory.Measure.condKernel`,
     `MeasureTheory.Measure.compProd_fst_condKernel`,
     `MeasureTheory.AEStronglyMeasurable.integral_condKernel`, and
     `MeasureTheory.Measure.integral_condKernel` (`status = mathlib`).
   - **`Theorem 1.46` (*Weak limits and Young measures*, p. 77) and `Definition 1.34`:**
     Constructs the Young measure $\{\nu_x\}_{x \in U}$ representing weak-* limits in
     $L^\infty(U)$ of nonlinear compositions $g(f_{k_j})$ for an $L^\infty$-bounded
     sequence $\{f_k\}$. Currently `missing` (`status = missing`), though `Theorem 1.45`
     provides the main disintegration step in its proof.

4. **Resolved 1992 source defect, scoped $L^p$ weak compactness, and two merges.**
   - **`Theorem 1.20` (*Variant of Dominated Convergence Theorem*, p. 28; formerly 1992 `1.3 Theorem 4`, p. 21):**
     The 1992 printing omitted the hypothesis $g_k \to g$ $\mu$-a.e. on the dominating
     sequence; the 2015 revision explicitly restores *"If also $g_k \to g$ $\mu$-a.e.
     and $\lim_{k\to\infty} \int g_k\,d\mu = \int g\,d\mu$, then
     $\lim_{k\to\infty} \int |f_k - f|\,d\mu = 0$."* This resolves the 1992 source
     ambiguity and moves the entry from `missing` (`name-only`) to `partly-mathlib`
     (`checked`, via Fatou's lemma `MeasureTheory.lintegral_liminf_le`, standard DCT
     `MeasureTheory.tendsto_lintegral_norm_of_dominated_convergence`, and sibling
     `LpSpaces/LpSpaces/EgorovLusinScheffe.lean: scheffe_lemma`).
   - **`Theorem 1.42` (*Weak compactness in $L^p$*, p. 68; formerly 1992 `1.9 Theorem 3`, p. 57):**
     The 2015 revision restricts `Definition 1.32` to $1 \le p < \infty$ and
     `Theorem 1.42` to $1 < p < \infty$, removing the $p = \infty$ weak-* clause that
     was bundled into the 1992 statement (and treating $L^\infty$ weak-* limits
     instead in Section `1.9.4` via Young measures). Together with the project's
     $\sigma$-finite $L^p$ reflexivity (`AnalysisBase.Lp.reflexive_lp_of_sigmaFinite`
     in `lean/AnalysisBase/Lp/DualitySigmaFinite.lean`) and general sequential
     Eberlein-Šmulian (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`
     in `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`), the $1 < p < \infty$
     range matches the project's $L^p$ reflexivity layer.
   - **Merges in Chapters 2 and 6:** 1992 `2.4 Theorem 1` and `2.4 Corollary 1` merge
     into `Theorem 2.8` (*Hausdorff measure under Lipschitz maps*, p. 97, `mathlib`),
     and 1992 `6.3 Theorem 2` and `6.3 Theorem 3` merge into `Theorem 6.8` (*Second
     derivatives as measures*, p. 271, `missing`).

## What remains uncertain

- **Brezis inventory scope and an extraction error.** Brezis inventory “Theorem 1.2”,
  p2, comes from an external reference to Theorem 1.2.7. The actual numbered
  result is Corollary 1.2 on p3. The supplied row is retained and flagged.
  The book also contains auxiliary numbered lemmas absent from the inventory,
  including Lemmas 8.1-8.4 and 9.1-9.5. Thus all supplied rows are classified,
  but the supplied Brezis inventory is not an exhaustive list of every numbered result
  in the physical book. (By contrast, the 2015 Evans-Gariepy inventory has no gaps
  in any chapter's sequential theorem, lemma, or definition numbering.)
- **Measure conventions.** Evans-Gariepy starts with outer measures, completed
  measurability, and extended integrals. Ordinary Mathlib `Measure`, Bochner
  integral and almost-everywhere quotient formulations need the recorded
  convention bridges. Hausdorff normalization is another explicit gap:
  normalized Euclidean Hausdorff measure and linear area scaling exist upstream,
  but identification with the book's explicit normalization was not established.
- **Restricted project matches.** Brezis 5.6/5.16 point to an abstract monotone
  variational inequality; uniqueness, symmetric minimization or whole-space
  surjectivity still need assembly. Brezis 11.15/11.18 use counting-measure `Lp`
  components; native sequence-space transfer and, for 11.15, full uniform
  convexity remain. Current project sigma-finite duality/reflexivity
  (`AnalysisBase.Lp.reflexive_lp_of_sigmaFinite`) and general sequential
  Eberlein-Šmulian (`AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`)
  cover the $1 < p < \infty$ reflexivity and weak sequential compactness statements
  in Brezis Chapter 4 and Evans-Gariepy `Theorem 1.42`.
- **Sobolev scope.** DeGiorgi supplies valuable ball extension, approximation,
  chain-rule and elliptic regularity sources. Common restrictions are finite
  `p > 1`, compact support of the input, `p = 2`, smooth compositions, balls, or
  homogeneous interior equations. Periodic and cylinder Sobolev results in
  `lean/AnalysisBase/Sobolev/` do not by themselves establish the book's arbitrary
  open-domain or Lipschitz-boundary results. In particular, the sibling type
  `SobolevPerLp` is an ambient product with no constraint linking the function
  and derivative classes; its reflexivity/separability do not prove the Sobolev
  structure assertions in Brezis 8.1/9.1, which are marked missing. Mathlib's smooth GNS inequality and
  Fourier/Bessel-potential Sobolev theory do not by themselves supply the book's
  weak-derivative spaces, traces, endpoints, and extension theorems.
- **BV and higher geometry.** One-variable variation is not multidimensional
  distributional BV. The BV infrastructure, coarea, capacity, Whitney extension,
  and Aleksandrov results remain largely absent in the searched sources.
  The elementary density-set lemma in Evans-Gariepy `5.11 Lemma 5.9` (p. 250) is a
  partial exception.
- **Abstract analysis.** Compact spectral and Fredholm components exist in
  Mathlib, but several multi-clause statements need assembly. Normed quotient
  duality is not supplied merely by algebraic dual-annihilator equivalences.
  Complex spectral nonemptiness entries use the usual nonzero-space convention.
  Exact Lusin agreement, operator interpolation and Hille-Yosida were not located
  (note that general Milman-Pettis and sequential Eberlein-Šmulian have since been
  proved in `lean/AnalysisBase/FunctionalAnalysis/ReflexiveGeneral.lean`). Searches
  can miss alternative encodings; `name-only` candidates need another statement pass.

## Ten missing results with the clearest paper value

This is a proposed order from the roadmap, with Gomes-Ucer's cylinder/BV route
first and the GPS heat-equation route next. Each listed row is currently `missing`.
The book's domain theorem would still need the project's periodic/cylinder
specialization; these are not ready-made paper proofs.

| Rank | Inventory result | Short name | Why it helps |
|---:|---|---|---|
| 1 | Evans-Gariepy 4.3 Theorem 4.6, p156 | Sobolev trace and Green formula | Cylinder boundary data for GomesUcer2026; also FerreiraGomesTada2021 (Note: cylinder slice traces are now in `lean/AnalysisBase/Sobolev/CylinderTraceTheorem.lean`). |
| 2 | Evans-Gariepy 4.9.2 Theorem 4.21, p189 | Absolute continuity on lines / slicing | Time-slice representatives and the proposed slicing route for GomesUcer2026. |
| 3 | Evans-Gariepy 5.1 Theorem 5.1, p194 | BV structure | Establishes the distributional BV layer for GomesUcer2026. |
| 4 | Evans-Gariepy 5.2.1 Theorem 5.2, p199 | Lower semicontinuity of variation | Limit passage for the same BV route. |
| 5 | Evans-Gariepy 5.2.2 Theorem 5.3, p199 | Smooth BV approximation | Approximation needed before weak identities and chain-rule arguments. |
| 6 | Evans-Gariepy 5.3 Theorem 5.6, p204 | BV trace and Green formula | Boundary terms in GomesUcer2026 weak solutions. |
| 7 | Evans-Gariepy 5.10.2 Theorem 5.22, p248 | BV slicing | Relates multidimensional BV to one-dimensional sections. |
| 8 | Evans-Gariepy 5.2.3 Theorem 5.5, p203 | BV compactness | Compactness and lower-regularity limits for GomesUcer2026. |
| 9 | Brezis Theorem 10.6, p334 | Parabolic maximum principle | Comparison bounds for both registered GPS papers. |
| 10 | Brezis Theorem 10.1, p326 | Heat existence and energy identity | A starting model for the linear parabolic infrastructure used by GPS. |

Morrey and Rellich (Brezis 9.12/9.16, Evans-Gariepy 4.5.3 Theorem 4.10, p167 /
4.6 Theorem 4.11, p168) remain useful for FerreiraGomesTada2021, but the roadmap
puts that route later. The full heat theorem above is on a domain with boundary;
the roadmap's periodic heat-kernel construction may be a smaller first
implementation. The BV max-chain rule remains a paper-driven target beyond these
numbered inventory selections.

## Recomputing the tables

Use Python's standard-library `csv.DictReader` on each classified file and count
`status`, grouping by `book_chapter` for Brezis, the first component of `section`
for Evans-Gariepy, or `chapter` for the project view. Sum row counts, not line
counts: the preserved Brezis inventory contains a multiline name. Filter by
`confidence` separately; do not turn a location count into a proof count.

See [the initial scout report](../delegated/BOOK-SCOUT/REPORT.md) and
[the 2015 Evans-Gariepy reinventory report](../delegated/EG-REINVENTORY/REPORT.md)
for validation, 1992-to-2015 numbering mappings, and source fingerprints.
