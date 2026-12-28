# EG-REINVENTORY: Evans–Gariepy 2015 Revised Edition Inventory and Classification Report

## 1. What was done

1. **Extracted `paper_registry/inventory/EvansGariepy2015.csv` (223 rows):**
   - Extracted every numbered theorem (`129`), lemma (`21`), and definition heading (`73`) across Chapters 1–6 of the 2015 revised edition (`literature/books/foundations/EvansGariepy2015.pdf`, printed page = PDF page minus 16; no new chapters were added in the revision, and all 14 corollaries and 3 propositions from 1992 were promoted to `theorem`s).
   - Verified sequential numbering within every chapter (`1.1`–`1.46`, `1.1`–`1.2`, `1.1`–`1.34` in Ch. 1; `2.1`–`2.10`, `2.1`–`2.3`, `2.1`–`2.5` in Ch. 2; `3.1`–`3.14`, `3.1`–`3.6`, `3.1`–`3.7` in Ch. 3; `4.1`–`4.21`, `4.1`, `4.1`–`4.11` in Ch. 4; `5.1`–`5.23`, `5.1`–`5.9`, `5.1`–`5.13` in Ch. 5; `6.1`–`6.15`, `6.1`–`6.3` in Ch. 6) with zero gaps, assigned exact 2015 Table of Contents section/subsection numbers (`1.1.1` through `6.6.3`), normalized PDF hyphenation/ligature artifacts to clean ASCII titles, and spot-checked rendered PDF page images across all six chapters.
2. **Constructed `paper_registry/inventory/EvansGariepy2015-classified.csv` (150 rows):**
   - Following the convention of `EvansGariepy1992-classified.csv` (which classified the 142 non-definition rows and excluded the 74 definition rows), classified all **150 non-definition (`theorem` and `lemma`) rows** from `EvansGariepy2015.csv`.
   - Checked all 150 theorem and lemma statements in the 2015 PDF against the 1992 edition; carried over classifications for unchanged statements and classified all split, merged, modified, and new results afresh against Mathlib (`v4.35.0`) and `lean/` with statement-level comparison (`confidence = checked`).
3. **Removed 1992 CSVs and updated `paper_registry/EvansGariepy2015.toml`:**
   - Removed `paper_registry/inventory/EvansGariepy1992.csv` and `paper_registry/inventory/EvansGariepy1992-classified.csv`.
   - Updated `inventory_file` in `paper_registry/EvansGariepy2015.toml` to `"paper_registry/inventory/EvansGariepy2015.csv"` and removed the sentence in `notes` stating that the inventory needed redoing.
4. **Updated `docs/BOOK_COVERAGE.md`:**
   - Recomputed all summary, source-chapter, project-chapter, and confidence counts (`150` Evans–Gariepy rows, `400` combined rows with Brezis; `76` `checked` and `74` `name-only` in Evans–Gariepy).
   - Updated links and theorem/page numbers in the "Ten missing results with the clearest paper value" table.
   - Added a dedicated section analyzing the new 2015 sections (`1.1.2`, `1.4` Theorem 1.23, `1.9.3`, `1.9.4`) and comparing `1.9.3` (*Weak convergence in $L^1$*) against the project's `Dunford-Pettis`, `Vallee-Poussin`, and `HasUniformLpTails` results.

---

## 2. Summary of structural changes and full 1992-to-2015 mapping

### 2.1 Arithmetic reconciliation (`216 -> 223` total rows; `142 -> 150` non-definition rows; `74 -> 73` definition rows)

- **Non-definition rows (`142 -> 150`, net `+8`):**
  - **Splits (`+3` rows):**
    - 1992 `1.1 theorem 1` (p. 2) splits into 3 theorems: `1.1.1 theorem 1.1` (p. 2), `1.1.1 theorem 1.2` (p. 3), and `1.1.2 theorem 1.3` (p. 6) (`+2`).
    - 1992 `1.1 theorem 6` (p. 11) splits into 2 theorems: `1.1.4 theorem 1.10` (p. 16) and `1.1.4 theorem 1.11` (p. 17) (`+1`).
  - **New theorems (`+7` rows):**
    - `1.1.2 theorem 1.4` (p. 7, *pi-lambda Theorem*) -> `mathlib` (`MeasurableSpace.DynkinSystem.generateFrom_eq; MeasurableSpace.induction_on_inter`)
    - `1.1.2 theorem 1.5` (p. 8, *Borel measures and rectangles*) -> `partly-mathlib` (`MeasureTheory.ext_of_generateFrom_of_iUnion; MeasureTheory.Measure.ext_of_Icc`)
    - `1.4 theorem 1.23` (p. 34, *Another characterization of Lebesgue measure*) -> `mathlib` (`MeasureTheory.volume_preserving_piEquivPiSubtypeProd; MeasureTheory.volume_measurePreserving_sumPiEquivProdPi`)
    - `1.9.3 theorem 1.43` (p. 70, *Uniform integrability and weak convergence*) -> `partly-mathlib` (`MeasureTheory.unifIntegrable_of; MeasureTheory.uniformIntegrable_iff; Challenges.AnalysisBase.Lp.DunfordPettis: AnalysisBase.Lp.exists_subseq_weakL1_tendsto`)
    - `1.9.3 theorem 1.44` (p. 72, *Biting Lemma*) -> `missing`
    - `1.9.4 theorem 1.45` (p. 75, *Slicing measures*) -> `mathlib` (`MeasureTheory.Measure.condKernel; MeasureTheory.Measure.compProd_fst_condKernel; MeasureTheory.AEStronglyMeasurable.integral_condKernel; MeasureTheory.Measure.integral_condKernel`)
    - `1.9.4 theorem 1.46` (p. 77, *Weak limits and Young measures*) -> `missing`
  - **Merges (`-2` rows):**
    - 1992 `2.4 theorem 1` (p. 75) + `2.4 corollary 1` (p. 76) merge into `2.4.1 theorem 2.8` (p. 97, *Hausdorff measure under Lipschitz maps*) (`-1`).
    - 1992 `6.3 theorem 2` (p. 239) + `6.3 theorem 3` (p. 240) merge into `6.3 theorem 6.8` (p. 271, *Second derivatives as measures*) (`-1`).
  - **Statement edits in carried-over rows:**
    - `1.3 theorem 1.20` (p. 28, *Variant of Dominated Convergence Theorem*, formerly 1992 `1.3 theorem 4`, p. 21): restores the omitted hypothesis $g_k \to g$ $\mu$-a.e.; reclassified from `missing` (`name-only`) to `partly-mathlib` (`checked`).
    - `1.9.2 theorem 1.42` (p. 68, *Weak compactness in $L^p$*, formerly 1992 `1.9 theorem 3`, p. 57): restricts the theorem to $1 < p < \infty$, dropping the $p = \infty$ weak-* clause.
- **Definition rows (`74 -> 73`, net `-1`):**
  - Section `1.1`: `8 -> 10` (`+2`: adds `Definition 1.4` $\sigma$-algebra, `Definition 1.6` Borel sets, `Definition 1.7` $\pi$-system, `Definition 1.8` $\lambda$-system; merges two 1992 definition headings on p. 4 into `Definition 1.9` on p. 9 and two on p. 10 into `Definition 1.10` on p. 16).
  - Section `1.3`: `7 -> 5` (`-2`: two 1992 definition headings on p. 17 moved under `NOTATION` on p. 24).
  - Section `1.6`: `6 -> 4` (`-2`: two pairs of 1992 definitions on pp. 36 and 40 merged into `Definition 1.20` on p. 47 and `Definition 1.23` on p. 51).
  - Section `1.7`: `4 -> 3` (`-1`: two 1992 definitions on p. 46 merged into `Definition 1.26` on p. 56).
  - Section `1.9`: `2 -> 4` (`+2`: adds `Definition 1.33` projection of a measure and `Definition 1.34` Young measures on pp. 75 and 77).
  - Section `3.1`: `1 -> 2` (`+1`: adds `Definition 3.2` differentiability on $\mathbb{R}^n$ on p. 103).
  - Section `3.3`: `0 -> 1` (`+1`: promotes the multiplicity function on p. 115 to `Definition 3.7`).
  - Section `5.1`: `4 -> 2` (`-2`: three 1992 definitions on pp. 166–167 merged into `Definition 5.1` and `Definition 5.2` on pp. 193–194).

### 2.2 Complete 1992-to-2015 mapping table (all 150 non-definition rows)

| 1992 (section, kind, number, page) | 2015 (section, kind, number, page) | 2015 title | Status |
|---|---|---|---|
| 1.1 theorem 1 (p.2) (split) | 1.1.1 theorem 1.1 (p.2) | Elementary properties of measures | `mathlib` |
| 1.1 theorem 1 (p.2) (split) | 1.1.1 theorem 1.2 (p.3) | Sequences of measurable sets | `mathlib` |
| 1.1 theorem 1 (p.2) (split) | 1.1.2 theorem 1.3 (p.6) | Measurable sets as a sigma-algebra | `mathlib` |
| — (new in 2015) | 1.1.2 theorem 1.4 (p.7) | pi-lambda Theorem | `mathlib` |
| — (new in 2015) | 1.1.2 theorem 1.5 (p.8) | Borel measures and rectangles | `partly-mathlib` |
| 1.1 theorem 2 (p.5) | 1.1.3 theorem 1.6 (p.9) | Increasing sets | `mathlib` |
| 1.1 theorem 3 (p.5) | 1.1.3 theorem 1.7 (p.10) | Restriction and Radon measures | `partly-mathlib` |
| 1.1 lemma 1 (p.6) | 1.1.3 lemma 1.1 (p.11) |  | `mathlib` |
| 1.1 theorem 4 (p.8) | 1.1.3 theorem 1.8 (p.13) | Approximation by open and by compact sets | `mathlib` |
| 1.1 theorem 5 (p.9) | 1.1.3 theorem 1.9 (p.14) | Caratheodory's criterion | `mathlib` |
| 1.1 theorem 6 (p.11) (split) | 1.1.4 theorem 1.10 (p.16) | Inverse images | `mathlib` |
| 1.1 theorem 6 (p.11) (split) | 1.1.4 theorem 1.11 (p.17) | Properties of measurable functions | `mathlib` |
| 1.1 theorem 7 (p.13) | 1.1.4 theorem 1.12 (p.19) | Decomposition of nonnegative measurable functions | `partly-mathlib` |
| 1.2 theorem 1 (p.13) | 1.2 theorem 1.13 (p.19) | Extending continuous functions | `mathlib` |
| 1.2 theorem 2 (p.15) | 1.2 theorem 1.14 (p.21) | Lusin's Theorem | `missing` |
| 1.2 corollary 1 (p.16) (corollary -> theorem) | 1.2 theorem 1.15 (p.22) | Approximation by continuous functions | `missing` |
| 1.2 theorem 3 (p.16) | 1.2 theorem 1.16 (p.23) | Egoroff's Theorem | `mathlib` |
| 1.3 theorem 1 (p.19) | 1.3 theorem 1.17 (p.26) | Fatou's Lemma | `mathlib` |
| 1.3 theorem 2 (p.20) | 1.3 theorem 1.18 (p.27) | Monotone Convergence Theorem | `mathlib` |
| 1.3 theorem 3 (p.20) | 1.3 theorem 1.19 (p.28) | Dominated Convergence Theorem | `mathlib` |
| 1.3 theorem 4 (p.21) (statement fixed) | 1.3 theorem 1.20 (p.28) | Variant of Dominated Convergence Theorem | `partly-mathlib` |
| 1.3 theorem 5 (p.21) | 1.3 theorem 1.21 (p.29) | Almost everywhere convergent subsequence | `mathlib` |
| 1.4 theorem 1 (p.22) | 1.4 theorem 1.22 (p.30) | Fubini's Theorem | `partly-mathlib` |
| — (new in 2015) | 1.4 theorem 1.23 (p.34) | Another characterization of Lebesgue measure | `mathlib` |
| 1.5.1 theorem 1 (p.27) | 1.5.1 theorem 1.24 (p.36) | Vitali's Covering Theorem | `mathlib` |
| 1.5.1 corollary 1 (p.28) (corollary -> theorem) | 1.5.1 theorem 1.25 (p.37) | Variant of Vitali Covering Theorem | `partly-mathlib` |
| 1.5.1 corollary 2 (p.28) (corollary -> theorem) | 1.5.1 theorem 1.26 (p.37) | Filling open sets with balls | `mathlib` |
| 1.5.2 theorem 2 (p.30) | 1.5.2 theorem 1.27 (p.39) | Besicovitch's Covering Theorem | `mathlib` |
| 1.5.2 corollary 1 (p.35) (corollary -> theorem) | 1.5.2 theorem 1.28 (p.45) | More on filling open sets with balls | `mathlib` |
| 1.6 lemma 1 (p.37) | 1.6.1 lemma 1.2 (p.47) |  | `partly-mathlib` |
| 1.6 theorem 1 (p.38) | 1.6.1 theorem 1.29 (p.48) | Differentiating measures | `mathlib` |
| 1.6 theorem 2 (p.40) | 1.6.2 theorem 1.30 (p.50) | Differentiation of Radon measures | `mathlib` |
| 1.6 theorem 3 (p.42) | 1.6.2 theorem 1.31 (p.52) | Lebesgue Decomposition Theorem | `mathlib` |
| 1.7 theorem 1 (p.43) | 1.7.1 theorem 1.32 (p.53) | Lebesgue-Besicovitch Differentiation Theorem | `mathlib` |
| 1.7 corollary 1 (p.44) (corollary -> theorem) | 1.7.1 theorem 1.33 (p.54) | Lebesgue points for Radon measures | `partly-mathlib` |
| 1.7 corollary 2 (p.44) (corollary -> theorem) | 1.7.1 theorem 1.34 (p.55) | Differentiation with noncentered balls | `partly-mathlib` |
| 1.7 corollary 3 (p.45) (corollary -> theorem) | 1.7.1 theorem 1.35 (p.55) | Points of density 1 and density 0 | `mathlib` |
| 1.7 theorem 2 (p.46) | 1.7.2 theorem 1.36 (p.57) | Uniqueness of approximate limits | `partly-mathlib` |
| 1.7 theorem 3 (p.47) | 1.7.2 theorem 1.37 (p.58) | Measurability and approximate continuity | `partly-mathlib` |
| 1.8 theorem 1 (p.49) | 1.8 theorem 1.38 (p.59) | Riesz Representation Theorem | `partly-mathlib` |
| 1.8 corollary 1 (p.53) (corollary -> theorem) | 1.8 theorem 1.39 (p.64) | Nonnegative linear functionals | `partly-mathlib` |
| 1.9 theorem 1 (p.54) | 1.9.1 theorem 1.40 (p.65) | Weak convergence of measures | `partly-mathlib` |
| 1.9 theorem 2 (p.55) | 1.9.1 theorem 1.41 (p.66) | Weak compactness for measures | `partly-mathlib` |
| 1.9 theorem 3 (p.57) (scoped to 1 < p < inf) | 1.9.2 theorem 1.42 (p.68) | Weak compactness in L^p | `project` |
| — (new in 2015) | 1.9.3 theorem 1.43 (p.70) | Uniform integrability and weak convergence | `partly-mathlib` |
| — (new in 2015) | 1.9.3 theorem 1.44 (p.72) | Biting Lemma | `missing` |
| — (new in 2015) | 1.9.4 theorem 1.45 (p.75) | Slicing measures | `mathlib` |
| — (new in 2015) | 1.9.4 theorem 1.46 (p.77) | Weak limits and Young measures | `missing` |
| 2.1 theorem 1 (p.61) | 2.1 theorem 2.1 (p.82) | Hausdorff measures are Borel | `partly-mathlib` |
| 2.1 theorem 2 (p.63) | 2.1 theorem 2.2 (p.84) | Properties of Hausdorff measure | `partly-mathlib` |
| 2.1 lemma 1 (p.64) | 2.1 lemma 2.1 (p.85) |  | `missing` |
| 2.1 lemma 2 (p.65) | 2.1 lemma 2.2 (p.86) |  | `mathlib` |
| 2.2 lemma 1 (p.66) | 2.2 lemma 2.3 (p.87) |  | `partly-mathlib` |
| 2.2 lemma 2 (p.67) (lemma -> theorem) | 2.2 theorem 2.3 (p.88) | Properties of Steiner symmetrization | `missing` |
| 2.2 theorem 1 (p.69) | 2.2 theorem 2.4 (p.89) | Isodiametric inequality | `missing` |
| 2.2 theorem 2 (p.70) | 2.2 theorem 2.5 (p.91) | n-dimensional Hausdorff and Lebesgue measures | `partly-mathlib` |
| 2.3 theorem 1 (p.72) | 2.3 theorem 2.6 (p.92) | Density at points not in E | `missing` |
| 2.3 theorem 2 (p.72) | 2.3 theorem 2.7 (p.93) | Density bounds for points in E | `missing` |
| 2.4 theorem 1 (p.75) + 2.4 corollary 1 (p.76) (merged) | 2.4.1 theorem 2.8 (p.97) | Hausdorff measure under Lipschitz maps | `mathlib` |
| 2.4 theorem 2 (p.76) | 2.4.2 theorem 2.9 (p.97) | Hausdorff dimension of graphs | `partly-mathlib` |
| 2.4 theorem 3 (p.77) | 2.4.3 theorem 2.10 (p.99) | Hausdorff measure and integrals over balls | `missing` |
| 3.1 theorem 1 (p.80) | 3.1.1 theorem 3.1 (p.102) | Extension of Lipschitz mappings | `partly-mathlib` |
| 3.1 theorem 2 (p.81) | 3.1.2 theorem 3.2 (p.103) | Rademacher's Theorem | `partly-mathlib` |
| 3.1 corollary 1 (p.84) (corollary -> theorem) | 3.1.2 theorem 3.3 (p.107) | Differentiability on level sets | `partly-mathlib` |
| 3.2 theorem 1 (p.86) | 3.2.1 theorem 3.4 (p.109) | Linear algebra | `mathlib` |
| 3.2 theorem 2 (p.87) | 3.2.1 theorem 3.5 (p.109) | Polar decomposition | `partly-mathlib` |
| 3.2 theorem 3 (p.88) | 3.2.1 theorem 3.6 (p.111) | Jacobians and adjoints | `partly-mathlib` |
| 3.2 theorem 4 (p.89) | 3.2.1 theorem 3.7 (p.112) | Binet-Cauchy formula | `partly-mathlib` |
| 3.3 lemma 1 (p.92) | 3.3.1 lemma 3.1 (p.114) |  | `partly-mathlib` |
| 3.3 lemma 2 (p.92) | 3.3.1 lemma 3.2 (p.115) |  | `missing` |
| 3.3 lemma 3 (p.94) | 3.3.1 lemma 3.3 (p.117) |  | `partly-mathlib` |
| 3.3 theorem 1 (p.96) | 3.3.2 theorem 3.8 (p.119) | Area formula | `partly-mathlib` |
| 3.3 theorem 2 (p.99) | 3.3.3 theorem 3.9 (p.122) | Changing variables | `partly-mathlib` |
| 3.4 lemma 1 (p.104) | 3.4.1 lemma 3.4 (p.126) |  | `partly-mathlib` |
| 3.4 lemma 2 (p.105) | 3.4.1 lemma 3.5 (p.128) |  | `missing` |
| 3.4 lemma 3 (p.109) | 3.4.1 lemma 3.6 (p.132) |  | `partly-mathlib` |
| 3.4 theorem 1 (p.112) | 3.4.2 theorem 3.10 (p.134) | Coarea formula | `missing` |
| 3.4 theorem 2 (p.117) | 3.4.3 theorem 3.11 (p.139) | Integration over level sets | `missing` |
| 3.4 proposition 1 (p.118) (proposition -> theorem) | 3.4.4 theorem 3.12 (p.140) | Polar coordinates | `partly-mathlib` |
| 3.4 proposition 2 (p.118) (proposition -> theorem) | 3.4.4 theorem 3.13 (p.140) | Integration over level sets | `missing` |
| 3.4 proposition 3 (p.118) (proposition -> theorem) | 3.4.4 theorem 3.14 (p.141) | Level sets of distance functions | `missing` |
| 4.2 theorem 1 (p.123) | 4.2.1 theorem 4.1 (p.146) | Properties of mollifiers | `partly-mathlib` |
| 4.2 theorem 2 (p.125) | 4.2.1 theorem 4.2 (p.149) | Local approximation by smooth functions | `sibling` |
| 4.2 theorem 3 (p.127) | 4.2.1 theorem 4.3 (p.151) | Global approximation by smooth functions | `sibling` |
| 4.2 theorem 4 (p.129) | 4.2.2 theorem 4.4 (p.153) | Calculus rules for Sobolev functions | `sibling` |
| 4.2 theorem 5 (p.131) | 4.2.3 theorem 4.5 (p.155) | Lipschitz continuity and W^{1,infinity} | `partly-mathlib` |
| 4.3 theorem 1 (p.133) | 4.3 theorem 4.6 (p.156) | Traces of Sobolev functions | `missing` |
| 4.4 theorem 1 (p.135) | 4.4 theorem 4.7 (p.158) | Extending Sobolev functions | `sibling` |
| 4.5 theorem 1 (p.138) | 4.5.1 theorem 4.8 (p.162) | Gagliardo-Nirenberg-Sobolev inequality | `partly-mathlib` |
| 4.5 lemma 1 (p.140) | 4.5.2 lemma 4.1 (p.164) |  | `missing` |
| 4.5 theorem 2 (p.141) | 4.5.2 theorem 4.9 (p.165) | Poincare's inequality on balls | `sibling` |
| 4.5 theorem 3 (p.143) | 4.5.3 theorem 4.10 (p.167) | Morrey's inequality | `missing` |
| 4.6 theorem 1 (p.144) | 4.6 theorem 4.11 (p.168) | Compactness and W^{1,p} | `missing` |
| 4.7 lemma 1 (p.147) (lemma -> theorem) | 4.7.1 theorem 4.12 (p.171) | Approximation in K^p | `missing` |
| 4.7 lemma 2 (p.148) (lemma -> theorem) | 4.7.1 theorem 4.13 (p.172) | Properties of K^p | `missing` |
| 4.7 theorem 1 (p.150) | 4.7.1 theorem 4.14 (p.174) | Capacity as measure | `missing` |
| 4.7 theorem 2 (p.151) | 4.7.1 theorem 4.15 (p.175) | Properties of capacity | `missing` |
| 4.7 theorem 3 (p.154) | 4.7.2 theorem 4.16 (p.179) | Capacity and Hausdorff measure | `missing` |
| 4.7 theorem 4 (p.156) | 4.7.2 theorem 4.17 (p.181) | More on capacity and Hausdorff measure | `missing` |
| 4.8 lemma 1 (p.158) (lemma -> theorem) | 4.8 theorem 4.18 (p.183) | Capacity estimate | `missing` |
| 4.8 theorem 1 (p.160) | 4.8 theorem 4.19 (p.185) | Fine properties of Sobolev functions | `missing` |
| 4.9 theorem 1 (p.163) | 4.9.1 theorem 4.20 (p.188) | Sobolev functions of one variable | `missing` |
| 4.9 theorem 2 (p.164) | 4.9.2 theorem 4.21 (p.189) | Sobolev functions restricted to lines | `missing` |
| 5.1 theorem 1 (p.167) | 5.1 theorem 5.1 (p.194) | Structure Theorem for BV_loc functions | `missing` |
| 5.2 theorem 1 (p.172) | 5.2.1 theorem 5.2 (p.199) | Lower semicontinuity of variation measure | `missing` |
| 5.2 theorem 2 (p.172) | 5.2.2 theorem 5.3 (p.199) | Local approximation by smooth functions | `missing` |
| 5.2 theorem 3 (p.175) | 5.2.2 theorem 5.4 (p.202) | Weak approximation of derivatives | `missing` |
| 5.2 theorem 4 (p.176) | 5.2.3 theorem 5.5 (p.203) | Compactness for BV functions | `missing` |
| 5.3 theorem 1 (p.177) | 5.3 theorem 5.6 (p.204) | Traces of BV functions | `missing` |
| 5.3 theorem 2 (p.181) | 5.3 theorem 5.7 (p.208) | Local properties of traces | `missing` |
| 5.4 theorem 1 (p.183) | 5.4 theorem 5.8 (p.210) | Extensions of BV functions | `missing` |
| 5.5 lemma 1 (p.185) | 5.5 lemma 5.1 (p.212) |  | `missing` |
| 5.5 theorem 1 (p.185) | 5.5 theorem 5.9 (p.212) | Coarea formula for BV functions | `missing` |
| 5.6 theorem 1 (p.189) | 5.6.1 theorem 5.10 (p.216) | Inequalities for BV functions | `missing` |
| 5.6 theorem 2 (p.190) | 5.6.2 theorem 5.11 (p.217) | Isoperimetric inequalities | `missing` |
| 5.6 theorem 3 (p.193) | 5.6.3 theorem 5.12 (p.220) | H^{n-1} and Cap_1 | `missing` |
| 5.7 lemma 1 (p.195) | 5.7.1 lemma 5.2 (p.222) |  | `missing` |
| 5.7 lemma 2 (p.196) | 5.7.1 lemma 5.3 (p.223) |  | `missing` |
| 5.7 theorem 1 (p.199) | 5.7.2 theorem 5.13 (p.226) | Blow-up of reduced boundary | `missing` |
| 5.7 corollary 1 (p.203) (corollary -> theorem) | 5.7.2 theorem 5.14 (p.230) | More on blow-up of reduced boundary | `missing` |
| 5.7 lemma 3 (p.204) | 5.7.3 lemma 5.4 (p.231) |  | `missing` |
| 5.7 theorem 2 (p.205) | 5.7.3 theorem 5.15 (p.231) | Structure Theorem for sets of finite perimeter | `missing` |
| 5.8 lemma 1 (p.208) | 5.8 lemma 5.5 (p.235) |  | `missing` |
| 5.8 theorem 1 (p.209) | 5.8 theorem 5.16 (p.236) | Gauss-Green Theorem | `missing` |
| 5.9 lemma 1 (p.210) | 5.9 lemma 5.6 (p.237) |  | `missing` |
| 5.9 theorem 1 (p.210) | 5.9 theorem 5.17 (p.238) | Approximating by hypersurfaces | `missing` |
| 5.9 theorem 2 (p.211) | 5.9 theorem 5.18 (p.238) | Approximate lim sup and lim inf | `missing` |
| 5.9 theorem 3 (p.213) | 5.9 theorem 5.19 (p.241) | Fine properties of BV functions | `missing` |
| 5.9 corollary 1 (p.216) (corollary -> theorem) | 5.9 theorem 5.20 (p.244) | BV and mollifiers | `missing` |
| 5.10 theorem 1 (p.217) | 5.10.1 theorem 5.21 (p.245) | BV functions of one variable | `missing` |
| 5.10 lemma 1 (p.219) | 5.10.2 lemma 5.7 (p.248) |  | `missing` |
| 5.10 theorem 2 (p.220) | 5.10.2 theorem 5.22 (p.248) | Essential variation on lines | `missing` |
| 5.11 lemma 1 (p.222) | 5.11 lemma 5.8 (p.250) |  | `missing` |
| 5.11 lemma 2 (p.222) | 5.11 lemma 5.9 (p.250) |  | `partly-mathlib` |
| 5.11 theorem 1 (p.222) | 5.11 theorem 5.23 (p.251) | Criterion for finite perimeter | `missing` |
| 6.1 theorem 1 (p.228) | 6.1.1 theorem 6.1 (p.258) | Differentiability for BV functions | `missing` |
| 6.1 theorem 2 (p.230) | 6.1.2 theorem 6.2 (p.260) | Differentiability for Sobolev functions | `missing` |
| 6.1 theorem 3 (p.232) | 6.1.3 theorem 6.3 (p.262) | Approximate differentiability | `missing` |
| 6.1 theorem 4 (p.233) | 6.1.3 theorem 6.4 (p.263) | BV and approximate differentiability | `missing` |
| 6.2 theorem 1 (p.235) | 6.2 theorem 6.5 (p.265) | Almost everywhere differentiability | `missing` |
| 6.2 theorem 2 (p.235) | 6.2 theorem 6.6 (p.266) | Rademacher's Theorem again | `partly-mathlib` |
| 6.3 theorem 1 (p.236) | 6.3 theorem 6.7 (p.267) | Properties of convex functions | `partly-mathlib` |
| 6.3 theorem 2 (p.239) + 6.3 theorem 3 (p.240) (merged) | 6.3 theorem 6.8 (p.271) | Second derivatives as measures | `missing` |
| 6.4 theorem 1 (p.242) | 6.4 theorem 6.9 (p.273) | Aleksandrov's Theorem | `missing` |
| 6.5 theorem 1 (p.245) | 6.5 theorem 6.10 (p.277) | Whitney's Extension Theorem | `missing` |
| 6.6 theorem 1 (p.251) | 6.6.1 theorem 6.11 (p.283) | Approximating Lipschitz functions | `missing` |
| 6.6 theorem 2 (p.252) | 6.6.2 theorem 6.12 (p.283) | Approximating BV functions | `missing` |
| 6.6 corollary 1 (p.254) (corollary -> theorem) | 6.6.2 theorem 6.13 (p.285) | Pointwise approximations for BV functions | `missing` |
| 6.6 theorem 3 (p.254) | 6.6.3 theorem 6.14 (p.286) | Pointwise approximations for Sobolev functions I | `missing` |
| 6.6 corollary 2 (p.256) (corollary -> theorem) | 6.6.3 theorem 6.15 (p.288) | Pointwise approximations for Sobolev functions II | `missing` |

---

## 3. What we are unsure of

1. **Unnumbered *Application* (de la Vallée-Poussin criterion, pp. 71–72):** Immediately following the proof of `Theorem 1.43`, Evans–Gariepy states and proves the superlinear criterion $\sup_k \int_U \psi(|f_k|)\,dx < \infty \implies$ uniform integrability and weak-$L^1$ precompactness under an italicized `Application.` heading rather than a numbered `THEOREM` or `LEMMA` heading. Because `EvansGariepy2015.csv` records only numbered theorem/lemma/corollary/proposition and definition headings, this criterion is not given a separate CSV row, and is instead documented alongside `Theorem 1.43` in `docs/BOOK_COVERAGE.md`.
2. **Outer-measure vs. $\sigma$-algebra measure conventions:** As in the 1992 scout, Evans–Gariepy defines a "measure" to be what Mathlib calls an `OuterMeasure` (`MeasureTheory.OuterMeasure α`), so statements in Chapter 1–2 that quantify over arbitrary (not necessarily measurable) subsets require either `OuterMeasure` lemmas or `toMeasure` / `MeasurableSet` bridges when translating to `MeasureTheory.Measure`.
3. **Remaining `name-only` rows:** The 74 carried-over `name-only` rows (all `missing` results in Chapters 1.2 and 2–6) reflect negative searches across Mathlib, `lean/`, and the sibling repositories; alternative encodings could still exist for sub-ingredients.

---

## 4. What surprised us

1. **Uniform promotion of Corollaries, Propositions, and titled Lemmas to `THEOREM`s:** Every single one of the 14 Corollaries and 3 Propositions from 1992—along with the 4 Lemmas in Chapters 2 and 4 that carried titles or major standalone estimates (`2.2 Lemma 2` on Steiner symmetrization, `4.7 Lemmas 1–2` on $K^p$, and `4.8 Lemma 1` on capacity estimates)—was promoted to a `THEOREM` in the 2015 revision, and every `THEOREM` in the 2015 book now carries a parenthesized title (note that `Theorems 3.11` and `3.13` both carry the identical title `(Integration over level sets)` on pp. 139 and 140).
2. **Silent fix of the 1992 Variant Dominated Convergence Theorem (`Theorem 1.20`, p. 28):** The 1992 printing (`1.3 Theorem 4`, p. 21) omitted the hypothesis $g_k \to g$ $\mu$-a.e. on the dominating functions, which had been flagged as a source defect in `docs/BOOK_COVERAGE.md`. The 2015 revision explicitly restores *"If also $g_k \to g$ $\mu$-a.e. and $\lim_{k\to\infty} \int g_k\,d\mu = \int g\,d\mu$"*, resolving the ambiguity cleanly.
3. **Scoping of `Theorem 1.42` (*Weak compactness in $L^p$*, p. 68) to $1 < p < \infty$:** The 1992 edition bundled the $p = \infty$ weak-* compactness case into `1.9 Theorem 3`, whereas the 2015 revision restricts `Definition 1.32` to $1 \le p < \infty$ and `Theorem 1.42` to $1 < p < \infty$, moving $L^\infty$ weak-* convergence to Section `1.9.4` (*Measures of oscillation*).
4. **Elementary $L^2$-truncation proof of `Theorem 1.43` (sequential Dunford–Pettis):** Rather than using abstract functional analysis on $(L^\infty)^*$, Evans–Gariepy proves weak-$L^1$ sequential compactness on pp. 70–71 in one page by truncating $f_k$ at height $l \in \mathbb{N}$ and applying weak compactness in $L^2(U)$ (`Theorem 1.42`, already proved in `lean/AnalysisBase/Lp/Reflexive.lean`) to extract a diagonal subsequence—providing a direct blueprint for proving the project's `Dunford-Pettis` challenge.
5. **Mathlib already has the full measure disintegration theorem (`Theorem 1.45`, *Slicing measures*, p. 75):** Although Young measures (`Theorem 1.46`) are not in Mathlib, the disintegration of finite Radon measures on $\mathbb{R}^n \times \mathbb{R}^m$ (`Theorem 1.45`) is completely covered in Mathlib via `MeasureTheory.Measure.condKernel`, `MeasureTheory.Measure.compProd_fst_condKernel`, and `MeasureTheory.Measure.integral_condKernel`.
