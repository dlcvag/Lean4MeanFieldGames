# Report: `GPS-SUPER-PROOF-GRAPH`

## Summary of Work

Produced the source-level proof dependency graph of `literature/papers/GomesPimentelSanchezMorgado2016/super-April2015.tex` (`1,392` lines, SHA-256 `0e38ea1a400aede6b5f95868b1a29fb696491c1d9c001abb29c596dc58b345fa`) in:

- `paper_registry/analysis/GomesPimentelSanchezMorgado2016-graph.md`
- `paper_registry/analysis/GomesPimentelSanchezMorgado2016-graph.csv`

## Key Results & Verification

1. **Complete Label, Citation, and Edge Coverage**:
   - All `87` active `\label{...}` declarations (`75` mathematical/equation/theorem labels and `12` section/subsection headers) appear in the node catalogue at their exact declaration lines (`3` commented-out labels are documented separately).
   - All `48` active `\cite{...}` keys appear as `cite:*` nodes, alongside `3` unlabelled proof steps, `14` project/Mathlib/sibling/external evidence nodes, and `7` `SOURCE_GAP` nodes (`159` nodes total).
   - All `269` directed dependency edges in `GomesPimentelSanchezMorgado2016-graph.csv` have declared endpoints, valid line numbers in `1..1392`, no duplicates, and form an acyclic DAG.

2. **Separate Closure of `teo:sec12` vs. `teo:intro2`**:
   - **`teo:sec12` (`94` active nodes in `CLOSURE_TEO_SEC12`)**: Proves the uniform a priori HJ Lipschitz estimate $\|Du^\epsilon\|_{L^\infty(\mathbb{T}^d \times [0,T])} \le C$ for smooth solutions of `eq:smfg`. It avoids both mixed-norm maximal regularity (`lrsqc2` in the 2015 paper) and the isotropic parabolic $W^{2,1}_r$ Calderón–Zygmund bootstrap + regularized existence proof, and its 50-line parameter lemma (`techlemma`, lines 1304–1379) explicitly includes $0 \le \mu < 1$, simultaneously covering the subquadratic case at $\mu = 0$.
   - **`teo:intro2` (`14` additional nodes in `CLOSURE_TEO_INTRO2_ONLY`)**: Adds regularized existence (`gap:reg-existence`), isotropic parabolic $W^{2,1}_r$ Calderón–Zygmund regularity (`ext:parabolic-cz-isotropic`), the `[GPM2]` Sections 11–13 bootstrap + logarithmic Hopf–Cole $w = -\ln m^\epsilon$ Lipschitz estimate (`S.GPM2-post-lip-bootstrap`), and Arzelà–Ascoli $\epsilon \to 0$ compactness.

3. **Foundational Pillars & 7-Phase Order of Work**:
   - Detailed the four foundational inputs for `teo:sec12` (`ext:sobolev-embedding-torus`, `ext:heat-kernel-torus`, `ext:linear-fp-solver`, `ext:adjoint-duality-pairing`), noting that testing `ADJ2` with smooth mollified Dirac initial data $\rho^\eta(\cdot,\tau) = \eta_\delta(\cdot - x_0)$ allows every adjoint step (`7A2`–`uReg1`) to be carried out by classical smooth integration by parts on $\mathbb{T}^d \times [\tau,T]$.
   - Provided a 7-phase order of work in §3.2 of `GomesPimentelSanchezMorgado2016-graph.md`.

4. **`SOURCE_GAP`s and Neutral Author-Review Items**:
   - Identified `7` `SOURCE_GAP` nodes, including:
     - `gap:pram1-pehm-vs-h-integral` (`super-April2015.tex:1121` cites `pehm` $\iint Hm^\epsilon \le C$ to bound the unweighted integral $\iint |Du|^\mu H\,dx\,dt$, whereas the unweighted bound $\iint H \le C + C\iint g_\epsilon(m^\epsilon) \le C$ follows from Corollary `c4p1` of `[GPM2]` combined with Theorem `emsupere` since $\alpha < \frac{2}{d(1+\mu)-2} < \frac{d(1+\mu)}{d(1+\mu)-2}$),
     - `gap:ah-missing-d-gt-2` (`ah`, `teo:intro2`, and `teo:sec12` omit $d > 2$, which is used in `uReg1` Step 4 and `techlemma`), and
     - `gap:cor2sec84-uses-superq-upper` (`superq` is never cited by `\ref{superq}`, its lower bound is unused, and its upper bound is implicitly used in `cor:cor2sec84`).
