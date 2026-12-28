# Report: `GPS-SUB-PROOF-GRAPH`

## Summary of Work

Produced the source-level proof dependency graph of `literature/papers/GomesPimentelSanchezMorgado2015/cpde_final.tex` (`2,670` lines, SHA-256 `1d3a05fe183ffbbf91cf6dd1075aeb1a48363e535f016a8296d4944e26ecf8c8`) in:

- `paper_registry/analysis/GomesPimentelSanchezMorgado2015-graph.md`
- `paper_registry/analysis/GomesPimentelSanchezMorgado2015-graph.csv`

## Key Results & Verification

1. **Complete Label, Citation, and Edge Coverage**:
   - All `154` active `\label{...}` declarations (`136` mathematical/equation/theorem labels and `18` section/subsection headers) appear in the node catalogue at their exact declaration lines (`17` commented-out labels are documented separately).
   - All `51` active `\cite{...}` keys appear as `cite:*` nodes, alongside `6` unlabelled proof steps, `11` project/Mathlib/external evidence nodes, and `7` `SOURCE_GAP` nodes (`229` nodes total).
   - All `380` directed dependency edges in `GomesPimentelSanchezMorgado2015-graph.csv` have declared endpoints, valid line numbers in `1..2670`, no duplicates, and form an acyclic DAG.

2. **Check of the $\mu = 0$ Superquadratic Hypothesis Suggestion (`paper_registry/ROADMAP.md`)**:
   - **Hypotheses**: Assumptions A1–A6 (`ah`–`bcc`) and A9 (`asbdpph` = `aspdpph` at $\mu = 0$) match verbatim. Superquadratic A8 at $\mu = 0$ (`adph`: $|D_pH(x,p)|^2 \le C H(x,p) + C$) follows automatically from subquadratic A1 (`ah`: $H \ge 1$ convex in $p$) + A9 (`asbdpph`: $|D^2_{pp}HM|^2 \le C\operatorname{tr}(D^2_{pp}HM^2) \implies 0 \le D^2_{pp}H \le CI$), which yields the convex self-bounding gradient inequality $|D_pH(x,p)|^2 \le 2CH(x,p)$. The quadratic lower bound in superquadratic A7 (`superq`, where $c_1 \ge 0$ is stated as non-negative at `super-April2015.tex:381`) fails for $\gamma < 2$ when $c_1 > 0$, but `superq` is **never cited anywhere** in `super-April2015.tex`.
   - **Exponents**:
     - Direct substitution $\mu = 0$ into `super-April2015.tex` (`techlemma` at line 1306 explicitly includes $0 \le \mu < 1$, $d > 2$) proves Main Theorem 1.1 (`teo:intro1`) for $0 < \alpha < \frac{2}{d - 2}$ for all $1 < \gamma < 2$.
     - Using subquadratic A8 (`dphs`: $|D_pH|^2 \le C|p|^{2(\gamma-1)} + C$) in `cor:cor2sec84` sharpens the $\mu = 0$ adjoint closure condition to $0 < \alpha < \frac{3\gamma - 2}{2(d - 2)(\gamma - 1)}$, which exceeds the subquadratic paper's range $\alpha < \frac{\gamma}{d(\gamma - 1)}$ for **all** $\gamma \in (1, 2)$ in dimensions $d \in \{3, 4\}$ and for all $\gamma \in [\frac{2d}{d+4}, 2)$ in dimensions $d \ge 5$, without mixed-norm maximal regularity (`lrsqc2`) or the unavailable `[PIM]` script (`techlemma`).

3. **Shared Nodes vs. Mixed-Norm Maximal Regularity**:
   - Every node is tagged with both its `2016` sharing status (`SHARED_IDENTICAL`: `80`, `SHARED_IMPORTED_BY_2016`: `59`, `SHARED_MU0_ANALOG`: `23`, `SUBQUAD_ONLY`: `67`) and its maximal-regularity dependency (`NONE`: `151`, `MIXED_MAX_REG_CORE`: `5`, `MIXED_MAX_REG_DOWNSTREAM`: `32`, `POST_LIP_ISOTROPIC`: `41`).

4. **`SOURCE_GAP`s and Neutral Author-Review Items**:
   - Documented `7` `SOURCE_GAP` nodes (`gap:reg-existence`, `gap:techlemma-pim`, `gap:lrsqc2-statement`, `gap:lemma3sec10-algebra`, `gap:cor2sec10-exponent-typo`, `gap:mholder-parabolic-embedding`, `gap:c8p-initial-datum-sign`) and minor typographical notes in §7 of `GomesPimentelSanchezMorgado2015-graph.md`.
