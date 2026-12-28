Verdict: PASS

# Fidelity Audit: `Orthogonal-Hyperplane-Splitting`

- **Note:** `vault/AnalysisBase/Lp/Orthogonal-Hyperplane-Splitting.md`
- **Lean declaration:** `AnalysisBase.Lp.exists_orthoEmbed_family`
- **Challenge:** `Challenges/AnalysisBase/Lp/HyperplaneSplitting.lean`
- **Source:** None (tagged `project-lemma`; no printed source is cited).

## Premises first

No printed source is cited. From the note's statement:

- Fix $d \ge 1$ and write $E_d = \mathbb{R}^d$ with its Euclidean norm and Lebesgue measure ($E_0$ is a point with Dirac mass).
- **Claim:** There exists a family $\mathrm{emb}_\nu : \mathbb{R} \times E_{d-1} \to E_d$ (defined for all $\nu \in E_d$) such that for every unit vector $\nu \in E_d$ with $\|\nu\| = 1$:
  1. $(w, y) \mapsto \mathrm{emb}_\nu(w, y)$ agrees with a measure-preserving measurable equivalence $e : \mathbb{R} \times E_{d-1} \simeq^m E_d$;
  2. $\langle \nu, \mathrm{emb}_\nu(w, y) \rangle = w$, $\|\mathrm{emb}_\nu(w, y)\|^2 = w^2 + \|y\|^2$, and $\mathrm{emb}_\nu(w, y) = w \nu + \mathrm{emb}_\nu(0, y)$;
  3. for every $f : E_d \to \mathbb{R}$ and $w \in \mathbb{R}$, $\int_{E_{d-1}} f(\mathrm{emb}_{-\nu}(w, y))\,dy = \int_{E_{d-1}} f(\mathrm{emb}_\nu(-w, y))\,dy$;
  4. for every integrable $f : E_d \to \mathbb{R}$, $(w, y) \mapsto f(\mathrm{emb}_\nu(w, y))$ is integrable on $\mathbb{R} \times E_{d-1}$ and $\int_{E_d} f = \int_\mathbb{R} \int_{E_{d-1}} f(\mathrm{emb}_\nu(w, y))\,dy\,dw$.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
| --- | --- | --- |
| `{d : ℕ}` | source | Ambient Euclidean dimension $d$. |
| `(hd : 1 ≤ d)` | source | Ensures $d \ge 1$ so `d - 1` does not truncate and $e_0$ exists. |

## Proof sketch (project lemma, `plan.md` §7)

Let $S : \mathbb{R} \times E_{d-1} \simeqₗᵢ[\mathbb{R}] E_d$ be the canonical coordinate splitting sending $(w, y)$ to $(w, y_0, \dots, y_{d-2})$, which is a measure-preserving measurable equivalence (for $d = 1$, $E_0$ is a singleton with unit mass and $S(w, 0) = w e_0$). For each unit vector $\nu$, choose a linear isometric equivalence $R_\nu$ of $E_d$ with $R_\nu e_0 = \nu$ (from `exists_linearIsometryEquiv_map_single`), and define $\mathrm{emb}_\nu(w, y) = R_\nu(S(w, y))$ (and arbitrary, say $0$, when $\|\nu\| \ne 1$). Then:

1. $e = R_\nu \circ S$ is a measurable equivalence and preserves Lebesgue measure because both $S$ and every orthogonal map $R_\nu$ preserve `volume`.
2. $\langle \nu, R_\nu S(w, y) \rangle = \langle R_\nu e_0, R_\nu S(w, y) \rangle = \langle e_0, S(w, y) \rangle = w$; $\|R_\nu S(w, y)\|^2 = \|S(w, y)\|^2 = w^2 + \|y\|^2$; and by linearity $R_\nu S(w, y) = w R_\nu e_0 + R_\nu S(0, y) = w \nu + \mathrm{emb}_\nu(0, y)$.
3. For the reflected direction, $T = R_\nu^{-1} R_{-\nu}$ is a linear isometry sending $e_0$ to $R_\nu^{-1}(-\nu) = -e_0$, hence maps $e_0^\perp = S(\{0\} \times E_{d-1})$ isometrically onto itself, inducing a measure-preserving linear isometry $U$ of $E_{d-1}$ with $\mathrm{emb}_{-\nu}(w, y) = \mathrm{emb}_\nu(-w, U y)$. Since $U$ is a measure-preserving equivalence, the Bochner integrals $\int_{E_{d-1}} f(\mathrm{emb}_{-\nu}(w, y))\,dy$ and $\int_{E_{d-1}} f(\mathrm{emb}_\nu(-w, y))\,dy$ are equal for every $f : E_d \to \mathbb{R}$ (including non-integrable $f$, where both are $0$).
4. For integrable $f$, $f \circ e$ is integrable on $\mathbb{R} \times E_{d-1}$ by measure preservation, and $\int_{E_d} f = \int_{\mathbb{R} \times E_{d-1}} f(e(w, y)) = \int_\mathbb{R} \int_{E_{d-1}} f(\mathrm{emb}_\nu(w, y))\,dy\,dw$ by Fubini's theorem.

## Detailed comparison

1. **Quantifiers and types:** All four conjuncts match the note exactly. Note `emb` is quantified over all `ν`, with all properties guarded by `‖ν‖ = 1` (explicitly noted in the note).
2. **Edge cases and junk values:** At `d = 1`, `E_0 = EuclideanSpace ℝ (Fin 0)` is a singleton with Dirac mass, `emb ν w 0 = w • ν`, and every identity holds. In (3), the equality of Bochner integrals holds unconditionally for all `f` because `U` preserves both integrability and the integral, so both sides are `0` together when non-integrable. In (4), `Integrable f volume` guarantees genuine Bochner integrals.
3. **Constants and witnesses:** The existential family `emb` depends only on `d`.
4. **Vacuity and fidelity:** Non-vacuous for all $d \ge 1$. The note's `## Fidelity` section plainly states that it is a project lemma with no printed source.
