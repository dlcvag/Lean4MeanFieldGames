# Report: `TRANSPORT-PLAN`

## What was done

1. Verified the isolated checkout branch is `work/TRANSPORT-PLAN` at baseline commit
   `1b310a17ad56f609854f9e194f24ce98c518a87e`.
2. Audited every registered paper in `paper_registry/` (`ROADMAP.md`, `paper_registry/analysis/*.md`,
   and the TeX sources under `literature/papers/`) for optimal-transport, continuity-equation,
   Fokker–Planck, and variational density–flux requirements, with exact file and line citations:
   `GomesRicciardi2026`, `FerreiraGomesUcer2025`, `GomesUcer2026`,
   `FerreiraGomesTada2021`, `GomesPimentelSanchezMorgado2015` & `2016`, `Evans2010Adjoint`, and the
   representative MFG target in `plan.md` §14. Coordinated the boundary with
   `docs/GR_VARIATIONAL_PLAN.md` on `main` so convex-analytic items G1–G10 are referenced rather
   than duplicated.
3. Searched `.lake/packages/mathlib/Mathlib` (`v4.35.0`), `lean/`, all six read-only sibling
   repositories (`LpSpaces`, `StationaryMFG`, `WeakStrongMFG`, `LeanForMFG`, `DeGiorgi`,
   `priceMajidMelihKhaled`), and `TauCeti` (`v4.35.0` pinned on `main` vs `v4.36.0-rc2`) to compile
   an exact declaration inventory.
4. Elaborated **12 proposed theorem statements** (all 6 theorems of Group 1 on compact metric Borel
   spaces, all 5 theorems of Group 2 on the Euclidean-metric torus $\mathbb{T}^d$, plus preview
   theorem G3.1 bounding $W_1(\mu_t, \mu_s)$ by the space-time $L^1$ flux integral on
   $(s, t) \times \mathbb{T}^d$) with `sorry` against pinned Mathlib `v4.35.0` in an external
   scratch file
   (`~/.gemini/antigravity/brain/0ae2f498-b6e6-4cff-95ae-7ec0c03cf204/scratch/TransportPlanScratch.lean`)
   using `lake env lean` with `linter.mathlibStandardSet` enabled (exit code `0`, zero linter
   warnings aside from `sorry`).
5. Wrote `docs/TRANSPORT_PLAN.md` organizing the work into 7 deliverable groups (4–6 results each,
   33 results total) mapped to `book/structure.toml` (`AnalysisBase/Transport`,
   `PDEBase/FokkerPlanck`, `MFG/Potential`), alongside a neutral list of 8 source imprecisions.

## Surprises

1. **None of the currently registered MFG papers uses static $W_p$, Kantorovich–Rubinstein duality,
   or quadratic metric Benamou–Brenier directly in its proof closure.** All registered papers work
   with weak Eulerian continuity or Fokker–Planck equations, and `GomesRicciardi2026` uses a
   generalized dynamic Benamou–Brenier / Cardaliaguet–Graber density–flux problem (`var2`,
   `def:M`) with inflow boundary flux $j$, dualized via **Fenchel–Rockafellar** (`dualityA`) rather
   than static Kantorovich coupling duality.
2. **`TauCeti` coverage across pins:** `TauCeti v4.35.0` (now pinned on `main` per `plan.md` §14)
   already contains 150 Optimal Transport files covering couplings, $W_p$ metric axioms,
   compactness, narrow convergence, Kantorovich and Kantorovich–Rubinstein duality, Brenier's
   theorem, superposition, and the Euclidean continuity equation; meanwhile, Euclidean
   `BenamouBrenier.lean` and `DisplacementInterpolation.lean` are absent in `v4.35.0` and already
   present in `TauCeti v4.36.0-rc2`. Deferring Group 7 (metric Benamou–Brenier) until after the
   `v4.36.0` Mathlib + TauCeti upgrade avoids duplicating 2,000+ lines of proofs.
3. **Torus $\ell^\infty$ vs $\ell^2$ metric trap (and clean `WithLp 2` resolution):**
   `UnitAddTorus (Fin d)` carries Mathlib's $\ell^\infty$ product metric, which disagrees with
   `EuclideanSpace ℝ (Fin d)`'s $\ell^2$ norm for $d \ge 2$ (making periodic Euclidean $1$-Lipschitz
   duality and Euclidean kinetic Benamou–Brenier false if `UnitAddTorus`'s default metric is used).
   Because coordinatewise squared circle distances sum to $\min_{k \in \mathbb{Z}^d} \|x - y - k\|_2^2$,
   `WithLp 2 (Fin d → UnitAddCircle)` gives the exact flat Riemannian ($\ell^2$) quotient metric
   out of the box in Mathlib `v4.35.0` (missing only a one-line `CompactSpace` transfer via
   `PiLp.homeomorph 2`).

## Open decisions / items for owner review

1. **`Spec/Transport` vs `TauCeti` re-export on `main`:** `IsCoupling` and `wassersteinEDist` in
   `docs/TRANSPORT_PLAN.md` match `TauCeti.IsCoupling` and `TauCeti.wassersteinEDist` verbatim.
   Please confirm whether `AnalysisBase/Spec/Transport` should re-export `TauCeti`'s definitions
   directly via `abbrev` or keep pure-Mathlib `Spec/` definitions bridged in `Interface/Transport`.
2. **Torus Wasserstein carrier (`torusWassersteinDist`):** Please confirm the proposed design of
   keeping probability measures on `UnitAddTorus (Fin d)` (for seamless compatibility with
   `torusMeasure` and `cylinderMeasure`) while pushing forward along `(PiLp.homeomorph 2 _).symm`
   to `WithLp 2 (Fin d → UnitAddCircle)` for the Euclidean torus metric.
3. **`GomesRicciardi2026` Theorem 4.1 (`duality`) hypothesis:** As detailed in Section 5 item 2 of
   `docs/TRANSPORT_PLAN.md`, evaluating $\mathcal{I}$ at $v = u_T$ gives $\inf \mathcal{I} < +\infty$,
   whereas Fenchel–Rockafellar attainment requires $\inf_{\mathscr{I}} \mathcal{I} > -\infty$
   (equivalently existence of at least one finite-action inflow pair $(m, w) \in \mathscr{M}$).
   Please confirm whether `gr_fenchel_rockafellar_existence` should take $\inf_{\mathscr{I}} \mathcal{I} > -\infty$
   (or feasibility of $\mathscr{M}$) as an explicit hypothesis or construct a feasible inflow pair
   under strengthened smoothness assumptions on $\Omega, m_0, j$.
