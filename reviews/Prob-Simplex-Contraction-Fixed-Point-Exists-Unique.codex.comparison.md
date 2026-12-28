# Prob-Simplex-Contraction-Fixed-Point-Exists-Unique

## Source premises

Local target in docs/proposals/FINITE-STATE-MFG.md §5.3. On any nonempty finite state set, for every ambient real vector map preserving the probability simplex and every uniform Lipschitz bound 0 ≤ K < 1 there, exactly one simplex point is fixed. GMS 2010 Theorem 1 instead gives Nash minimizer existence for each π,V under Assumptions 1 and 2. GPV 2016 Theorem 10.1 assumes absolutely continuous initial mass and uniform regularity and measure bounds on F for continuum existence.

| Binder or hypothesis | Classification |
|---|---|
| ι state type | source |
| Fintype ι | source |
| Nonempty ι | source |
| simplex coordinate nonnegativity for each i | source |
| simplex mass sum equals one | source |
| m₁ first vector | source |
| m₁ belongs to simplex | source |
| m₂ second vector | source |
| m₂ belongs to simplex | source |
| Φ ambient vector map | source |
| K nonnegative real | source |
| hMap simplex invariance | source |
| hK strict upper bound one | source |
| hLip uniform distance inequality | source |
| m_star unique simplex fixed point | source |

Verdict: PASS

The note correctly drops the proposal’s misleading source analogy. Neither cited model supplies the contraction. In lean/MFG/FiniteState/Existence.lean, MapsTo and hLip restrict only simplex inputs, NNReal includes zero and Pi distance is the finite sup metric. Spec/FiniteState/Basic.lean imposes exactly the two probability constraints. A vertex exists and the constant map to it works at K = 0. The closed simplex is complete, so iteration converges there and the strict bound forces any two fixed points to coincide. The unique point depends on ι and Φ alone, independently of the bound or starting point. The conjunction inside ∃! confines uniqueness to the simplex. This is precisely the conditional fixed-point result, with no model-specific claim.

The statement is readable in the stated conventions. No additional support, duality, weak compactness or target-space assumption enters. No statement-specific warning from mfg.py coherence. Its two failures concern stale book editions.
