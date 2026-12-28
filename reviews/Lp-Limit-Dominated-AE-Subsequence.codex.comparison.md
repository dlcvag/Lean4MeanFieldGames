# Independent fidelity comparison: Lp-Limit-Dominated-AE-Subsequence

## Source reconstruction recorded before note or Lean inspection

Auditor: codex. Date: 2026-11-23. This comparison is a fresh reconstruction; no earlier comparison or seeded audit fixture was read.

Source: Brezis (2011), Theorem 4.9 pp. 94–95 and Chapter 4 standing setting pp. 89–91. I read the local book extraction before any note or target. Omega carries a sigma-algebra and measure; sigma-finiteness is a standing assumption that the book calls inessential. Values are real and functions are identified almost everywhere. For every exponent 1 <= p <= infinity, sequence f_n in Lp, and f in Lp with norm_p(f_n-f) tending to zero, there exist an increasing subsequence index n_k and a single h in Lp such that f_(n_k)(x) tends to f(x) almost everywhere and abs(f_(n_k)(x)) <= h(x) for every k almost everywhere. The k quantifier can be moved inside a single a.e. assertion by countability. h and the subsequence may depend on p,mu,f and the entire sequence; neither is allowed to depend on x as a choice of subsequence, or on k as a separate dominating function.

The source explicitly includes p=infinity and says it is obvious. For finite p, choose a subsequence whose consecutive Lp distances sum, use Minkowski and monotone convergence to obtain an Lp majorant of their telescoping absolute increments, then identify the a.e. limit with f using norm convergence. Alternatively select norm_p(f_(n_k)-f)<=2^-k and dominate by abs(f)+sum_k abs(f_(n_k)-f). The same scalar proof uses no sigma-finiteness. For p=infinity, the whole sequence has bounded norms, so a constant essential bound dominates it and norm convergence implies pointwise convergence off a countable union of null sets. For general Banach-valued inputs the scalar majorant argument uses norms; completeness supplies the limit of the pointwise Cauchy subsequence, and a.e. strong measurability is the appropriate hypothesis. Such generalization is permitted by plan.md section 14 and serves vector-valued estimates on restricted Lebesgue measure and cylinders.

## Source against note and note against Lean

Inspected the note, `Challenges/AnalysisBase/Lp/ConvergenceTheorems.lean:46`, and `lean/AnalysisBase/Lp/ConvergenceTheorems.lean:143`. The note, challenge, and implementation quantify real-valued raw functions, `MemLp` membership of every sequence term and the limit, and convergence of their difference seminorms. They all conclude a strictly increasing Nat-indexed subsequence, one real Lp majorant, a.e. convergence to the specified limit, and a.e. domination for every index. This is the full Theorem 4.9, including p=infinity, with the explicitly disclosed removal of sigma-finiteness. No finite measure or finite exponent restriction is hidden.

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe for alpha | typing | universe parameter only |
| alpha : Type | standing | measure-space carrier |
| MeasurableSpace alpha | standing | source sigma-algebra |
| mu : Measure alpha | ruled | plan.md section 14, general measures; the summable-majorant proof below removes sigma-finiteness |
| p : ENNReal | source | all exponents through infinity |
| hp : 1 <= p | source | the theorem's exponent range, including p=infinity |
| f : Nat -> alpha -> Real | source | sequence of real functions |
| f0 : alpha -> Real | source | the prescribed limit function |
| hf : forall n, MemLp (f n) p mu | source | every term belongs to Lp |
| n : Nat in hf | source | every sequence index |
| hf0 : MemLp f0 p mu | source | the limit belongs to Lp |
| hlim : norm_p(f_n-f0) tends to zero | source | strong Lp convergence |
| n : Nat in hlim | typing | sequence parameter of the limit |
| Existential phi : Nat -> Nat | source | one subsequence, independent of x |
| Existential h : alpha -> Real | source | one majorant for all subsequence terms |
| StrictMono phi | source | genuinely increasing subsequence indices |
| MemLp h p mu | source | integrable-power or essentially bounded majorant as appropriate |
| x : alpha in the a.e. convergence assertion | source | pointwise convergence off a null set |
| k : Nat in the pointwise convergence limit | typing | subsequence parameter |
| k : Nat in the domination assertion | source | every subsequence term is dominated |
| x : alpha in the a.e. domination assertion | source | domination off a null set |

No project-defined predicate or structure occurs in the target closure. No extra hypotheses are hidden in bundles.

## Independent proof of the admitted general-measure setting

Choose strictly increasing phi(k) with norm_p(f_(phi(k))-f0)<=2^-k. Let d_k=abs(f_(phi(k))-f0). Minkowski gives summable Lp norms. For finite p, monotone convergence applied to nonnegative partial sums, together with Minkowski, gives G=sum d_k in Lp, finite a.e. This implies d_k tends to zero a.e. and abs(f_(phi(k)))<=abs(f0)+G, so h=abs(f0)+G works. There is no countable covering by finite-measure sets in this proof. For p=infinity, the same majorant series is uniformly bounded outside the union of its countably many exceptional null sets; alternatively the whole sequence converges a.e. and its norms are uniformly bounded. The majorant belongs to L-infinity on arbitrary, including infinite, measure spaces.

The implementation takes the sum in `Lp Real p mu` and uses `Lp.hasSum_coeFn_tsum`; I inspected its signature in Mathlib `LpSpace/InfiniteSum.lean:129`, which assumes 1<=p and completeness of the target but no finite exponent or measure condition. It is therefore not accidentally using a finite-p statement at infinity. Real completeness is already present.

## Definitions and representative independence

`MemLp` was inspected in the pinned Mathlib `LpSeminorm/Defs.lean:154`: it is `eLpNorm f p mu < infinity`, and `eLpNorm` explicitly returns infinity unless f is a.e. strongly measurable. At finite positive p it is the nonnegative integral power; at p=infinity it is the essential supremum. Thus memberships imply the required genuine measurable Lp data and rule out any integrability fallback. `AEStronglyMeasurable` supplies a strongly measurable representative equal a.e.; real-valued strong measurability is the right scalar version of the source's convention.

Raw-function carriers faithfully represent the book's a.e. classes. If each f_n or f0 is replaced a.e., the countable union of exceptional sets leaves a common full-measure set on which convergence and domination are unchanged. The implementation's choice of an Lp representative for G is harmless for its existential, a.e. conclusions. No canonical majorant or canonical subsequence is asserted. Nonnegativity of h is implicit in domination and can also be secured by the explicit construction; it need not be a separate global condition.

## Vacuity, constants, endpoints, and traps

The zero sequence and zero limit have witness phi(k)=k and h=0 on every measure space. Every constant Lp sequence also satisfies the premises. The single h and phi can depend on the entire sequence, limit, exponent and measure, exactly as in the source; neither depends on k or x in an impermissible way. Countability makes `forall k, a.e. x` equivalent to `a.e. x, forall k`. p=1 and p=infinity are both actually included; no p=0 or finite-dimension convention enters. There are no total derivatives, real infima, divisions, or Bochner integrals in the target. This proves the real theorem, rather than only an a.e. subsequence without a majorant. It makes no false L1 weak compactness claim.

The root's read-only coherence run reported no nullary-Prop warning for this statement. No build or audit-record mutation was performed here. The theorem is a faithful and justified general-measure version of Theorem 4.9, with exact note/challenge/Lean agreement.

Verdict: PASS
