# Fidelity comparison — Legendre-Maximizer-Eq-Neg-Gradient

Auditor: codex (OpenAI). Date: 2026-11-28.

## Source premises recorded before Lean inspection

GomesPimentelVoskanyan2016.pdf, printed p. 10, §1.1.1, (1.7)–(1.8): fix state x and time t; L(x,·,t) is uniformly convex, H(x,p,t)=sup_v(-p·v-L(x,v,t)), p and v range over R^d. The attained unique maximizer is -D_p H(x,p,t). These parameters are arbitrary; the derivative is in the momentum variable. No uniform numerical constant is asserted.

Verdict: PASS

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| d : ℕ | standing | Finite Euclidean dimension; zero-dimensional case is harmless |
| L : ℝᵈ → ℝ | source | Lagrangian with state/time fixed |
| H : ℝᵈ → ℝ | ruled | plan.md section 14; majorant formulation in same Euclidean setting, proof below |
| p : ℝᵈ | source | Arbitrary momentum |
| vStar : ℝᵈ | source | Attained maximizing velocity |
| hH_le; universally quantified q : ℝᵈ | source | Supremum upper-bound property for every momentum |
| v : ℝᵈ inside hH_le | source | Every competing velocity |
| hH_att | source | Equality at the selected maximizing pair |
| hH_diff : DifferentiableAt ℝ H p | source | Derivative used in (1.8); explicit regularity for the claimed gradient |

## Comparison and adversarial checks

The source’s sign is negative in -p·v-L(v); the note and `lean/PDEBase/Control/Verification.lean:167` preserve that sign. The challenge repeats the same binders and both conjuncts. Fixing x,t loses no momentum quantification. The note explicitly discloses that global supremum equality and uniform convexity are replaced by a majorant, differentiability at p, and attainment. It identifies a given maximizer; it does not claim to prove existence of one. Any two maximizers satisfying these assumptions coincide, so uniqueness at p is retained.

Independent proof of this generalization: Φ(q)=H(q)+⟨q,vStar⟩+L(vStar) is nonnegative and Φ(p)=0. Its derivative at p is zero by Fermat, hence ∇H(p)+vStar=0. Substitution into attainment gives L(-∇H(p))=⟨p,∇H(p)⟩-H(p). No convexity or equality H=sup is needed away from p. This is a useful concrete optimal-control identity under plan.md section 14, not an abstract surrogate for a verification theorem.

There are no existential constants: the gradient and the velocity are determined by the supplied functions and p. Genuine `DifferentiableAt` excludes a junk zero gradient. No `sSup`, integral, division or project definition occurs. With L(v)=||v||²/2, H(q)=||q||²/2 and vStar=-p, all hypotheses hold in every dimension, including zero. All quantifiers and hypotheses are readable. None of the support, scalar-duality, vector-target, or L¹ compactness traps arises.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 986 notes and 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a fixed-Prop warning. No warning for this statement was printed. No argument-free project Prop occurs in its statement closure. This was a fidelity inspection, not a rebuild or a new proof-check certification. No other system’s comparison was read.
