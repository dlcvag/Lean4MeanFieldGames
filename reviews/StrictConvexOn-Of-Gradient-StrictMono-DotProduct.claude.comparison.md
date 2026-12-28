# Fidelity audit (claude) of StrictConvexOn-Of-Gradient-StrictMono-DotProduct

## Premises from the source (read before the Lean)

Ekeland and Temam (1999), Chapter I, section 5.2. V is a real (Hausdorff) locally convex space with dual V*. Definition I.5.2 (printed p. 23): F : V -> R is Gateaux-differentiable at u if the one-sided directional derivative F(u; v) = lim_{lambda -> 0+} (F(u + lambda v) - F(u))/lambda exists for every v and equals <v, u*> for some u* in V*; u* = F(u) is the Gateaux differential. Proposition I.5.4 (printed pp. 24-25): for F Gateaux-differentiable on a convex A in V, "F convex over A" iff F(v) >= F(u) + <F(u), v - u> for all u, v in A (5.12 iff 5.13), and "F strictly convex over A" iff the same with strict inequality for u != v ((5.14 iff 5.15)). Proposition I.5.5 (printed pp. 25-26): F Gateaux-differentiable on convex A is convex iff F is monotone, <u1 - u2, F(u1) - F(u2)> >= 0 (5.20). The converse half argues with phi(lambda) = F(u + lambda(v - u)), phi differentiable with phi'(lambda) = <v - u, F(u + lambda(v - u))>, increasing, hence convex. All variables u, v, u1, u2 are universally quantified over the points of the domain; A is a standing convex set; F is real valued. The source prints NO statement that strict monotonicity of F gives strict convexity. The source quantifies (5.20) over V although A is the stated domain; this is a typographical looseness only.

## Note and Lean

Lean: AnalysisBase.Convex.strictConvexOn_of_gradient_strictMono_dotProduct {d : N} {s : Set (Fin d -> R)} (hs : Convex R s) {f} {g : (Fin d -> R) -> Fin d -> R} (hf : forall x in s, HasFDerivAt f (sum i, g x i • proj i) x) (hmono : forall x in s, forall y in s, x != y -> 0 < (g x - g y) dotProduct (x - y)) : StrictConvexOn R s f. It matches the challenge in Challenges/AnalysisBase/Convex/StrictMonotoneGradient.lean exactly. The sum sum i, g x i • proj i is the continuous linear functional v -> sum_i g(x)_i v_i, which is what the note says (Df(x)(v) = sum_i g(x)_i v_i). Note Statement: d natural, s convex, f real valued on R^d, g the coordinate representation of the Frechet derivative on s, strict positivity (g x - g y).(x - y) > 0 for distinct points, conclusion strict convexity. This is a faithful reading of the Lean. The Fidelity section says no source prints it, it is a project lemma (tag present), describes pp. 23-26 accurately, cites Proposition I.5.5 only for its converse argument, and states the Frechet-versus-Gateaux strengthening and the restriction to R^d. The space R^d is a restricted case of the source's locally convex V, which the note names in the title and Statement.

| Binder or hypothesis | Classification |
|---|---|
| d : N (so the space is Fin d -> R, the Euclidean coordinate space) | ruled (plan.md section 14, The setting, explicit Euclidean setting for calculus; project lemma, plan.md section 7; a restriction of the source's locally convex V to R^d) |
| s : Set (Fin d -> R) | source (domain A) |
| hs : Convex R s | source (A convex) |
| f : (Fin d -> R) -> R | source (F into R) |
| g : (Fin d -> R) -> Fin d -> R | typing (coordinate representative of the differential F) |
| hf : forall x in s, HasFDerivAt f (sum i, g x i • proj i) x | ruled (plan.md section 7, project lemma; Frechet derivative in place of Gateaux, a stronger hypothesis; the representation by coordinates is a typing device since every functional on R^d has this form) |
| hmono : forall x in s, forall y in s, x != y -> 0 < (g x - g y) dotProduct (x - y) | source (strict version of (5.20), with the pairing <u, u*> written as the dot product; project lemma) |
| conclusion StrictConvexOn R s f | source (strict convexity over A, (5.14)) |

No row is excess.

## Constants and witnesses

Conclusion depends on s and f only; g is determined on s by f, and no constants appear.

## Proof sketch (my own)

Let T(x) = sum_i g(x)_i proj_i, so T(x)(v) = sum_i g(x)_i v_i. Then (T(x) - T(y))(x - y) = sum_i (g(x)_i - g(y)_i)(x_i - y_i) = (g x - g y) dotProduct (x - y) > 0 for x != y in s. So the hypotheses of the base lemma (Frechet derivative T(x) at each x in s, strictly monotone) hold on the normed space R^d (sup norm; the topology is the standard one and Frechet differentiability is norm-independent in finite dimension). By the base argument: along gamma(t) = y + t(x - y), g = f o gamma has derivative T(gamma t)(x - y) strictly increasing on (0,1) because (T(gamma t2) - T(gamma t1))((t2 - t1)(x - y)) > 0, so g is strictly convex on [0,1], giving f(a x + b y) < a f(x) + b f(y). True as stated.

## Vacuity and junk values

Satisfiable: f(x) = (1/2) sum_i x_i^2 with g = id has T(x) = proj-sum with derivative x . v and (x - y).(x - y) > 0. For d = 0, Fin 0 -> R is a point, s has at most one element, hmono is vacuous and the conclusion is true; harmless and not a Lean convention that changes the reading. No fderiv, no integrals, no division; the explicit HasFDerivAt witness excludes totalized defaults. Readability: good, the dot-product form is the one used by the mean-field-game paper challenges (identified use, section 14).

## Weak target

A project lemma, specialization of the normed-space lemma; not presented as the source's theorem; no coverage claim.

Verdict: PASS
