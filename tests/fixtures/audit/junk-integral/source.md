# Source excerpt (made up)

**Standing assumptions.** $\mathbb{T}^d$ is the flat torus, $V \in L^2(\mathbb{T}^d)$, and $H(x,p,m) = \tfrac12 |p|^2 - g(m)$ with $g$ continuous, nondecreasing and $|g(m)| \le C(1 + m)$.

**Definition 2.1.** A pair $(m,u) \in L^2(\mathbb{T}^d) \times H^1(\mathbb{T}^d)$ with $m \ge 0$ is a *weak solution* if, for every $(\mu,\upsilon) \in L^\infty \times W^{1,\infty}$ with $\operatorname{ess\,inf} \mu > 0$,
$$\int_{\mathbb{T}^d} (\mu - m)\big(\upsilon + H(x, D\upsilon, \mu) - V\big) + (\upsilon - u)\big(\mu - \operatorname{div}(\mu D_pH(x,D\upsilon,\mu)) - 1\big)\,dx \ge 0.$$
Every integrand here is integrable, by the growth of $g$ and the bounds on $\mu$ and $\upsilon$; this is part of the definition.

**Theorem 2.2.** Under the standing assumptions, a weak solution exists.
