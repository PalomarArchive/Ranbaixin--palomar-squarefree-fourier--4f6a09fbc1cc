# A logarithmic mean-square criterion for the squarefree counting error

Let $Q(x)$ count the squarefree positive integers up to $x$. Define
$$
E(x)=Q(x)-6x/\pi^2,\qquad
A(X)=\frac{1}{\log X}\int_1^X |E(x)|^2\frac{dx}{x^{3/2}}\quad(X>1).
$$

## The criterion

The mean $A(X)$ has a limit in $[0,+\infty]$. Its lower limit is finite if and only if the Riemann hypothesis holds, all nontrivial zeros of the Riemann zeta function are simple, and the series
$$
S=\sum_{\rho}\left|\frac{\zeta(\rho/2)}{\rho\zeta'(\rho)}\right|^2
$$
converges. The sum includes both signs of the imaginary part. When these conditions hold, the limit equals $S$. Boundedness of $A(X_j)$ along even one sequence $X_j$ tending to infinity forces all three conditions. If any of these conditions fails, then $A(X)\to+\infty$. In the case of simple zeros we also have
$$
\liminf_{X\to\infty}A(X)\ge S
$$
in the extended nonnegative reals. The Lean statement uses total division, including at zero. The separate divergence alternative handles any failure of simplicity without interpreting a quotient at a multiple zero as a residue.

The main statements are `SquarefreeMean.squarefree_criterion` and `SquarefreeMean.extended_logarithmic_limit`. See `SquarefreeMean.squarefree_obstruction` for the bound and divergence, and `SquarefreeMean.conditions_from_means` for the implication from bounded means in logarithmic time. These results do not assume the Riemann hypothesis or any average error estimate. The implication does not establish that such a bounded sequence exists.

## Extracting all fixed frequencies from one subsequence

This project formalizes Theorem 1 of [A logarithmic mean-square criterion for the squarefree counting error](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md). It uses a different argument from Section 2 of that paper.

Set $h(u)=e^{-u/4}E(e^u)$ for $u\ge0$. The identity between the mean square of $h$ on $[0,\log X]$ and $A(X)$ is part of the proof. Unique decomposition into a square and a squarefree number gives the Dirichlet series identity. After removing the main term we obtain the transform
$$
\frac{\zeta(s)}{s\zeta(2s)}-\frac{1}{\zeta(2)(s-1)}
$$
on its initial half-plane. The argument writes it as a quotient of holomorphic functions with a uniform bound on the half-plane with real part at least 1/8. A maximum principle and derivative estimates applied to a truncated transform restrict the possible uncancelled poles and recover the coefficient at each fixed frequency. A separate cancellation argument deals with the numerator. In particular the proof obtains the frequency limits directly, bypassing the auxiliary smooth tests in the paper.

For any finite collection of frequencies, subtract the corresponding trigonometric polynomial from $h$ and expand its squared norm. Distinct exponentials are asymptotically orthogonal. The upper bounds obtained in this way for all finite sums of squared coefficients give the lower limit inequality.

## Proof methods and earlier results

For the converse, the proof constructs a compactly supported probability kernel with rapid Fourier decay. A weighted inverse transform, Plancherel's theorem, and a rectangle contour shift relate its mean square to a sum over zeta zeros. Local factor removal and logarithm estimates control nearby zeros without a spacing assumption. A pointwise increment bound for the squarefree count then lets us remove the smoothing. The contour moves to real part 1/8 in the original Dirichlet variable. The gamma recurrence and a concavity estimate for finite Euler products give the power saving on the left and reflected lines.

`SquarefreeMean.squarefree_approximation` supplies the smoothing and tail estimates. Under the three conditions, `SquarefreeMean.squarefree_residual` gives the exact residual mean square after subtracting any finite selection of the zeta frequencies. The declarations with extra transform or contour hypotheses describe intermediate steps. The final criterion has no such inputs.

[Meng](https://arxiv.org/abs/1408.0429v2) obtains the same constant under additional hypotheses and studies weak mean-square bounds across the family of k-free counting functions. [Pintz](https://doi.org/10.1556/314.2022.00007) gives general lower bounds for arithmetic error terms arising from poles. The particular question here is what one bounded sequence of logarithmic mean squares for the squarefree count forces. See the [source manuscript](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md) for a detailed comparison.

The optimal pointwise order in [Erdős 969](https://www.erdosproblems.com/969) remains outside the scope. No priority or external peer review is claimed.

## Verification

Read [Challenge.lean](Challenge.lean) for the statements and [Solution.lean](Solution.lean) for the proofs. The statement module deliberately leaves proof holes for the declarations listed in [comparator.json](comparator.json). The proof-hole counts and axioms reported in [formalization.yaml](formalization.yaml) concern the solutions. Build with `lake build Challenge Solution` and replay with `lake env leanchecker --verbose Solution` using the pinned Lean 4.35.0 and Mathlib versions. Comparator is a separate check.

OpenAI Codex assisted with the source paper, the Lean development, proof checks and documentation. Review was internal and automated. The repository licence applies to this Lean project. Cited works retain their own terms.
