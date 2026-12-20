# The logarithmic distribution of the normalized squarefree counting error

**Ranbaixin**

This Lean development proves Corollary 2 of [§5 of the manuscript](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md). The [challenge](Challenge.lean) states four targets. The [solution](Solution.lean) proves all four and imports only Mathlib.

The [accompanying note](PAPER.md) explains the estimates and how to recover both support endpoints.

## Statements

Let $Q(x)$ count positive squarefree integers through $\lfloor x\rfloor$, let $E(x)=Q(x)-6x/\pi^2$ and put $h(t)=e^{-t/4}E(e^t)$. In Lean, `signal` is this real number embedded in $\mathbb C$. The laws `empirical T` are the pushforwards by its real part of normalized Lebesgue measure on $(0,T]$ for $T>0$. Omitting $0$ leaves the law unchanged. Values at nonpositive $T$ have no bearing on the limit.

`SquarefreeMean.Conditions` requires the Riemann hypothesis, simplicity of all nontrivial zeros $\rho$ of $\zeta$, and
$$
 S=\sum_\rho|c_\rho|^2<\infty,\qquad
 c_\rho=\frac{\zeta(\rho/2)}{\rho\zeta'(\rho)}.
$$
The sum runs over both signs of the ordinates. The zero subtype uses the exclusions in Mathlib's `RiemannHypothesis`. Simplicity is explicit because division in Lean is total.

All four names have prefix `SquarefreeMean`.

| Target | Statement |
| --- | --- |
| `squarefree_distribution` | Under `Conditions` the laws converge weakly as $T\to\infty$ through the reals. The square function is integrable for the limit and has integral $S$. |
| `squarefree_support` | Under `Conditions` every such weak limit satisfies equation (12) for each sign. |
| `squarefree_corollary` | Under `Conditions` a single probability law satisfies weak convergence, the moment assertion and both support identities. |
| `squarefree_compact_iff` | Without prior assumptions, $E(x)=O(x^{1/4})$ as real $x\to\infty$ if and only if `Conditions` holds and the laws have a weak limit with compact support. |

The support is the closed set of $x$ for which **every open neighborhood has positive measure**. Equation (12) reads
$$
 \sup_{x\in\operatorname{supp}\nu}\tau x
   = \limsup_{t\to\infty}\tau h(t)
 \qquad (\tau=1,-1).
$$
The equality is in `EReal`. The sign $1$ identifies the upper extremity with the pointwise upper limit, possibly $+\infty$. The sign $-1$ identifies the lower extremity with the pointwise lower limit, possibly $-\infty$, after negating both sides. The result leaves compactness, the joint truth of the three conditions and the pointwise order in [Erdős 969](https://www.erdosproblems.com/969) undecided.

## Proof and provenance

The first 6,612 lines of `Solution.lean` reproduce the proof from commit `5d3d19ca6cbca4ba0c187298d763b60fd4e98d0a`, registered as [PALOMAR-2026-12-20-000039 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000039&version=1). The extension starts at line 6,613. All prior results used here are proved within the solution.

- `squarefree_residual` gives equation (11) for arbitrary finite sets of zeros. We combine polynomial approximation of bounded Lipschitz tests with Prokhorov compactness. Truncated squares and (11) exclude loss of second moment.
- For a kernel of width $e^{-T}$ the smoothed residue series has pointwise error bounded by $C\exp(9T/64-t/8)$ at all sufficiently large $T$ and all $t>0$. A finite cover of the phase orbit lets a support bound control the series at every time for each fixed $T$. Only then do we take $T=4t/5$. This argument bypasses the stronger uniform estimate (13) of the source. No frequency independence is assumed.
- A pointwise fourth-root bound gives bounded logarithmic mean squares, so `conditions_from_means` supplies the hypotheses in the forward implication. In reverse, apply the support result with both signs.

[Meng, Theorems 2 and 3](https://arxiv.org/pdf/1408.0429v2#page=3) already give the same mean-square constant $\beta_2=S$ and a limiting distribution under RH and $J_{-1}(Y)\ll_\varepsilon Y^{1+\varepsilon}$ for every $\varepsilon>0$, where $J_{-1}(Y)$ sums $|\zeta'(\rho)|^{-2}$ over $0<\Im\rho\le Y$. At $k=2$ [Lemma 5](https://arxiv.org/pdf/1408.0429v2#page=6) controls the oscillatory tail under a power bound with exponent $1\le\theta<3/2$. The present proof uses the residue square sum directly for $k=2$. We make no priority claim or claim of logical separation of these assumptions.

## Verification

The toolchain is Lean 4.35.0 with Mathlib pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. In the project directory with the pinned dependencies available, run

```bash
lake build Challenge Solution
lake env leanchecker --verbose Solution
```

The four `sorry` terms in `Challenge.lean` mark the statements to be proved. `Solution.lean` is independent of the challenge and contains no placeholders. The [Comparator configuration](comparator-distribution.json) names all four targets and permits only `propext`, `Classical.choice` and `Quot.sound`. With the Palomar comparator installed, use `lake comparator --config=comparator-distribution.json --paranoid`. To inspect dependencies with Lean, run the following declarations in a file with `lake env lean`.

```lean
import Solution
#print axioms SquarefreeMean.squarefree_distribution
#print axioms SquarefreeMean.squarefree_support
#print axioms SquarefreeMean.squarefree_corollary
#print axioms SquarefreeMean.squarefree_compact_iff
```

OpenAI Codex assisted with mathematical arguments, Lean proof, checks and English exposition. No external review of this extension is claimed.
