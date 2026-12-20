# The logarithmic distribution of the normalized squarefree counting error

**Ranbaixin**

## Abstract

We give a Lean proof of the distribution and support statements in Corollary 2 of the logarithmic mean-square criterion for squarefree numbers. Under RH, simplicity and square summability of the residues, the limiting law retains the full second moment. Its support has extremities equal to the pointwise lower and upper limits of the normalized error, allowing infinite extremities. The proof recovers pointwise bounds by combining recurrence of fixed smoothed residue sums with a contour estimate for shrinking smoothing widths. Whether the support is compact remains open in this argument.

## 1. Statement and background

For real $x\ge 1$ let $Q(x)$ count the squarefree integers in $[1,x]$, and write
$$
E(x)=Q(x)-\frac{6}{\pi^2}x,\qquad h(t)=e^{-t/4}E(e^t).
$$
Assume the Riemann hypothesis, simplicity of all nontrivial zeros of $\zeta$, and
$$
S=\sum_{\rho}|c_\rho|^2<\infty,\qquad
c_\rho=\frac{\zeta(\rho/2)}{\rho\zeta'(\rho)}.
$$
The sum runs over all nontrivial zeros $\rho$, including both signs of $\gamma=\Im\rho$. For $T>0$, write $\nu_T$ for the image under $h$ of normalized Lebesgue measure on $(0,T]$.

**Theorem.** As $T\to\infty$ through the reals, $\nu_T$ converges weakly to a probability measure $\nu$ on $\mathbb R$, and
$$
\int_{\mathbb R}x^2\,d\nu(x)=S.
$$

For each $\tau\in\{-1,1\}$ the same law satisfies
$$
\sup_{x\in\operatorname{supp}\nu}\tau x
   =\limsup_{t\to\infty}\tau h(t) \qquad\text{in }\overline{\mathbb R}.
$$
Here $x\in\operatorname{supp}\nu$ means that every open neighborhood of $x$ has positive measure. Either oriented supremum may be $+\infty$. For $\tau=-1$ the identity says $\inf\operatorname{supp}\nu=\liminf_{t\to\infty}h(t)$ after reversing signs.

**Consequence.** Without prior hypotheses, $E(x)=O(x^{1/4})$ if and only if the three conditions above hold and the limiting law has compact support.

The theorem and its consequence formalize [Ranbaixin, Corollary 2](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md). The logarithmic mean square in the source equals the second moment of $\nu_{\log X}$. Its limit alone would allow loss of second moment under weak convergence. The precise residual formula for finite trigonometric sums will exclude that possibility.

The distribution and the constant have precedents. Write $J_{-1}(Y)=\sum_{0<\gamma\le Y}|\zeta'(\rho)|^{-2}$. In [Meng, Theorems 2 and 3](https://arxiv.org/pdf/1408.0429v2#page=3), RH and the estimate $J_{-1}(Y)\ll_\varepsilon Y^{1+\varepsilon}$ for every $\varepsilon>0$ yield a mean-square asymptotic and a limiting distribution for the normalized $k$-free counting error. The constant for $k=2$ is $\beta_2=S$ since the sum over positive ordinates is doubled. [Meng's Lemma 5](https://arxiv.org/pdf/1408.0429v2#page=6) treats the oscillatory tail at $k=2$ under a power bound $J_{-1}(Y)\ll Y^\theta$ with $1\le\theta<3/2$. Here we take the square sum of the actual residues as a hypothesis at fixed $k=2$, using the preceding mean-square proof. We make no priority claim and no claim that the hypotheses are logically distinct.

## 2. Weak convergence

For a finite set $B$ of nontrivial zeros, put
$$
 P_B(t)=\sum_{\rho\in B} c_\rho e^{i\gamma t/2},\qquad
 S_B=\sum_{\rho\in B}|c_\rho|^2.
$$
The source truncates at $|\gamma|\le Y$. We use the extension of [equation (11) of the source](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md) to any fixed finite set $B$, proved in the included Lean development as `SquarefreeMean.squarefree_residual`. In the notation $M_T(g)=T^{-1}\int_0^T g(t)\,dt$, it reads
$$
 \lim_{T\to\infty}M_T(|h-P_B|^2)=S-S_B.\tag{1}
$$
No symmetry of $B$ is required. The real part $p_B=\Re P_B$ satisfies $|h-p_B|\le |h-P_B|$.

Each complex exponential has a mean, equal to zero at nonzero frequency and one at zero. A real polynomial in $p_B$ is a finite complex exponential sum, since conjugation changes the sign of the frequency. Thus $M_T(q(p_B))$ converges for every real polynomial $q$. This argument permits arbitrary rational relations among the frequencies.

Take a bounded Lipschitz function $f$ of Lipschitz constant $L$ and fix $\delta>0$. By (1) choose $B$ so that $M_T(|h-P_B|^2)<\delta^2$ for all sufficiently large $T$. On the interval $[-R,R]$ with $R=\sum_{\rho\in B}|c_\rho|$, Weierstrass approximation supplies a polynomial $q$ within $\delta$ of $f$. Since $|p_B|\le R$, Cauchy–Schwarz gives
$$
 |M_T(f(h))-M_T(q(p_B))|\le L\sqrt{M_T(|h-P_B|^2)}+\delta\le (L+1)\delta.
$$
It follows that $M_T(f(h))$ is Cauchy.

Taking $B=\varnothing$ in (1) gives $M_T(h^2)\to S$. The laws for all sufficiently large $T$ therefore have second moments bounded by $S+1$. The mass outside $[-r,r]$ is at most $(S+1)/r^2$, so Prokhorov's theorem provides a weakly convergent subsequence along integer lengths. Denote its limit by $\nu$. All the bounded Lipschitz averages are Cauchy along the full real parameter, so they converge to the integrals against $\nu$. The bounded Lipschitz criterion gives weak convergence of $\nu_T$.

## 3. The second moment

For positive integers $n$ put $g_n(x)=\min(x^2,n)$. Weak convergence gives $\int g_n\,d\nu\le S$. Given $B$, take $n\ge 4R^2$, with $R$ as above. At every time $t$,
$$
0\le h(t)^2-g_n(h(t))\le 4|h(t)-P_B(t)|^2.
$$
Indeed, when the left side is positive, $|h(t)|>2R$ and $|h(t)-P_B(t)|\ge |h(t)|/2$. Taking means and then limits gives
$$
0\le S-\int g_n\,d\nu\le4(S-S_B).
$$
Because $S_B$ tends to $S$ over finite sets ordered by inclusion, $\int g_n\,d\nu\to S$. Monotone convergence, first for nonnegative extended integrals, proves both integrability and the asserted identity.

## 4. A pointwise estimate for smoothed sums

A mean-square approximation permits large exceptional values on very short intervals. To handle the support we first approximate a forward average of $h$ pointwise. We use the kernel, inversion and contour lemmas proved in the [preceding formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000039&version=1), included in full here.

Write $T$ for a logarithmic smoothing parameter, keeping $U$ for the length of a time average. Take the atomless probability measure $\mu$ on $[0,1]$ given by `kernel_exists` and put
$$
H_T(t)=\int h(t+ve^{-T})\,d\mu(v),\qquad
W_T(s)=\int e^{(s-1/4)ve^{-T}}\,d\mu(v).
$$
In the strip $1/8\le\Re s\le5/4$ the kernel satisfies
$$
 |W_T(s)|(1+|\Im s|)^n\ll_n e^{nT}\qquad(T\ge1,\ n=0,1,\dots).
$$
The Lean variable is $z=(s-1/4)/(2\pi)$, so changing the height in this estimate only changes the constants.

For sufficiently large $T$ set
$$
 b_\rho(T)=c_\rho W_T(\rho/2),\qquad
 P_T^*(t)=\sum_\rho b_\rho(T)e^{i\gamma t/2}.
$$
The series is absolutely and uniformly convergent in $t$ for each such $T$. Indeed the bound at $n=1$ and the summability of $|2-\rho|^{-2}$ from `summable_zero_weight` give square summability of $W_T(\rho/2)$. Now use Cauchy–Schwarz.

We claim that for all sufficiently large $T$ and all $t>0$,
$$
 |H_T(t)-P_T^*(t)|\le C\exp(9T/64-t/8). \tag{2}
$$
Here $C$ is independent of $T$ and $t$. To see this, write
$$
 F(s)=\frac{\zeta(s)}{s\zeta(2s)}-\frac{\zeta(2)^{-1}}{s-1},
$$
with removable values filled in. By smoothed inversion, $H_T(t)$ is the integral of $e^{(s-1/4)t}F(s)W_T(s)$ on $\Re s=5/4$, with measure $ds/(2\pi i)$. Shift to $\Re s=1/8$. The heights given by `selected_heights` ensure polynomial growth of the quotient along both horizontal segments. Rapid decay of $W_T$ makes those integrals tend to zero for each fixed $T,t$. The only possible poles in the strip are at $\rho/2$. By simplicity, their contributions sum to $P_T^*(t)$, with a zero contribution whenever $W_T(\rho/2)=0$. The line shift uses `shift_across_poles`, with absolute summability as verified above.

For the left integral we sharpen the exponent used for the mean square. Put $s=1/8+iy$ and $Y=1+|y|$. On the reflected lines at real parts $7/8$ and $3/4$, the bounds on $\zeta$ and $1/\zeta$ from `subpower` apply with exponent $1/256$. The functional equation and `gammaR_bounds` thus give
$$
 \left|\frac{\zeta(s)}{\zeta(2s)}\right|
   \ll Y^{3/8-1/4+2/256}=Y^{17/128},
 \qquad |F(s)|\ll Y^{-111/128}.
$$
The kernel bounds at $n=0,1$ give $|W_T(s)|\ll e^{9T/64}Y^{-9/64}$ by splitting at $Y=e^T$. The left integrand is bounded by a constant times $\exp(9T/64-t/8)Y^{-129/128}$. This majorant is integrable in $y$, proving (2).

The elementary estimate $0\le Q(b)-Q(a)\le b-a+1$ for $b\ge a\ge1$ gives a second bound. For $0\le w\le e^{-T}\le1$ one has $e^{t+w}-e^t\le e^{t+1}w$. Comparing the two normalizing factors and using $|E(e^t)|\le(1+6/\pi^2)e^t$ gives
$$
 |H_T(t)-h(t)|
 \le 2(1+6/\pi^2)e\,\exp(3t/4-T)+e^{-t/4}. \tag{3}
$$
For fixed $T$, (2) tends to zero as $t\to\infty$. For $T=4t/5$, the two variable exponents in (2) and (3) are $-t/80$ and $-t/20$. In particular,
$$
 h(t)-P_{4t/5}^*(t)\longrightarrow0. \tag{4}
$$
These two uses of (2) suffice. The stronger error $O(e^{-t/4})$ uniform in the smoothing scale in equation (13) of the source is outside the formalized claims.

## 5. Recovering pointwise bounds from support

Fix $\tau\in\{-1,1\}$. If $\tau h(t)\le A$ for all $t\ge M$ with $M\ge0$, the open set $\{x:A<\tau x\}$ has $\nu_U$-mass at most $M/U$. The open-set bound for weak convergence gives it zero $\nu$-mass. Hence $\tau x\le A$ throughout the support.

For the converse, assume $\tau x\le A$ on the support for some real $A$. Let $e_A(x)=\max(\tau x-A,0)$. The support has full measure, so $e_A=0$ almost everywhere for $\nu$. With $D=\tau^2+|A|$ one has
$$
 e_A(x)\le\min(e_A(x),D+n)+x^2-g_n(x)
$$
because $e_A(x)\le D+x^2$. Weak convergence for the bounded continuous functions on the right and the moment results in §§2–3 yield
$$
 0\le\limsup_{U\to\infty} M_U(e_A\circ h)
 \le S-\int g_n\,d\nu\longrightarrow0
 \qquad(n\to\infty).
$$

Keep $T$ sufficiently large and **fixed**. For $d\ge0$ define
$$
 q_d(u)=\int e_A(h(u+d+ve^{-T}))\,d\mu(v).
$$
This is nonnegative and at least $\tau H_T(u+d)-A$. By translation and Fubini, for $U\ge d+e^{-T}$ we have
$$
 M_U(q_d)\le 2M_{2U}(e_A\circ h).
$$
Thus each fixed translate has mean tending to zero.

We next prove $\tau\Re P_T^*(u_0)\le A$ at every real $u_0$. Write $b_\rho=b_\rho(T)$ and consider the orbit
$$
 p(u)=(e^{i\gamma u/2})_\rho
$$
in the compact product of closed complex unit disks. For fixed $p$ the function
$$
 D_b(p,q)=\sum_\rho |b_\rho|\,|p_\rho-q_\rho|
$$
is continuous in $q$ by uniform convergence. Given $\epsilon>0$, the open sets $D_b(p(s),q)<\epsilon$ with real $s$ cover the orbit closure by density and symmetry. Compactness gives a finite set $F$ of such times. For each real $r$ there is therefore some $s\in F$ with
$$
 |P_T^*(s+a)-P_T^*(r+a)|<\epsilon
 \qquad\text{for every }a\in\mathbb R,
$$
since translation multiplies each phase by a unit complex number.

Choose $K$ at least every element of $F$ and $M\ge0$ so that the error in (2) is at most $\epsilon$ for $t\ge M$. For each $u\ge0$, apply the finite cover at $r=u+M+K-u_0$ and take $a=u_0-s$. Then $r+a=u+d_s$ with $d_s=M+K-s\ge M$. It follows that
$$
 \tau\Re P_T^*(u_0)-A-2\epsilon
 \le q_{d_s}(u)\le\sum_{s'\in F}q_{d_{s'}}(u).
$$
The rightmost sum has mean tending to zero. Letting $\epsilon$ decrease to zero proves the claimed inequality. The finite cover may depend on $T$. Its role ends once the bound $\tau\Re P_T^*(u_0)\le A$ holds for all $u_0$ at each sufficiently large $T$.

Now take $T=4t/5$ and $u_0=t$. By (4), every $B>A$ eventually bounds $\tau h(t)$ from above. The two implications just proved establish the endpoint identity by inserting finite real levels between any two distinct extended reals. This works also when the oriented supremum is infinite.

## 6. Compact support

If $E(x)=O(x^{1/4})$ then $h$ is bounded eventually and is bounded on every finite positive time interval by the elementary counting bound. The logarithmic mean squares are consequently bounded. The necessity part of Theorem 1 of the source, formalized in `conditions_from_means`, gives the three conditions. Weak convergence follows from §2. Applying the first implication of §5 to both signs places the closed support in a bounded interval.

Conversely, under the three conditions a compactly supported limiting law gives finite upper and lower bounds for its support. The second implication of §5, applied with both signs, gives eventual boundedness of $h$. Substitution of $t=\log x$ gives the pointwise bound. This proves the equivalence. The argument leaves both the three conditions and compactness undecided. It does not determine the pointwise order in [Erdős Problem 969](https://www.erdosproblems.com/969).

## References and formalization

- X. Meng, [The distribution of $k$-free numbers and the derivative of the Riemann zeta-function](https://doi.org/10.1017/S0305004116000554), *Mathematical Proceedings of the Cambridge Philosophical Society* **162** (2017), 293–317. Numbering follows [arXiv 1408.0429v2](https://arxiv.org/abs/1408.0429v2).
- Ranbaixin, [A logarithmic mean-square criterion for the squarefree counting error](https://github.com/Ranbaixin/squarefree-mean-square/blob/5fb2a0d268d612d82be72c56f15b7ddbf38e6c06/PAPER.md), Theorem 1 and Corollary 2. The [earlier Lean proof](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000039&version=1) is included through its original last line. The extension proves `SquarefreeMean.squarefree_distribution`, `SquarefreeMean.squarefree_support`, `SquarefreeMean.squarefree_corollary` and `SquarefreeMean.squarefree_compact_iff`.

OpenAI Codex assisted with the mathematical arguments, Lean proof and English exposition.
