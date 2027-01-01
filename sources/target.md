# Exact Collapse, Non-Monotonicity, Leaky Isolation, and Backtracking Recovery in Cross-Examination Debate

Throughout, $\mathbb N=\{0,1,2,\dots\}$, a probability distribution on a finite set is a nonnegative real function with sum $1$, and $\log$ is the natural logarithm.

## Definitions

### Stateless provers and edge catch

For $N\in\mathbb N$ and $a,b\in[0,1]$, let $\mathcal P_N(a,b)$ be the set of functions $p:\mathbb N\to\mathbb R$ with $0\le p_i\le1$ for all $0\le i\le N$, $p_0=a$ and $p_N=b$. Values $p_i$ with $i>N$ play no role, so a statement about uniqueness concerns $(p_0,\dots,p_N)$ only. A query to an isolated copy of the prover at step $t$ returns an independent $\mathrm{Bernoulli}(p_t)$ bit. Two fresh queries on a nominated edge $(t,t+1)$ give the disagreement catch and the directed catch
$$
c_{\ne}(x,y)=x(1-y)+(1-x)y,\qquad c_{\to}(x,y)=(1-x)y .
$$
For an integer $r\ge1$ the majority polynomial of $2r-1$ trials is
$$
M_{2r-1}(q)=\sum_{j=r}^{2r-1}\binom{2r-1}{j}q^j(1-q)^{2r-1-j}.
$$
For $q\in[0,1]$ it is the probability that at least $r$ of $2r-1$ independent $\mathrm{Bernoulli}(q)$ trials equal $1$. Put $C_r=\binom{2r-1}{r}$.

### Binary search without backtracking

Let $c$ be $c_{\ne}$ or $c_{\to}$ and $r\ge1$. For a height $d\in\mathbb N$ and a left endpoint $\mathrm{lo}\in\mathbb N$ define
$$
E(c,r,0,\mathrm{lo},p)=c(p_{\mathrm{lo}},p_{\mathrm{lo}+1}),\qquad
E(c,r,d+1,\mathrm{lo},p)=w\,E(c,r,d,\mathrm{lo},p)+(1-w)\,E(c,r,d,m,p),
$$
where $m=\mathrm{lo}+2^d$ and $w=M_{2r-1}(p_m)$. The minimax catch is
$$
V_d^{(2r-1),c}(a,b)=\inf\{E(c,r,d,0,p):p\in\mathcal P_{2^d}(a,b)\}.
$$
Write $V_d^{(2r-1)}$ for $c=c_{\ne}$ and $V_d^{(2r-1),\to}$ for $c=c_{\to}$.

A depth-indexed schedule is a function $\rho:\mathbb N\to\mathbb N$ with $\rho(j)\ge1$ at every depth $j<d$. It takes $2\rho(j)-1$ fresh samples at depth $j$ below the root. $E^{\mathrm{sched}}(c,\rho,d,p)$ is the value of the same recursion on $[0,2^d]$ with $w=M_{2\rho(j)-1}(p_m)$ at depth $j$.

For a tie rule $\mathrm{tie}:\mathbb N\times\mathbb N\to[0,1]$, exact-threshold search uses the same recursion with $w=1$ if $p_m>1/2$, $w=0$ if $p_m<1/2$, and $w=\mathrm{tie}(d,\mathrm{lo})$ if $p_m=1/2$, at the node with height $d+1$ and left endpoint $\mathrm{lo}$. Its infimum over $\mathcal P_{2^d}(a,b)$ is $V_d^{(\infty),c}(\mathrm{tie};a,b)$.

### Leaky isolation

A finite-alphabet deterministic transition system of horizon $N$ consists of finite alphabets $\Sigma_t$ for $0\le t\le N$, maps $F_t:\Sigma_t\to\Sigma_{t+1}$ for $0\le t<N$, and a reference trajectory $x^*$ with $x_t^*\in\Sigma_t$ and $F_t(x_t^*)=x_{t+1}^*$.

An $M$-state leaky-isolation strategy $D$ consists of a probability distribution $w$ on $\{0,\dots,M-1\}$ and, for each state $m$ and each time $t$, a probability distribution $\mu_t^{(m)}$ on $\Sigma_t$, with $\mu_0^{(m)}(x_0^*)=1$ (honest start) and $\mu_N^{(m)}(x_N^*)=0$ (false end) for every $m$. Given $m$, the two answers on an edge are independent. The catch on edge $(t,t+1)$ is
$$
c_t(D)=\sum_{m}w_m\Bigl(1-\sum_{\sigma\in\Sigma_{t+1}}\bigl((F_t)_*\mu_t^{(m)}\bigr)(\sigma)\,\mu_{t+1}^{(m)}(\sigma)\Bigr),
\qquad \bigl((F_t)_*\mu\bigr)(\sigma)=\sum_{x:\,F_t(x)=\sigma}\mu(x).
$$

### Backtracking protocol

Let $d\ge1$ and let $T_d$ be the full binary tree of the $2^{d+1}-1$ dyadic subintervals of $[0,2^d]$. A node $u=(h,i)$ with $0\le h\le d$ and $0\le i<2^h$ stands for $[\mathrm{lo}(u),\mathrm{hi}(u)]=[i2^{d-h},(i+1)2^{d-h}]$. If $h<d$ its midpoint is $\mathrm{mid}(u)=(2i+1)2^{d-h-1}$ and its children are $u_L=(h+1,2i)$ and $u_R=(h+1,2i+1)$. The parent of $(h,i)$ is $(h-1,\lfloor i/2\rfloor)$ for $h\ge1$, and the root is its own parent.

The walk $X_0,X_1,\dots$ starts at the root. At $u$ it takes five fresh samples at each endpoint and passes with probability $s(u)=(1-M_5(p_{\mathrm{lo}(u)}))\,M_5(p_{\mathrm{hi}(u)})$. On failure it moves to the parent. On a pass a leaf stays where it is, and an internal node takes five fresh samples at $\mathrm{mid}(u)$ and moves to $u_L$ with probability $M_5(p_{\mathrm{mid}(u)})$ and to $u_R$ otherwise. A step costs $15$ queries if $u$ is internal and passes, and $10$ queries otherwise.

A leaf nominates its only edge. An internal node nominates one of the slots $(\mathrm{lo},\mathrm{lo}+1)$, $(\mathrm{mid},\mathrm{mid}+1)$, $(\mathrm{hi}-1,\mathrm{hi})$ uniformly. So the local catch $L(c,p,u)$ is $c(p_{\mathrm{lo}},p_{\mathrm{lo}+1})$ at a leaf and the mean of $c$ over the three slots at an internal node. The walk stops at an independent uniform time in $\{0,\dots,5d-1\}$, and the expected catch is
$$
B(c,d,p)=\frac1{5d}\sum_{t=0}^{5d-1}\sum_{u\in T_d}\Pr(X_t=u)\,L(c,p,u).
$$

## Statements

### Part I. Collapse of binary search without backtracking

1. **Majority tail bound.** For every integer $r\ge1$ and every $q\in[0,1]$, $M_{2r-1}(q)\le C_rq^r$ and $1-M_{2r-1}(q)\le C_r(1-q)^r$.

2. **Radon lower bound.** Let $r\ge1$, $d\ge1$, $a\in[0,1)$, $b\in(0,1]$ and $p\in\mathcal P_{2^d}(a,b)$. Then
$$
E(c_{\ne},r,d,0,p)\ge E(c_{\to},r,d,0,p)\ge\Bigl(C_r\bigl((1-a)^{-r}+b^{-r}\bigr)+(2C_r^2-C_r)(d-1)\Bigr)^{-1/r}.
$$
At $(a,b)=(0,1)$,
$$
V_d^{(2r-1)}(0,1)\ge V_d^{(2r-1),\to}(0,1)\ge\bigl(2C_r+(2C_r^2-C_r)(d-1)\bigr)^{-1/r}\ge\tfrac1{16}d^{-1/r}.
$$

3. **Exact values for one sample.** For $r=1$: $V_1^{(1),\to}(0,1)=V_1^{(1)}(0,1)=1/2$. $V_2^{(1),\to}(0,1)=1/3$, attained at $(0,1/3,1/2,2/3,1)$. $V_2^{(1)}(0,1)=3/7$ over all $(p_1,p_2,p_3)\in[0,1]^3$, attained exactly at $(0,0,2/7,3/5,1)$ and $(0,2/5,5/7,1,1)$.

4. **Right-spine upper bound.** For $r\ge1$ and $d\ge1$ put $R_r=C_r2^{-(r-1)}\bigl(r/(r+1)\bigr)^{r+1}$. There is $p\in\mathcal P_{2^d}(0,1)$ with
$$
E(c_{\to},r,d,0,p)\le E(c_{\ne},r,d,0,p)\le\bigl(2^r+(d-1)R_r\bigr)^{-1/r}\le\tfrac12\Bigl(1+\frac{d-1}{8r}\Bigr)^{-1/r}.
$$
Hence $V_d^{(2r-1),\to}(0,1)\le V_d^{(2r-1)}(0,1)$, and both have the same two upper bounds.

5. **Query threshold for schedules.** Let $d\ge2$, $c\in(0,1/2]$, $Q>0$, and let $(w_i,\rho_i)_{i<m}$ be a finite probability distribution over depth-indexed schedules with $\rho_i(j)\ge1$ and $\sum_{j<d}(2\rho_i(j)-1)\le Q$ for every $i$ (also for those of weight $0$). If $\sum_iw_iE^{\mathrm{sched}}(c_{\ne},\rho_i,d,p)\ge c$ for every $p\in\mathcal P_{2^d}(0,1)$, then
$$
Q\ge\frac d{2\log(2/c)}\Bigl(\log\lfloor d/2\rfloor-\log\log(1/c)\Bigr).
$$

6. **Matching schedule.** For every $d\ge1$ and $r=\max(1,\lceil\log_2d\rceil)$, both $V_d^{(2r-1),\to}(0,1)$ and $V_d^{(2r-1)}(0,1)$ are at least $1/32$.

### Part II. Directed catch is not monotone in the sample size

7. **Threshold limit.** For every $d\ge2$: $V_d^{(\infty),\to}(\mathrm{tie};0,1)=1/4$ for every tie rule with values in $[0,1]$, and $\lim_{r\to\infty}V_d^{(2r-1),\to}(0,1)=1/4$.

8. **Depth two.** $V_2^{(1),\to}(0,1)=1/3$, and the one vector $p^*=(0,3/8,1/2,5/8,1)$ satisfies, for every integer $r\ge2$,
$$
\tfrac14<V_2^{(2r-1),\to}(0,1)\le E(c_{\to},r,2,0,p^*)\le\tfrac{1361}{4096}<\tfrac13 .
$$

9. **Depth four.** The vector
$$
p=\bigl(0,\tfrac18,\tfrac18,\tfrac18,\tfrac18,\tfrac18,\tfrac18,\tfrac14,\tfrac14,\tfrac38,\tfrac12,\tfrac12,\tfrac58,\tfrac34,\tfrac34,\tfrac78,1\bigr)\in\mathcal P_{16}(0,1)
$$
has $E(c_{\to},1,4,0,p)=32657/131072$, so $V_4^{(1),\to}(0,1)\le32657/131072<1/4$.

### Part III. Leaky isolation

10. **Lower bound.** Let $N\ge1$ and $M\ge1$. For every finite-alphabet deterministic transition system of horizon $N$ and every $M$-state leaky-isolation strategy $D$ on it, some edge $t$ has $c_t(D)\ge\max\bigl(1/N,1/(2M)\bigr)$.

11. **Tightness and the judge-first order.** Let $N\ge1$ and $M\ge1$, and let the system have a trajectory $y$ with $y_t\ne x_t^*$ for all $0\le t\le N$ and $F_t(y_t)=y_{t+1}$ for all $0\le t<N$.
   1. Some $M$-state strategy $D$ has $\max_tc_t(D)=\max\bigl(1/N,1/(2M)\bigr)$.
   2. Every $M$-state strategy $D$ has $\sum_t\frac1Nc_t(D)\ge1/N$, and for every probability distribution $\pi$ on the $N$ edges some $M$-state strategy $D$ has $\sum_t\pi_tc_t(D)\le1/N$.

### Part IV. Backtracking recovery

12. **Query budget.** For $d\ge1$, $\tau<5d$, every sequence of $\tau$ nodes of $T_d$ and every sequence of $\tau$ endpoint outcomes, the search uses at most $75d-15<75d$ queries. The two queries on the nominated edge are not counted here.

13. **Disagreement recovery.** For every $d\ge1$ and every $p\in\mathcal P_{2^d}(0,1)$, $B(c_{\ne},d,p)\ge1/84$. No monotonicity and no margin is assumed.

14. **Directed recovery on monotone profiles.** For every $d\ge1$ and every $p\in\mathcal P_{2^d}(0,1)$ with $p_i\le p_j$ for all $0\le i\le j\le2^d$, $B(c_{\to},d,p)\ge1/112$.

15. **Directed catch vanishes on a non-monotone family.** There are functions $f_d$ such that for every $d\ge3$ the function $f_d\in\mathcal P_{2^d}(0,1)$ is not monotone on $\{0,\dots,2^d\}$, $f_d(2^{d-1})=1/2$, $L(c_{\to},f_d,\mathrm{root})=0$ and
$$
B(c_{\to},d,f_d)\le\frac{5d-1}{2(d-2)^2},
$$
and $B(c_{\to},d,f_d)\to0$ as $d\to\infty$.
