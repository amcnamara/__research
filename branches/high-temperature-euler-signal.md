# An exact SAT term in a high-temperature partition function

## HT-CYCLE

Let a 3-CNF have $n$ Boolean variables, $`m\ge3`$ clauses and $N$ satisfying assignments. For smaller inputs one can append always-true factors. Let $`C_i(x)\in\{0,1\}`$ indicate satisfaction of the individual clauses. Introduce a three-state spin $`u_i\in\mathbb F_3`$ per clause around a cycle, and set $`d=(1,0,\ldots,0)\in\mathbb F_3^m`$. Use a fixed pair of positive weights, 341 and 342. Put $A=341$, $W=3A+1=1024$, and

```math
 Y_i=u_i-C_i(x)u_{i+1},\qquad I_i=\mathbf1_{Y_i=d_i},\qquad T_i=A+I_i.
```

Indices are cyclic. Each table has at most three binary arguments and two ternary arguments, so the construction has linear size. Its ordinary integer partition function satisfies

```math
 Z=\sum_{x,u}\prod_i T_i= B-N,\qquad B=2^n W^m.
```

**Proof.** Fix $x$. A false clause at $i$ fixes $`u_i=Y_i`$. The recurrence $`u_j=Y_j+C_j u_{j+1}`$ then reconstructs the entire cycle backwards for every $Y$. If all clauses are true, the image is the hyperplane $`\sum_iY_i=0`$, with precisely three preimages per point. For every proper subset of coordinates $S$, either distribution has $`3^{m-|S|}`$ preimages at each prescribed $`Y_S`$. Consequently the sums of every proper product of the $`I_i`$ agree in both cases. At the full product the unconstrained image has a single preimage of $d$, and the hyperplane has none. Expansion of $`\prod_i(A+I_i)`$ gives the claimed conditional values $W^m$ and $W^m-1$. Summing over $x$ proves the identity.

This also works with binary cyclic spins and the same nonzero demand sum. In the binary version $W=2A+1$ is odd. Three spin states let the same two consecutive positive weights realize a power-of-two baseline and unit signal.

## HT-PROPER

Under the independent uniform *reference* spin law, every proper subvector $`I_S`$, even conditional on any individual original word $x$, consists of independent Bernoulli$`(1/3)`$ variables. This gives all mixed powers, functions and cumulants of that subvector. Arbitrary pins, isolation weights, or probability distributions on the original words preserve this law. A decision oracle receiving just these proper joint factor-output laws, even with conditional access for all $x$, has identical input on a unique-solution formula and an unsatisfiable formula of the same dimensions. For example use unit clauses $`x_i,x_i`$ in the first formula and change one repeated occurrence to its negation in the second. Every factor incidence can thus also agree. The local clause tables themselves remain different. Gibbs marginals after tilting by the product of **all** factors are a different data source.

There is an exact decision test if the supplied local law instead comes from the full Gibbs distribution. For any single factor let $`p=\Pr_{\mathrm{Gibbs}}[I_i=1]`$ and $`p_0=(A+1)/W`$. Its weighted numerator is $(A+1)(B/W-N)$ by expanding $`I_i\prod_{j\ne i}(A+I_j)`$ with exactly the same one full-support defect. Hence

```math
 p=\frac{(A+1)(B/W-N)}{B-N},\qquad
 p_0-p=\frac{(A+1)(1-1/W)N}{B-N}.
```

Thus one exact, one-factor Gibbs marginal comparison $`p\lt p_0`$ decides SAT. Its unique-witness gap is $`\Theta(A/B)`$. Even a single exact comparison already incorporates all global interactions. In the narrower black-box model giving only independent samples from that one indicator and fixed $n,m$, distinguishing a unique-witness formula from an unsatisfiable one with advantage $1/6$ needs $`\Omega((B/A)^2)`$ draws. For Bernoulli means $`p,p_0`$ bounded away from zero and one, the divergence is at most $`(p-p_0)^2/[p_0(1-p_0)]`$ by $`\log t\le t-1`$. Divergence adds over independent samples and Pinsker's inequality bounds their total variation. This bound concerns sampling a single output with the formula hidden. A method reading the factor syntax has additional information.

The centered interpolation

```math
 T_i(z_i)=W/3+z_i(I_i-1/3)
```

has $`T_i(1)=T_i`$. Multiaffinity and the preceding marginal identity give exactly

```math
 Z(z_1,\ldots,z_m)=B-N\prod_i z_i.
```

Indeed all nonconstant proper coefficients vanish and the full coefficient is fixed by evaluation at $`z_i=1`$. Every restriction that sets one $`z_i=0`$ equals $B$, even at arbitrary other activities. The open polydisk $`\lvert z_i\rvert\lt W`$ is zero-free for every formula, since $`N\le2^n`$. For any nonnegative external weight $h(x)$, the same proof replaces $B$ by $`W^m\sum_x h(x)`$ and $N$ by $`\sum_{x:F(x)}h(x)`$. One can also delete or prescribe original bits before the compilation.

Fixed $x$ admits linear-time spin elimination by the displayed recurrence and a scan for a false clause. The positive tables of this construction need not commute. A companion construction exhibits the same aggregation cost even with commuting three-state transfer matrices. Put $v=(1,-1,0)^t$, $w=(1,0,-1)^t$, $Q=vw^t$, and let $J$ be the all-ones matrix. Then $Q^2=Q$, $JQ=QJ=0$, $J^2=3J$ and $`\mathop{\mathrm{tr}}\nolimits Q=1`$. For every fixed $x$, all $`AJ+C_i(x)Q`$ commute and their product has trace $`(3A)^m+\prod_i C_i(x)`$. The sum over the shared $x$ still contains the original count. The companion costs three consecutive weights and provides the commuting assertion separately.

## HT-PRECISION

* **One binary digit.** The low bit of the three-state $Z$ equals the parity of $N$. This parity problem on the compiled positive tables is $`\oplus\mathrm P`$-complete. Membership follows by guessing a spin assignment and one integer below its positive integer product, using a unique binary encoding for each choice. The reduction preserves parity exactly. With randomized isolation and witness verification, a deterministic polynomial parity oracle on these instances gives an RP algorithm for SAT. One can hash the witness bits and parsimoniously convert the hash to bounded-fanin 3-CNF before compiling. Repeat polynomially and self-reduce the isolated instance by parity queries, checking each candidate against the input. [Valiant and Vazirani](https://ics.uci.edu/~vazirani/ValVaz.pdf)
* **Full residue.** In $`\mathbb Z/2^{n+1}\mathbb Z`$ one gets $`N=(-Z)\bmod 2^{n+1}`$ as its unique representative in $`[0,2^n]`$. Exact integer $Z$, or its residue to this precision, computes $`\#\mathrm{SAT}`$ in one call. Each residue has the stated number of bits, and the coefficient ring contains zero divisors. Arithmetic on one residue costs polynomial time in its bit length, while the explicit algorithm after spin elimination still sums $2^n$ conditional terms. Integer $Z$ has at most $n+10m+1$ bits, so output size does not explain the reduction. Dividing by $B$ inside $`\mathbb Q_2`$ reduces absolute 2-adic precision by $n+10m$ digits. With all $`z_i\in2^s\mathbb Z_2`$, the centered correction vanishes modulo $`2^{sm}`$ even when $N=1$. The true weights use $`z_i=1`$.
* **Decision valuation.** For $`N>0`$, $`v_2(Z)=v_2(N)\le n`$, whereas for $N=0$ it is $n+10m$. Pad with true factors to achieve $`m\ge n`$. Deterministically approximating $`v_2(Z)/(n+10m)`$ to additive $1/4$ on this compiled family is polynomial-time equivalent to deciding SAT. In one direction compare to $1/2$. In the other, a SAT decider returns enough information to output 0 on a yes-instance and 1 on a no-instance. This converse uses the supplied compilation syntax. The original clauses can also be recovered from local tables with the fixed orientation and cyclic spin positions.
* **Real free energy.** Put $`g=\log(Z/B)=\log(1-N/B)`$. Separating $g=0$ from $`g\le-1/B`$ decides SAT. Deterministic additive error at most $1/(4B)$ in $g$ actually recovers $N$ by rounding $`B(1-\exp(g))`$, using a further constant number of guard bits. The mean-value bound for an input error $`\eta`$ is at most $`B e^{|\eta|}|\eta|`$. This requires $n+10m+O(1)$ fractional bits. The baseline logarithm and scalar exponential at this precision have polynomial bit cost. A polynomial-time estimate in the input length and the **number of accuracy bits** would therefore imply $`\mathrm{FP}=\#\mathrm P`$ in the usual counting-function sense. The same accuracy in the normalized per-variable free energy costs another logarithmic number of bits if reported per site.

## HT-LOCAL-COST

There is a parsimonious bounded-degree compiler for arbitrary 3-CNF. Give each literal occurrence its own variable. For each original variable with at least two occurrences add the cyclic implications $`x_j\Rightarrow x_{j+1}`$. This forces all copies equal and gives one extension for each original assignment. Keep variables without occurrences as free bits. Each variable in the result belongs to at most three clauses, and each spin belongs to two factors. The total size remains linear in the input representation (including any declared free variables).

For the compiled Gibbs distribution let $r=(A+1)/A$. Changing one neighboring argument of one positive factor changes each unnormalized conditional entry by a ratio in $`[1/r,r]`$, hence changes each normalized ratio by at most $r^2$ and the conditional total variation by at most $r^2-1$. A hybrid over all shared factors bounds the site influence row sum by $`12(r^2-1)<0.071`$. This follows because a site appears in at most three factors of arity at most five. It also holds under boundary pinning. Thus the elementary Dobrushin geometric-decay bound with that fixed constant applies. A distance-$`t`$ truncation with the ordinary bound $`O(\rho^t/(1-\rho))`$, $`\rho=12(r^2-1)`$, has certified radius $`O(\log(1/\epsilon))`$. At $`\epsilon=1/(4B)`$ this budget is linear in $n+m$. On a bounded-degree graph enumerating branches in a depth-$`t`$ recursion can cost $`\Delta^{O(t)}`$. An estimate for a single Gibbs marginal still has to be assembled into a partition estimate, for example by telescoping polynomially many pinned marginals. These costs concern the available approximation guarantee, not an unconditional lower bound on all methods. [Rebeschini and van Handel, comparison theorems for Gibbs measures](https://arxiv.org/abs/1308.4117)

For the common activity $z$, the Taylor expansion is

```math
 \log(Z(z)/B)=-\sum_{j\ge1}\frac1j(N/B)^j z^{mj}.
```

On a unique-witness input, every truncation of order less than $m$ has error strictly greater than $1/B$ at $z=1$. Thus polynomial accuracy in the *bit* parameter cannot follow from using only logarithmically many degrees at this precision. The first nonconstant coefficient, at order $m$, gives the full count exactly. Generic zero-free Taylor approximation needs $`O(\log(m/\epsilon))`$ coefficients for a fixed zero-free margin. Patel and Regts' Theorem 3.1 and Remark 3.2 for their bounded induced graph counting polynomial class give polynomial time in $`V/\epsilon`$, via connected-subgraph enumeration to this order. Substitution of our accuracy makes the quoted bound exponential. This comparison uses their method and its stated running time for the polynomial class they define. [Patel and Regts](https://arxiv.org/pdf/1607.01167)

The raw factor-overlap graph can actually have exponentially many relevant *enumeration candidates*. For $m=2h$, order the factors $`B_1,\ldots,B_h,L_1,\ldots,L_h`$ on the spin cycle. Use one private bit $`x_i`$ in both clauses $`B_i,L_i`$, with any choices of signs. The backbone $`B_1,\ldots,B_h`$ is connected, and $`L_i`$ is adjacent to $`B_i`$. There are at least $`\binom{h}{\lfloor h/2\rfloor}`$ connected subsets of size $`h+\lfloor h/2\rfloor\lt m`$. A procedure enumerating all connected subsets to order $m$ therefore takes exponential time on actual constant-degree instances, although every proper Taylor coefficient vanishes. The comparison leaves open faster global processing of the supplied syntax. The model identifies the remaining aggregation operation. Computing the first nonzero possible coefficient is already parsimoniously equivalent, up to its known scale and sign, to aggregating all satisfying assignments.


## HT-QUERY

The same three-state lift admits a sharp accuracy versus query-count tradeoff. This model tests whether changing positive edge weights, query activities, or isolation distributions can amplify the hidden term without reading the formula.

The hidden input is an empty or singleton witness set on $n$ bits. A query supplies **any** probability distribution $h$ on the original words and, for each $x$ and edge $i$, **any** probability distribution $`a_i(x,\cdot)`$ on the three labels. Positive weights of unrestricted strength are allowed. Normalizing each edge by its sum costs no generality when its known product of normalization constants is absorbed into $h$ and the total scale is removed. Give the algorithm even these normalizations for free. The oracle returns the normalized partition

```math
 Q=\sum_x h(x)\sum_{u\in\mathbb F_3^m}\prod_i a_i(x,Y_i)
```

to additive error $`\epsilon`$. The choices $`h,a_i`$ may depend adaptively on previous replies. The oracle alone supplies information about the hidden formula. On a nonsatisfying $x$ the inner sum is one. On a satisfying $x$ it equals $`3\Pr[\sum_i L_i=0]`$, where the $`L_i`$ are independent samples from $`a_i(x,\cdot)`$. In particular, whenever $w$ is the sole witness,

```math
 |Q-1|\le 2h(w).
```

**Query lower bound.** On the all-one transcript, a query can have $`h(w)>\epsilon/2`$ for at most $`2/\epsilon`$ words. The null reply 1 is an admissible approximation for all other singleton locations. For a deterministic algorithm, $q$ queries can therefore cover at most $`2q/\epsilon`$ possible locations. For a randomized algorithm use an oracle which replies 1 whenever valid, and the exact value otherwise. Against uniformly random $w$, the chance of leaving the all-one transcript is at most $`2q/(\epsilon 2^n)`$ after averaging over random coins. The yes-probability along that transcript is at most $1/3$ for an algorithm correct on the empty case. Average success at least $2/3$ on singleton inputs thus requires $`q\ge\epsilon 2^n/6`$. This gives a worst-case lower bound for randomized adaptive algorithms with ordinary bounded-error approximation oracles. The singleton formulas can be realized by unit clauses with the appropriate signs and additional repeated clauses; their descriptions are hidden in this model.

**Matching bound.** Take $`0<\epsilon\le1/8`$. Test consecutive blocks of $`k=\min(2^n,\lfloor1/(5\epsilon)\rfloor)`$ candidate words using $h$ uniform on the block. Give relative edge weight $1$ to $`d_i`$ and $1/(12m)$ to each other label. Then each independent $`L_i`$ fails to match $`d_i`$ with probability at most $1/(6m)$. Since $`\sum_i d_i\ne0`$, the event $`\sum_i L_i=0`$ requires at least one failure. For a witness the normalized inner sum is at most $1/2$. A block containing the witness gives $`Q\le1-1/(2k)`$, a distance greater than $`2\epsilon`$ from the empty value 1. Thus $`O(1+\epsilon 2^n)`$ queries suffice, with $`O(\log m)`$ bits per distinct relative edge weight and $O(n)$ bits for a block description. This upper bound also detects arbitrary nonempty witness sets. With lower bound $`\Omega(1+\epsilon 2^n)`$ on the singleton promise, the tradeoff is sharp up to constants.

If every query is restricted to the centered interpolation with $`|z_i(x)|\le cW`$ for fixed $`c<1`$, the maximum normalized correction is at most $c^m$ even when $h$ already puts all its mass on the unique witness. Consequently the oracle can return the same constant for *every* such query when $`\epsilon\ge c^m`$. Allowing arbitrarily strong positive interactions removes this attenuation but leaves the tight coverage bound above. Supplying the actual clause syntax removes the black-box hypothesis.

## Finite checks

The independent enumerator visits all spin assignments for all 56 possible clause-value patterns on cycles of lengths three through five. It checks 1,288 proper joint laws, signed centered activities, and the exact one-factor Gibbs numerator. Six small formulas have direct counts 1, 0, 3, 10, 0 and 8, including empty and tautological clauses and unused variables. Every bounded-occurrence extension is checked assignment by assignment. The checker separately verifies 120 commuting matrix sequences, the 70 connected candidate subsets in the $m=16$ example and the exact Dobrushin bound $8196/116281$. It also directly sums 45 singleton/empty positive queries with input-dependent weights and checks the block-test inequality at five cycle lengths. [Checker](../experiments/high_temperature_euler_signal.py)
