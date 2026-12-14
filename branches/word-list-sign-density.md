# Deterministic approximation of sign density on a bounded list of words

Iteration 26. Given $t$ distinct binary words of length $n$ as the entire satisfying set, the uniform determinant-sign density $D$ has a deterministic additive-$`\epsilon`$ estimate in $`f(t,1/\epsilon)\mathop{\mathrm{poly}}\nolimits(n)`$ bit operations. The parameter function below grows rapidly. Thus for an ordinary affine system with bounded **solution dimension**, Gaussian elimination supplies the list even with unboundedly many independent checks sharing variables. This addresses a different regime from the exact algorithm for two checks, which bounds codimension. A list-size promise on a general CNF alone does not furnish a list. [Exact small-weight densities and two-check algorithm](paired-grassmann-weights.md)

For mutually far words the estimate is $`(1-(1-2p_n)^t)/2`$, as though the determinants were independent. Nearby words require a cluster calculation. Here $`p_a=\prod_{i=1}^a(1-2^{-i})`$, $`p_0=1`$, $`p_*=\lim p_a\ge9/32`$.

## WL-COMPARE. Where correlations of random square minors can survive

Partition the words into $`v\le t`$ clusters. Expose both columns at each of the $s$ sites where some cluster varies internally. Write $Z$ for the resulting $`n\times 2s`$ array. Outside these sites each cluster $c$ has a common word $`w_c`$ of length $n-s$. Assume the outside Hamming distance between any two clusters is at least $d$. The selected outside matrix $`M_c`$ is uniform $`n\times(n-s)`$. Different clusters use the same column exactly at agreeing choices at the same site. Write $`K_c=\ker M_c^T`$. At fixed $Z$, the cluster parity is a Boolean function $`g_c(K_c,Z)`$ supported on $`\dim K_c=s`$. A dependent outside list contributes zero. Otherwise use a row basis of $`K_c`$ to project the inside columns to $s$ dimensions and XOR the determinants for the listed inside words. This is independent of the row basis since every binary invertible determinant is one.

Compare the actual model to independent uniform $`M_c`$ with the same $Z$. Take test spaces $`W_c`$ of dimensions $`a_c`$, with total dimension $`A=\sum a_c`$. Sum over injections $`J_c:W_c\hookrightarrow\mathbb F_2^n`$ whose images lie in $`K_c`$. One may weight the tuples by any function in $`[0,1]`$ of the injections and the fixed $Z$, the same function in both models. The actual expected weighted sum exceeds the independent one by at most $`2^{A^2+sA-d}`$.

For a fixed tuple let $`V=\ker(\bigoplus W_c\to\mathbb F_2^n)`$ for the sum of its maps. Each $`V\cap W_c=0`$. For outside site $i$ split the summands into $`W_{i0},W_{i1}`$ by the values of $`w_c`$. Testing the one random column per part costs its image dimension many independent binary conditions, giving probability
```math
  2^{-(n-s)A+\sum_{i,b}\dim(V\cap W_{ib})}.
```
The independent probability is $`2^{-(n-s)A}`$. These coincide at $V=0$. At most $`2^{n(A-\dim V)}`$ tuples have prescribed $V$, by choosing the injection from the quotient. Thus this $V$ contributes at most $`2^{sA-\sum_i\lambda_i}`$ in the actual model, where $`\lambda_i=\dim V-\dim(V\cap W_{i0})-\dim(V\cap W_{i1})`$.

The subsets of coordinate summands for which projection preserves $V$ form a Boolean algebra, by composition and complementation of projections. If its atoms were all singletons, $V$ would equal the sum of its zero individual intersections. For $`V\ne0`$ pick two clusters in the same atom. Every site separating them has $`\lambda_i\ge1`$, since vanishing would mean its coordinate projection preserves $V$. Hence $`\sum_i\lambda_i\ge d`$. Sum over at most $`2^{A^2}`$ subspaces $V$, using unique padded RREF. Clusters omitted from a test may have $`a_c=0`$. This bound is uniform in $Z$.

## WL-FLAGS. Truncating one kernel per cluster

Use the binary Gaussian binomials. For $`k\ge0`$ define
```math
 T_h(k)=\sum_{r=0}^h(-1)^r2^{r(r-1)/2}{k\brack r}_2 .
```
At $k=0$ it is one. For $`k>0`$ the full sum vanishes, and before completion it equals $`(-1)^h 2^{h(h+1)/2}{k-1\brack h}_2`$ by the Gaussian Pascal recurrence. For even $`R\ge2`$, $`T_R`$ bounds the indicator of $k=0$ above and $`T_{R-1}`$ bounds it below.

With $`K=K_c`$, replace $`g_c(K,Z)`$ by the upper variable
```math
 U_c=\sum_{U\le K,\,\dim U=s}g_c(U,Z)T_R(\dim K-s)
```
and by $`L_c`$ using $R-1$. Here $`\dim K\ge s`$. Then $`0\le g_c\le U_c`$ and $`L_c\le g_c`$. Uniformly at fixed $Z$,
```math
 \mathbb E(U_c-L_c)\le
 2^{R(R-1)/2}{n\brack s+R}_2 {s+R\brack s}_2
                   2^{-(n-s)(s+R)}
 \le \delta_R:=p_*^{-2}2^{-R(R+1)/2}.
```
Indeed the difference counts flags $`U_s\le V_{s+R}\le K`$ and each particular $`V_{s+R}`$ survives with the last power of two. The Gaussian product bounds the Gaussian binomial for $k$-spaces in $h$ dimensions by $`p_*^{-1}2^{k(h-k)}`$. Dimensions exceeding the ambient space give zero.

For a subset of clusters put $`A_0=t(s+R)`$ and $`E=(R+1)^t2^{A_0^2+sA_0-d}`$. The expectation of the upper product $`\prod U_c`$, or a product replacing one factor by $`U_c-L_c`$, differs in the independent and actual models by at most $E$. Expand into flag counts, with at most $(R+1)^t$ terms. To count an $s$-space in a test space of dimension $s+r$, count injections from a fixed flagged domain, dividing by $`|\mathrm{GL}_s(2)||\mathrm{GL}_r(2)|2^{sr}`$. Even after multiplying by $`2^{r(r-1)/2}`$ this coefficient is at most one. The flag weight is the product of the $`g_c`$ evaluated on the images of the distinguished $s$-spaces. Apply WL-COMPARE termwise.

The Boolean product lies between $`\prod U_c`$ and $`\prod U_c-\sum_c(U_c-L_c)\prod_{a\ne c}U_a`$, by telescoping. In the independent model given $Z$, each subtracted product has expectation at most $`\delta_R(1+\delta_R)^{t-1}`$. The comparison of Boolean product expectations therefore costs at most $`(t+1)E+t\delta_R(1+\delta_R)^{t-1}`$. The indicator of XOR-one expands into such products with sum of absolute coefficients at most $3^t$. Multiply the bound by $3^t$ for the density difference. Close words inside one cluster use a single outside kernel here.

## WL-ALGORITHM. Find the distance scales and evaluate the comparator

Choose $R$ even large enough that $`3^t t\delta_R(1+\delta_R)^{t-1}\le\epsilon/2`$. Starting at $`B_0=1`$, construct $t$ successive larger thresholds. Put $`S=(t-1)B_a`$ and choose $`B_{a+1}`$ with
```math
 3^t(t+1)(R+1)^t2^{[t(S+R)]^2+S t(S+R)-(B_{a+1}-S)}\le\epsilon/2.
```
Use $9/32$ for the lower bound on $`p_*`$ when computing parameters. The components of the graph joining words at distance at most $`B_a`$ coarsen with $a$. Among $t$ steps one changes no component, since there are at most $t-1$ proper mergers. Use the components at this step. Taking a tree per cluster shows $`s\le(t-1)B_a`$. Distinct clusters have outside distance at least $`B_{a+1}-s`$, giving error at most $`\epsilon`$ by WL-FLAGS. With a single cluster its independent model is already exact.

Enumerate the row spaces $`W\le\mathbb F_2^{2s}`$ of $Z$. The number of arrays for each particular row space of dimension $w$ is $`\mathrm{Inj}(n,w)=\prod_{i=0}^{w-1}(2^n-2^i)`$, zero if $`w>n`$. For a single cluster the common outside matrix has full column rank with probability $`p_n/p_s`$. Its left kernel then has uniform dimension $s$. To generate a basis use a uniform full-rank $`s\times n`$ matrix $J$. Instead average over unrestricted $J$ and divide by its full-rank probability $`p_n/p_{n-s}`$: every inside determinant vanishes for deficient $J$. Given $W$, the rows of unrestricted $JZ$ are independent uniform in $W$. Hence the conditional cluster probability $`q_c(W)`$ is $`p_{n-s}/p_s`$ times the average inside determinant parity on $s$ independent uniform rows from $W$. This includes $s=0$ with the empty determinant one. The answer is the mean of $`(1-\prod_c(1-2q_c(W)))/2`$ using weights $`\mathrm{Inj}(n,w)2^{-2sn}`$ for the individual row spaces. All enumerations are bounded in $`t,1/\epsilon`$; rational bit lengths are polynomial in $n$ times a parameter factor.

For singleton clusters $s=0$ this comparator is $`(1-(1-2p_n)^t)/2`$, with the explicit error above at the minimum pairwise distance. The empty list has density zero. An affine solution space of fixed dimension $k$ yields $t=2^k$ by elimination and enumeration. In particular this estimates a numerical statistic whose value is not supplied by the known feasibility test.

The finite checker compares 936 conditional row-space averages to direct enumeration of the outside columns, four full joint kernel moments to their injection sums, and 135 flag gaps to the exact rank distribution. [Finite checker](../experiments/planted_sign_amplification.py)
