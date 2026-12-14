# A strictly positive edit surcharge on the stitched Fano source

For either original five-row printer let $`P_m`$ be the full cold law of the connected $m$-block Fano construction at 1,024 repetitions and $`t=2^{-256}`$. A candidate uses an arbitrary order and decreasing binary-score law on each seven-bit block. Choices, the sequence of blocks and whole-word selection can be adaptive. From at most $R$ complete candidates permit $B$ informed bit edits and arbitrary microscopic completion preserving the edited source report. The notation and the actual two-state transfer are given in the [original Fano theorem](full-physical-cost-of-local-binary-score-cutoffs.md).

**Result.** At exactly $B/m=21/16$, and for a positive interval of larger rates, the full reverse second moment grows exponentially in $m$ for polynomial $R$. Write $g$ for the positive gain calculated below. Every fixed rate $`B/m\le b<21/16+g`$ has that obstruction. The certified enclosures are
```math
-7960966/256\le\log_2 g<-7960965/256\quad\text{(bare)},\qquad
-8903320/256\le\log_2 g<-8903319/256\quad\text{(decorated)} .
```
In particular the increase exceeds $`2^{-31098}`$ or $`2^{-34779}`$ respectively. These are lower bounds on the required edit rate. Achieving full sampling cost of constant order also requires enough candidate mass on each relevant thermal word.

## A signed Lipschitz observable

The preferred set $`D_7`$ consists of the seven nonzero words with even parity on every Fano line. They each have weight four. Zero is the eighth unstitched perfect word. On all 128 words define
```math
f(x)=\min\{d(x,D_7),\ |x|-2/3\}.
```
Both functions in the minimum are 1-Lipschitz in Hamming distance, so $f$ is also. It is zero on $`D_7`$, is $-2/3$ at zero, and is nonnegative on every imperfect word. Across all 5,040 orders, 357 distinct retained pair multisets and their 2,835 score prefixes, the least mean of $f$ under a uniform prefix is $21/16$. This is an exhaustive rational certificate. For each order compute the seven retained pair masks $e$. The 128 integer scores are $`21+2\#\{e:x\mathbin{\&} e\ne e\}`$. For every occupied cutoff form its prefix $S$ and check $`16\sum_{x\in S}3f(x)\ge63|S|`$. Convex decomposition into prefixes by differences of the profile weights gives the bound conditionally on every prior exposure.

The negative coefficient of zero is sharp among 1-Lipschitz witnesses vanishing on $`D_7`$ and retaining the mean lower bound $21/16$ for all cutoffs. If the assigned value at zero is $a$, all such witnesses lie below $`\min(d(x,D_7),|x|+a)`$. On $`-1\le a\le0`$ its sum over the full cube equals $192+36a$. The cube itself is an allowed prefix and needs sum at least 168. Thus $`a\ge-2/3`$, including values below $-1$ by monotonicity. At equality the witness must equal the ceiling on every word. [Signed distance and exact cutoff certificates](../experiments/signed_distance_of_the_thermal_fano_words.py)

At fixed physical exterior, sum the positive weights over each of the 128 possibilities for the current word. The incoming neighbor contributes a row determined by zero, one or two true literals on its other two ports; the outgoing row depends on the next seam bit. The six exterior classes and the one-block self-stitch give $`\mathbb E[f\mid\mathrm{exterior}]<-\delta`$ with $`\delta=2^{-31099}`$ bare or $`2^{-34780}`$ decorated. The checker encloses both positive and negative contributions by directed integer arithmetic. The large unstitched penalty for every imperfect word makes the negative contribution of zero dominate. This conditional bound survives averaging over the unrevealed exterior.

For an explicit finite consequence, the range of $f$ has width at most five. Successive conditioning and the bounded-range exponential inequality give
```math
P_m\{\textstyle\sum_i f(Y_i)\le-\delta m/2\}\ge1-e^{-\delta^2m/50}.
```
An edited word in that event, at $`B\le(21/16+\delta/4)m`$, requires a candidate with pre-edit sum at most $`(21/16-\delta/4)m`$. The corresponding lower-tail probability for a single candidate is at most $`e^{-\delta^2m/200}`$. One union bound and Cauchy on the event give
```math
C(P_m,Q)\ge (1-e^{-\delta^2m/50})^2 e^{\delta^2m/200}/R.
```
The estimate is asymptotic at the registered positive temperature; its numerical constants require very large $m$ to give a substantial lower bound at this particular rate.

## Stationary gain and finite weighted tests

Write $A(x,j)$ for the product of the genuinely stitched row factors owned by $x$ when the next seam bit is $j$. With $b(x)$ the present seam bit, set
```math
M_s(i,j)=\sum_{b(x)=i} A(x,j)e^{-sf(x)},\qquad M=M_0,\qquad
L(s)=\max_{\rm prefixes}\mathbb E[e^{-s f(X)}].
```
The joint physical moment of $`e^{-s\sum f}`$ is $`\mathop{\mathrm{tr}}\nolimits(M_s^m)/\mathop{\mathrm{tr}}\nolimits(M^m)`$. For every $`s>0`$, the full reverse moment satisfies
```math
C(P_m,Q)\ge
\frac{[\mathop{\mathrm{tr}}\nolimits(M_s^m)/\mathop{\mathrm{tr}}\nolimits(M^m)]^2}
 {R\,e^{2sB}L(2s)^m}.
```
Indeed edits can increase the squared test function by at most $`e^{2sB}`$, and the selected candidate's nonnegative test is bounded by the sum over candidates. Successive conditional prefix bounds cover adaptive exposure. Cauchy applied to the full output proves the inequality even if completions depend on the entire history.

The top eigenvalue $`\lambda`$ of the positive matrix $M$ is simple. Let $l,r$ be its positive left and right vectors. Put $`M[f]_{ij}=\sum_{b(x)=i}A(x,j)f(x)`$. The stationary mean is $`\bar f=lM[f]r/(\lambda lr)`$ and $`g=-\bar f`$. The limiting logarithmic lower exponent before dividing by $R$ has right derivative $`2(21/16-b-\bar f)`$ at $s=0$. This follows by differentiating the two-state eigenvalue and using the finite set of prefixes for $L$. A positive right derivative gives a strictly positive exponent at some fixed $`s>0`$.

The numerical enclosures keep the zero-word matrix on a separate positive scale from the imperfect-word insertions. For a guard against loss of precision, the all-perfect transfer $G$ also satisfies $`l_M(M-G)r_G=(\lambda_M-\lambda_G)l_M r_G`$. Computing this positive difference directly bounds the all-eight-event rate $`\Delta=\log_2(\lambda_M/\lambda_G)`$ even at the printed scale. The quantity $`\log_2\Delta`$ lies between $-2830271$ and $-2830270$ for the bare printer, or between $-2837221$ and $-2837220$ for the decorated printer. In comparison the stationary zero densities have base-two logs in $`[-31096.9375,-31096.93359375)`$ and $`[-34778.0078125,-34778.00390625)`$. This resolves the sign of the thermal shift with every seam included. [Positive transfer enclosures](../experiments/thermal_distance_on_the_stitched_fano_cycle.py)
