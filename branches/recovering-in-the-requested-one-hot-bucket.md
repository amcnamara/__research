# Recovering a word in the requested one-hot bucket

A weak reader on the [public activation body](one-witness-from-the-average-over-forced-histories.md) would have to solve a random regular decoding problem, even when finding an unconstrained word is immediate. The supplied right side survives the reduction. The reader itself may answer fairly on **every mask at the width requested**. To use its aggregate guarantee we query other prefixes on the same active clauses.

## A fixed input and two laws

Take $k$ disjoint triples of literals, with arbitrary public signs. Require exactly one true literal in each triple by forbidding its five wrong patterns with proper ternary clauses. Thus $`n=3k`$ source bits give a set $W$ of $`M=3^k`$ words. Choosing the first literal in each triple gives a word immediately. There are no other source names. If encoding a different relation with auxiliary source bits, they too would be in the tag and the hash, and the count below would need to be proved again.

Use the same activated matrices throughout. Grant the [numbered construction](one-witness-from-the-average-over-forced-histories.md#one-activated-input) at $`q=2^{\lceil\log_2(n+2)\rceil}`$. Independent uniform $`u,v\in\{0,\ldots,q-1\}`$ specify width $m$ equal to $u$ if $`v\ge4`$, zero otherwise. Of $`q-1`$ independent uniform binary affine equations take the first $m$. The width probabilities satisfy $`1/(2q)\le w_m\le 5/q`$. An independent mask $h$ and polarity $z$ determine the answer at a surviving word by

```math
b=z+h\cdot E(x)\pmod 2,\qquad
E(x)=(1,x,x^3,\ldots,x^{2t-1}),\qquad
t=\max(3,\lceil\log_2(n+1)\rceil^2-1).
```

Use the binary field, padding, gate names after the answer and both signed prime offsets of that construction. No additional inputs about solutions are supplied.

Fix a target width $`0\le B\lt q`$. Write $`\lambda_j=M2^{-j}`$. The request is the actual first $B$ equations $`Ax=d`$ on this source, with $A$ uniform and one of the following laws.

* Under $`U_B`$, $d$ is uniform and independent. A successful answer is any one verified word in this bucket.
* Under $`P_B`$, take a uniform word $y$ in $W$ independently of $A$ and set $`d=Ay`$. The stronger success test requires **that very word** $y$. The algorithm never sees $y$.

For any common procedure returning at most one word with the same extra inputs under both laws,

```math
\Pr_{P_B}[\text{return } y]
=\frac{\Pr_{U_B}[\text{verified survivor}]}{\lambda_B}.
\qquad (1)
```

Indeed if the bucket has size $X$, its planted density is $`X/\lambda_B`$ relative to uniform. Given this bucket the plant is uniform on its words. The zero cell contributes zero to both sides. If a decoder only finds some survivor with planted probability $`\eta`$, Cauchy and $`\mathbb E_U X^2\le\lambda_B+\lambda_B^2`$ still give uniform success at least $`\eta^2\lambda_B/(1+\lambda_B)`$. A verified survivor answers any requested mask and polarity by recomputing its bit, then the remaining gates. This selects a live answer if flexible and the unique answer if forced. Failure to return a word gives no certificate of emptiness.

**Transfer.** Assume the aggregate reader of the parent on these signed sources, with conditional forced correlation at least $`\delta\gt0`$ inverse polynomial and a known polynomial conditional mean time bound. Its clock and answers on other histories may be arbitrary. Fresh callable access gives, for all sufficiently large sizes,

```math
\begin{aligned}
\Pr_{U_B}[\text{verified survivor}]&\ge c\delta^2\min(1,\lambda_B),\\[0pt]
\Pr_{P_B}[\text{return }y]&\ge c\delta^2\min(1,1/\lambda_B)
\end{aligned}
```

for an absolute $`c\gt0`$. Both rates are inverse polynomial throughout the logarithmic band about $`\log_2 M`$. Conversely, average inverse-polynomial recovery there under either law suffices to implement a weak aggregate reader. This is a comparison of algorithms on a restricted family. It supplies no decoding algorithm from scratch.

[Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) give isolation somewhere along a random sequence of restrictions. [The syndrome-to-regular reduction, Theorem 1](https://link.springer.com/article/10.1007/s10623-025-01567-2) uses blocks of length $`2w+1`$ at input weight $w$ and structured check entries. Neither supplies success on a given random right side at block length three. On our input, flipping the public signs translates the right side by a known column sum. Undoing the translation gives exactly the one-per-three binary decoding problem with independent rows. No hardness assumption or priority claim is needed.

## Why shorter challenges do not cost a factor of the number of widths

Fix $m$. For the uniform law let $`\lambda=\lambda_m`$ and $`\pi=2^{-m}`$. The indicators of survival of any three distinct words are independent, since their augmented binary columns are linearly independent. In the fourth centered moment only a fourfold repetition, two pairs or four distinct words summing to zero can contribute. In the last case the joint centered expectation is $`\pi^3-\pi^4`$. Each triple of positions has exactly $21$ ordered choices of four symbols summing to zero, three constant and eighteen with two pairs. Flipping all four by the same mask leaves this count unchanged. Consequently

```math
\mathbb E(X-\lambda)^4\le
\lambda+3\lambda^2+21^k\pi^3
=\lambda+3\lambda^2+\rho\lambda^3,\qquad \rho=(7/9)^k .
```

Let $`p_\sigma`$ be the fraction of forced masks at seed $`\sigma`$ including the width bits, all equations and $z$. Write $`p_m=\mathbb E[p_\sigma\mid m]`$. Empty buckets have zero forced fraction. Otherwise it is the reciprocal of the size of the affine hull of the surviving tags. The distinct unordered pairs of different tags have different sums. Indeed $`x+y\ne0`$ and $`x^3+y^3`$ recover $`xy`$, hence the unordered pair. All pair sums lie in the translation space of the hull, so $`p_\sigma\le 4/X^2`$. For $`\lambda\ge1`$, pay at most one below $`X=\lambda/2`$ and use the fourth moment there. For $`\lambda\lt1`$ use the nonempty probability. This gives

```math
p_m\le
\begin{cases}
80/\lambda^2+16\rho/\lambda & \lambda\ge1,\\[0pt]
\lambda & \lambda\lt1.
\end{cases}
\qquad (2)
```

Given the request under $`U_B`$, generate a reader challenge at $m$.

1. Retain the first $`\min(m,B)`$ rows with their actual right sides. Fill the rest of the entire list independently, including every dormant row. Resample the width pins uniformly conditional on $m$ and resample the polarity. Call the reader with masks chosen by the extractor.
2. Extract at most one verified member of the challenge bucket, using only that challenge and fresh randomness. The request's unused rows, mask and polarity are hidden during extraction.
3. Test the original equations. A longer challenge already includes them. At a shorter one each omitted row accepts the output independently with probability one half. Only then restore the caller's complete history and verify the resulting marked word.

Thus if challenge success averaged at $m$ is $`s_m`$, success on the requested uniform law is $`b_m=r_m s_m`$, where $`r_m=\min(1,\lambda_B/\lambda_m)`$. This identity does not assume independence after planting. Apply (1) only after averaging the uniform procedure.

Put $`r=\min(1,\lambda_B)`$, $`H=\lfloor\log_2 M\rfloor`$ and choose weights

```math
v_m=2^{-\lfloor |m-H|/2\rfloor}+2^{-\lfloor k/6\rfloor},
\qquad Z=\sum_{m=0}^{q-1}v_m=O(1).
```

The second term has bounded total since $`q=O(k)`$. For $`\lambda\ge1`$ use $`r_m\ge r/\lambda`$, and otherwise $`r_m\ge r`$. Since $`\min(\lambda,1/\lambda)\le2\cdot 2^{-|m-H|}`$ and $`\rho\le 2^{-k/3}`$, inequality (2) implies

```math
p_m/r_m \le 176 v_m^2/r .
\qquad (3)
```

The summable weights and the fourth moment are used for the constant in the rate. A coarse second-moment estimate would still allow a polynomial loss.

## Turning signed score into verified output

Grant the parent's [capped extraction](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation) and [clock check](what-a-delayed-reply-costs-on-a-forced-public-history.md). A conditional mean bound $T$ permits cap $`\lceil4T/\delta\rceil`$ with independent fair timeout. Every fresh query pays this cap plus public input construction. In the analysis retain only hulls of dimension less than $t$, setting their complement's scores to zero. This loses at most $`2^{-t}`$. At each remaining nonempty seed use the signed score

```math
a_\sigma=p_\sigma\sum_{a\in A_\sigma}\widehat g_\sigma(a)
```

where $`A_\sigma`$ is the tag hull and $`g_\sigma(h)`$ the expected reply sign corrected by $`(-1)^z`$. This identity holds separately at either polarity. By the parent's forced mass bounds $`3/(32q)\le p\le 18/q`$, the retained mean is at least $`p\delta/2`$ for all sufficiently large $k$.

Every genuine hull point in this analysis decodes to a nonempty odd subset of the actual challenge bucket by the parent's power sums. Hence a clean Fourier attempt using the capped circuit and its inverse has verified success $`s_\sigma`$ satisfying $`a_\sigma^2\le p_\sigma s_\sigma`$. The inequality follows by Cauchy on the hull. Explicitly require the hash before accepting a returned word, including on any other Fourier outcomes. There is no postselection.

For measured calls, additionally set scores below $`\theta=3\delta/(128q)`$ to zero in the analysis. The retained mean is still at least $`\theta`$. On a retained seed some coefficient in the actual hull is at least $`\theta`$. Run the [fresh mask list step](one-witness-from-the-average-over-forced-histories.md#fresh-measured-calls-suffice) at threshold $`\theta`$, checking the source **and** challenge equations on every candidate before returning the first success. It returns a verified challenge member with probability at least $`3/4`$. Since $`|a_\sigma|\le p_\sigma`$, we obtain $`a_\sigma^2\le(4/3)p_\sigma s_\sigma`$ in both models. This uses polynomially many chosen masks in the measured case and allows arbitrarily misleading answers away from forced masks.

Let $`a_m`$ be the conditional mean retained score at width $m$. By another Cauchy inequality, $`a_m^2\le(4/3)p_m s_m`$. Combining with (3),

```math
\sum_m q w_m a_m\ge 3\delta/128,\qquad
(qw_m a_m)^2\le \frac{25\cdot4\cdot176}{3r}v_m^2 b_m .
```

Applying weighted Cauchy to the sum yields

```math
(3\delta/128)^2 \le
\frac{25\cdot4\cdot176}{3r} Z\sum_m v_m b_m.
```

Choose $m$ proportionally to $`v_m`$. This proves the uniform bound, then (1) gives the planted bound. To implement bounded sampling with fair bits, clear the dyadic denominators, round the total weight up to a power of two and give the surplus to one index. Use the same rule for the admissible pairs of width pins. Each sampling step preserves at least half the probability of each outcome. Apply this comparison only to nonnegative verified success after proving the ideal-law estimate, losing at most a factor four. Gate approximation, if used, can have total variation error less than half the claimed inverse-polynomial success in the indicated band. Outside that band the ideal formula still holds and exponentially small absolute error takes only polynomial precision bits.

## Where all the useful correlation can go

Conversely take a uniform-law width-$B$ decoder of verified success at least $`\epsilon`$, where $`\epsilon^{-1},\lambda_B,\lambda_B^{-1}`$ are polynomially bounded. The decoder uses only the $B$ equations and fixed source, sampling any other pins internally. Fix a single larger width $j$ with

```math
\lambda_j\le\min\big(\lambda_B/2,\epsilon/(2\lambda_B)\big).
```

The first such width is still in the logarithmic band. Use only the first $B$ rows of a width-$j$ input, and verify the returned candidate on all $j$ rows. Output its parity with the supplied polarity on success and a fair coin otherwise. On **all other widths** return fair. At $j$, the surviving success is at least $`\epsilon\lambda_j/\lambda_B`$. The chance of two or more words there is at most $`\lambda_j^2/2`$ by the second factorial moment. Singletons force every mask and even on larger buckets every verified output agrees on forced questions. Conditional aggregate correlation is therefore at least

```math
\frac1{36}\left(\epsilon\lambda_j/\lambda_B-\lambda_j^2/2\right).
```

This is inverse polynomial. In particular, when $`\lambda_B=\Theta(1)`$ the first allowed width gives $`\Omega(\epsilon^2)`$. Increasing $j$ by a fixed multiple of $`\log n`$ can also remove every useful mask in a specified logarithmic window while retaining inverse-polynomial bias. This is a conditional construction using the decoder, which itself would follow from a reader. It does not claim an efficient reader exists unconditionally. The rearrangement explains why same-bucket output need not follow from calls restricted to that bucket.

## Finite evidence

The [prefix transfer](../experiments/one_hot_hashes_at_a_given_right_side.py) includes the bounded sampler and measured list step. The [independent enumeration and signed controls](../experiments/check_bucket_occupancy_for_regular_triples.py) use no unknown reader. They enumerate witnesses only for the finite reference tests and synthetic answers.

* The two signed products with two and three triples have $9$ and $27$ independent tags. Grouping equivalent affine rows gives $32$ and $128$ equally frequent row actions. Intersecting the current subsets with each possible next action gives all reachable buckets and their exact probabilities. At widths $3$ and $4$ respectively there are $128$ and $8912$ subsets. The fourth centered moment with its exact repeated-index contributions passes at all widths, and (3) passes on all $320$ challenge and target pairs.
* At three triples and width $4$, dead probability is $`52087155/268435456`$ under uniform and zero under planting. The forced probabilities under those two laws are respectively $`8376032465763841/18014398509481984`$ and $`483378372264961/1125899906842624`$, approximately $0.464963$ and $0.429326$. The enumerative first-survivor decoder at each target, used only two rows above it, gives aggregate conditional correlations about $0.086070$ and $0.093426$ on the two source sizes. The calculation tracks the chosen word through the two additional rows, including its correct forced weight even on nonsingletons.
* The activated bodies have $2087$ and $17799$ names, $121$ and $400$ history pins, and $7857$ and $69590$ active signed clause rows. The original request has one restriction per triple plus one redundant equation. The controls re-read its clauses from numbered offsets on an empty source chart. Each challenge uses a character of the sum of three genuine tags, a label distinct from every source tag. The chosen-mask checks use threshold one on those pure characters, $67452$ and $495132$ replies total respectively. At three triples, widths $2$ and $6$ respectively return words $9$ and $15$ for the same four equations. Restoring both polarities passes the full sparse signed offsets. Changing the result bit or substituting a source word outside the bucket fails. The checks use the activated rows, with the larger matrix expansion granted from the parent. They do not execute that expansion or the smaller asymptotic threshold.

[Lean 4.19](../lean/OneHotHashTransfer.lean) checks the weighted transfer from its per-width envelopes and the finite planted reweighting identity given its cell relation at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The distributional estimates and extraction remain mathematical arguments. There is no implication here for arbitrary SAT without an appropriate uniform reader. The external premise $`P=\mathrm{BQP}`$ is not used.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_bucket_occupancy_for_regular_triples.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneHotHashTransfer.lean
```
