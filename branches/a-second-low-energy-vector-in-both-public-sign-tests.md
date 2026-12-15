# A second low-energy vector in both public sign tests

December 15, 2026. QBIAS, family 947. This concerns the cost of **preparing** a state to answer [the forced sign question](one-witness-from-the-average-over-forced-histories.md#one-activated-input).

On arbitrarily large uniquely satisfiable proper ternary inputs, a fixed-angle preparation from the uniform word encounters a choice. Either the true ground amplitude is exponentially small or an extra state survives the measurements. The extra state survives in **both** signed trials, even through all the field multiplication, mask, hash and history gates. On the true trial it precludes the proposed preparation accuracy. On the false trial it invalidates the interpretation of survival as a test for the existence of a witness. The second effect extends to steps that check a small linear number of source rows together.

The examples can be solved by inspecting the public signs and eliminating over the binary field. The restriction here is on what each step preserves. There is no lower bound here on unrestricted quantum computation, or even on the bias of every possible readout of an inaccurate state.

## How the proposed reader would use the state

For a proper source on $n$ bits, a public seed gives a width $m$, affine tests, a mask $h$ and a polarity $z$. For each trial $b$, write the full body with those pins. A satisfying valuation has source word $x$ in the bucket and
```math
 b=z+h\cdot E(x)\pmod 2 .
```
Use the [fixed activation generator](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py), including inactive hash computations. The history and requested bit can be set by unit clauses padded in all signs on two other names. Call the total number of names $N$. The standard printer has $`8\binom N3`$ possible clause positions. The two trials share their source, gates and history. The polynomials in this note count the full public input, including its generation and access.

At angle $`0\lt\theta\le\pi/2`$, write $`u=\tan(\theta/2)`$. In the plus and minus basis the input ray for a Boolean value $v$ is
```math
 |v;u\rangle=\frac{|+\rangle+(-1)^v u|-\rangle}{\sqrt{1+u^2}} .
```
Rotating a full word means taking the tensor product of these rays. A clause failure projector $Q$ projects each of its three sites onto the line perpendicular to the ray making the corresponding literal true. It leaves every other site alone. The pass contraction is $`I-Q`$. Rotated words are a basis. For a given clause only the forbidden triple contributes to failure, and the other sites still have linearly independent encodings. Consequently the common zero space of all failures is exactly the span of rotated satisfying words. The vacuum $`o=|+\rangle^{\otimes N}`$ has overlap
```math
 a=(1+u^2)^{-N/2}
```
with every such word.

[Benjamin, Zhao and Fitzsimons, version one](https://arxiv.org/pdf/1711.02687v1) give the measurement approach and allow moving angles. Grant [Schreiber, Kramer, Nietner and Eisert, version one, Algorithm 2 and Theorems 6 and 8](https://arxiv.org/pdf/2511.09647v1#page=9). Their fixed-angle algorithm starts at the vacuum, cycles through actual pass projections and restarts on failure. For unique readout the stated ground projection norm target is $`1-\epsilon`$, with
```math
 \epsilon=\frac{(1-1/\sqrt{2})^2}{8}\sin^2\theta .
```
A success clock for this target with inverse-polynomial $`\sin\theta`$ would allow polynomially many independently prepared copies for majority. The question is whether the clock is polynomial. An upper bound on runtime in terms of a spectral gap alone does not answer this. Below we bound the surviving state itself. We make no ETH assumption and do not use their Theorem 21.

A direct use would choose a trial uniformly, prepare, read every bit by majority, verify the whole valuation and return the chosen bit on success. On any failed check or exhausted budget return a fair bit. Every forced history has exactly one live trial. Even if one only supplies the preparation and readout for unique valuations, success on singleton buckets would suffice. Indeed at $`m=\lceil\log_2 M\rceil+1`$ for $M$ source solutions, singleton mass is at least $`3/16`$ conditional on this width by the [second factorial moment](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). The width has mass at least $`1/(2q)`$ and all forcing has mass at most $`18/q`$, where $q$ is the public width range. Other forced histories cannot subtract from the signed mean with this verifier and fair fallback.

Cap the number of attempts, passes and copies on every input including dead and flexible histories. A pass measurement has an explicit coherent dilation $` (I-Q)\otimes I+Q\otimes X`$ on a fresh flag. Retain the flags and run a fixed number of controlled trials with fresh registers. Reversible classical arithmetic, verification, selection of successful copies and a fair failure coin suffice. Apply the answer phase corrected by $z$ and run every gate backwards, including preparation. Hadamards on the mask give the [clean Fourier coefficients](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation). This grants [Adcock and Cleve, version one, Theorem 2](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) only once the coherent calls are implemented. Each measurement uses a constant number of single-site basis changes and a three-site test. For a polynomial clock with polynomial-time angles one may compile each change to inverse-polynomial operator error small enough that the sum of gate errors is below any prescribed inverse-polynomial score margin. The synthesized inverse reverses the actual approximation. Estimates below concern the exact filters. Inverse-polynomial precision would not by itself reproduce exponentially small residuals.

## The obstruction

There is a sequence of proper sources with $`n=4^j`$ tending to infinity, $`O(n)`$ clauses and one solution $`x_*`$. Except on a fraction smaller than every inverse polynomial **conditional on forcing**, the following hold simultaneously for both pinned trials and every angle. The same estimate works for the source alone on $`N=n`$ unpinned names with no history to exclude.

Let $G$ be the unique normalized rotated solution on the true trial. A pass step is a contraction fixing all rotated completions of the public nonsource gates and of some set $S$ of the signed source XOR rows used below. The set may change step by step. A single literal clause test needs at most one such row. A contraction fixing a vector also fixes it under its adjoint, by equality in Cauchy–Schwarz. Product order, choice of tests, and angle can depend on the full instance. Hold the angle fixed within an attempt.

There are constants $`c,\gamma\gt0`$ independent of the instance. Shrink $c$ whenever needed below. Let $t$ be the public odd-tag length parameter, of order $`\log^2 n`$.

* If $`Nu^2\gt c n`$, the squared component along $G$ on the unnormalized pass branch is always $`a^2\le\exp(-c n/2)`$. Reaching even constant fidelity with nonnegligible probability by restarts or ordinary amplitude amplification of this branch takes exponential work.
* If $`0\lt Nu^2\le c n`$, apply at most $`\exp(c n)`$ single clause passes to the vacuum. Write the result as $v$. For an absolute $`c_1\gt0`$, put $`D=c_1(1-a^2)/t`$. Then
```math
 \|v\|^2\ge\frac{a^2}{1-D/2}
 \quad\text{on either trial},\qquad
 \frac{|\langle G,v\rangle|^2}{\|v\|^2}\le 1-D/2
 \quad\text{on the true trial}. \qquad (1)
```
The same inequalities hold for arbitrary pass steps as above with $`|S|\le\gamma n`$ when $`u\ge\exp(-cn)`$. In particular they apply throughout the inverse-polynomial readout range. On the public body $`N/t`$ grows at least quadratically. On the source alone use $`t=1`$ in the bound. We choose $c$ small enough that $`D/2\gt 2\epsilon`$. Indeed $`1-a^2\ge Nu^2/(1+Nu^2)`$, and $`\sin^2\theta\le4u^2`$.
* In the second case the sum of the individual clause failure projectors has gap at most $`\exp(-c n)`$ on the true trial and minimum eigenvalue at most $`\exp(-c n)`$ on the false trial.

The exponential variable in these conclusions is the **original** $n$. All the public trial sizes remain polynomial in it. The source-only result concerns ordinary proper ternaries with a linear number of checks.

## Producing the sources and the two vectors

Choose 27 independent random permutations of $n$ sites, dividing each permutation into triples with one site omitted. Let $B$ have a binary row for each triple, so there are $`M_0=9(n-1)`$ rows. Take $`x_*`$ uniform independently. Each row imposes its parity at $`x_*`$ by four proper ternary clauses. No new source variables are needed.

For a fixed public history and trial, complete every $x$ through the deterministic circuit, without checking the source. Write $`g(x)`$ for the $N$-bit valuation. Let $`\Omega`$ impose the hash and answer tests. These functions of $x$ are independent of the random source rows and their signing when we work under the original independent seeds. Put
```math
 w(x)=2^{m+1}{\bf1}_{\Omega}(x),\quad
 V(x)=|g(x);u\rangle,\quad
 \chi_U(x)=(-1)^{U\cdot x}.
```
On the source alone take $`g(x)=x`$ and $`w=1`$. Identify sets of row indices with their binary vectors. At $`r=\lfloor\rho n\rfloor`$ for a sufficiently small fixed $`\rho\gt0`$, define
```math
 f_Y=\mathbb E_x w(x)\chi_{B^\top Y}(x+x_*) V(x),\qquad
 \phi_0=\sum_{|Y|\le r} f_Y. \qquad (2)
```
Here $x$ is uniform. The subscript zero in $`\phi_0`$ denotes an unscaled vector. Use the same definition separately on each trial. These are mathematical witnesses for the obstruction. No one is given $`x_*`$ or asked to prepare (2).

The part of (2) indexed by $`|Y\cup S|\le r`$ is exactly fixed by a pass step testing $S$. For any completion violating row $`i\in S`$, toggling $i$ permutes that interior and reverses its character. Every other surviving summand is fixed. Only the band
```math
 \mathcal D_S=\{Y:|Y|\le r,\ |Y\cup S|\gt r\}
 \subseteq\{Y:r-|S|\lt |Y|\le r\} \qquad (3)
```
can contribute to the defect. Importantly the same $`\phi_0`$ works for all the different interiors.

We prove that after division by a real scalar at distance at most $`\exp(-\Omega(n))`$ from one, the vector $`\phi`$ satisfies
```math
 \langle o,\phi\rangle=a,\qquad \|\phi\|^2\le 1-D,\qquad
 \|P^*\phi-\phi\|\le
 \begin{cases}
 u^3\exp(-\Omega(n))&\text{one clause},\\[0pt]
 \exp(-\Omega(n))&|S|\le\gamma n.
 \end{cases} \qquad (4)
```
Here $P$ is the pass step. We use $`\Omega(n)`$ inside exponentials in the ordinary asymptotic sense.

## Three elementary probability estimates

All estimates in this section use the original independent experiment. The restriction to forced histories is paid below.

**Rank and short sums.** With probability tending to one, $B$ has full column rank. For a vector supported on $`s\le n/32`$ sites, one permutation must pair up its support in triples, except for one omitted site if $s$ is odd. Once the omission is exposed, choose the first as yet unpaired marked site. The chance of another marked site in its triple is at most $`4s/n`$, conditionally at each step. When $s$ is odd the omission probability $`s/n`$ pays for the missing half power. Thus one layer succeeds with probability at most $`(4s/n)^{s/2}`$. Summing the 27th power against $`\binom ns\le (en/s)^s`$ tends to zero. For example split at $`\sqrt n`$, using a vanishing geometric ratio below and a fixed ratio below one above. For $`s\ge n/32`$, first mark sites independently with probability $`s/n`$ and then condition on exactly $s$ marks. This conditioning costs at most $`n+1`$ by the binomial mode. One layer succeeds with probability at most
```math
 (n+1)\left(\frac{1+(15/16)^3}{2}\right)^{(n-1)/3}.
```
Even multiplied by $`2^n`$, the 27th power tends to zero.

For any $j$ distinct rows with $`1\le j\le 2r`$ and any prescribed vector $U$,
```math
 \Pr[B^\top Y=U]\le (6j/n)^{3j/2},\qquad |Y|=j . \qquad (5)
```
This also works conditional on the exposed labels of a bounded number of other rows. Indeed for $`|U|=s\le3j`$, designate one occurrence of each required label, then pair the remaining occurrences. There are at most $`(3j)^{(3j+s)/2}`$ choices. Each designation and the second site of each pair costs at most $`2/n`$, exposing permutation entries in the prescribed order. Inconsistent parity or excessive support gives zero. In particular
```math
 \binom{M_0}{j}(6j/n)^{3j/2}\le (C\sqrt{j/n})^j . \qquad (6)
```
Choose $`\rho`$ so small that the base is at most $`1/4`$ through $`2r`$. Summing (6) at $`U=0`$ shows that with probability tending to one there is no nonempty dependency through $`2r`$. We will impose this rank event and the earlier column rank event on our chosen sources. They need only have positive joint probability.

**The public pins.** Temporarily take $`m\le A\log_2 n`$ for a fixed constant $A$. With exponentially high probability, simultaneously on both signs,
```math
 |\widehat w(U)-{\bf1}_{U=0}|\le 2^{-n/4}
 \quad (|U|\le6r+4). \qquad (7)
```
Walsh transforms here use uniform averages. For any distinct $`x,y`$, the two survival indicators are pairwise independent. Each affine row has independent evaluations there and the two distinct tags starting in one are linearly independent. This remains true conditional on $z$. The variance of a coefficient is at most $`2^{m+1-n}`$. Apply Chebyshev and a union bound. We choose $`\rho`$ sufficiently small that the number of frequencies in (7) and the number of row subsets of size at most $`2r`$ are each at most $`2^{n/16}`$. In particular the vacuum coordinate in (2) equals $a$ times $`1+O(2^{-3n/16})`$, by absence of short dependencies. Divide by that same factor for the rest of the proof.

One further consequence of (7) is useful. If $`F(x)`$ is any vector of norm at most one, then
```math
 \sum_{|U|\le3r}\|\widehat{wF}(U)\|^2\le 1+\exp(-\Omega(n)). \qquad (8)
```
The matrix of multiplication by $w$ compressed to those frequencies differs from the identity entrywise by at most $`2^{-n/4}`$, hence in norm by at most $`2^{-3n/16}`$. Test $`wF`$ against unit vector polynomials on this support by weighted Cauchy–Schwarz, using $`\mathbb E w\le1+2^{-n/4}`$. This controls the sum even though $`2^{m+1}`$ can be large.

**The band.** For any fixed vector function $F$ of norm at most one, independent of $`B,x_*`$ once the history is fixed, put
```math
 T_{\mathcal A}(F)=\sum_{Y\in\mathcal A}
   \chi_{B^\top Y}(x_*)\widehat{wF}(B^\top Y).
```
For any fixed collection $`\mathcal A`$ of subsets of size at most $r$, average the squared norm first over $`x_*`$ on matrices having no short dependencies. Different characters are orthogonal. By (5), (6) and Parseval,
```math
 \mathbb E_{B,x_*}\!\left[{\bf1}_{\text{no short dependency}}\|T_{\mathcal A}(F)\|^2\right]
 \le 2^{2m+2}\sum_{j:\,\exists Y\in\mathcal A,\ |Y|=j}
       (C\sqrt{j/n})^j \qquad (9)
```
when all sets are nonempty. In taking the upper bound one can drop the event after the cross terms vanish.

Apply (9) with $`\mathcal A=\mathcal D_S`$. The estimate is exponentially small uniformly through $`|S|\le\gamma n`$ for $`\gamma\lt\rho/2`$. Choose $`\gamma`$ small enough to absorb the number of such $S$, using $`\sum_{s\le\gamma n}\binom{M_0}s\le\exp(O(\gamma\log(1/\gamma))n)`$. Markov gives simultaneous exponentially small norms, still after a polynomial list of functions $F$. This permits choosing $S$ after seeing every row and sign.

Use the following functions indexed by the number $k$ of minus positions in a word,
```math
 F_k(x)=\binom Nk^{-1/2}
      \left((-1)^{\sum_{i\in R}g_i(x)}\right)_{|R|=k},\qquad
 V(x)=\bigoplus_{k=0}^N\sqrt{p_k}\, F_k(x),\qquad
 p_k=\frac{\binom Nk u^{2k}}{(1+u^2)^N}.
```
Every $`F_k`$ has norm one and $`\sum p_k=1`$. Thus the band in (3) has exponentially small norm **simultaneously at every angle**. By cancellation the defect of a contraction or its adjoint is at most twice this. For an individual source clause the failure projection vanishes unless the local pattern is forbidden. There it replaces three sites by a fixed unit vector times a scalar of absolute value $`\sin^3\theta`$. Apply (9) also with $`F_k`$ on the remaining sites multiplied by the indicator of that pattern, unioning over every possible triple and sign before choosing $B$. This gives the factor $`O(u^3)`$ in (4). For nonsource clauses the defect vanishes exactly.

## Bounding the length of the second vector

A norm bound only on average over planted words could miss a reader choosing its attempts according to the signs. We need high probability for the original history, on a fixed input family.

Write $`\mathcal B`$ for the row ball in (2). For each fixed power $K$, except with probability $`O(n^{-K})`$ on the no-short-dependency event, **each** $`F_k`$ has a set of row indices $I$ of bounded size such that
```math
 T_{\mathcal B}(F_k)
   =\mathbb E_x[w(x)F_k(x)\mid B_I x=B_I x_*] + O(n^{-1/16}) \qquad (10)
```
in norm. The size bound may depend on $`K,A`$. The set can vary with $k$. We give the proof because it allows arbitrary deterministic field gates.

Fix one function and increase $K$ to pay for a polynomial union bound. Choose a sufficiently large **constant** $L$. By (9) the contribution from degrees $`|Y|\gt L`$ is at most $`n^{-1}`$ with the required probability. Indeed through $`\sqrt n`$ the base in (6) is at most $`Cn^{-1/4}`$, then the tail is exponentially small in $`\sqrt n`$. Below we permit deleting any terms with $`Y\subseteq I`$ from this estimate when $I$ depends only on $B$ and the history, independently of $`x_*`$. After the average over $`x_*`$ the deleted terms contribute nonnegative squares.

For $`a_Y=\|\widehat{wF_k}(B^\top Y)\|^2`$, first expose the full rows in a bounded set $I$. Conditional on those rows, (5) on the fresh part and (8) give
```math
 \mathbb E \sum_{\substack{|Y|\le L\\Y\not\subseteq I}} a_Y
 \le 2^{|I|}(1+o(1))\sum_{j=1}^L(C\sqrt{j/n})^j
 =O_{|I|,L}(n^{-1/2}).
```
Here each total image has weight at most $`3L`$. The already exposed rows only translate the required fresh image. For a sequence of $d$ subsets of size at most $L$, each adding a new index, the expected sum of their products of $`a_Y`$ is at most $`(C_{d,L}n^{-1/2})^d`$. Condition on all earlier choices' rows in the sum, one step at a time. If no $I$ of size at most $`dL`$ reduced the remaining sum to $`n^{-1/4}`$, the sum of products would exceed $`n^{-d/4}`$. Choose $d$ sufficiently large and apply Markov. Take the first successful $I$ in a fixed order.

The remaining terms of degree at most $L$ are a vector polynomial in the bit signs of $`x_*`$ of Walsh degree at most $`3L`$. Its squared mean norm in the sense of $`\mathbb E\|\,\cdot\,\|^2`$ is at most $`n^{-1/4}`$ by orthogonality. Bonami's moment bound raises this to the required probability at threshold $`n^{-1/16}`$. For completeness at moment $`2j`$, a real scalar polynomial $p$ of degree $l$ has $`\|p\|_{2j}\le(2j-1)^{l/2}\|p\|_2`$. Split off the last sign as $`a\pm b`$. The average of the two powers is at most $`(a^2+(2j-1)b^2)^j`$ by comparing binomial coefficients, pairing consecutive factors in $`\binom{2j}{2i}/\binom ji`$. Apply the triangle inequality in $`L^j`$ and induct on the number of signs. A second triangle inequality on the sum of squares gives the vector version. Taking $j$ large and fixed suffices.

All subsets of $I$ occur in the ball for sufficiently large $n$. Their characters sum to $`2^{|I|}{\bf1}_{B_I x=B_I x_*}`$, giving (10).

### Where the norm is lost

In the conditional mean in (10), $w$ has mass within $`\exp(-\Omega(n))`$ of one. After normalization, away from the at most $`3|I|`$ touched sites, any one or two source bits are uniform to exponentially small error. To see both assertions expand the conditioning indicator into its characters and apply (7). For the source alone these are exact assertions.

Take two independent words $`x,y`$ with this conditional weighted law. Put $`d_0`$ equal to the Hamming distance between $`g(x)`$ and $`g(y)`$. On the public body
```math
 \mathbb E\min(d_0,N-d_0)\ge c_2 N/t . \qquad (11)
```
Here is the count on the actual wires. The field degree is $n$. Let $J$ be the sum over the $`n^2`$ basis products of the number of their nonzero output coordinates. Thus $`n^2\le J\le n^3`$. Each call to `times` uses $`n^2`$ ANDs and $J$ XORs. Including hashes, history, tag and comparison, $`N=O(tJ)`$ with an absolute constant. In the **first** call the operands are both the source, and a partial sum is updated by $`x_i x_j`$. Outside the touched sites the update bit differs between $x$ and $y$ with probability at least $`1/3`$ for large $n$. This works also for $`i=j`$.

The total weight of all updates involving the bounded set of touched sites is $`O(|I|n^2)`$, while $`J/n^2`$ tends to infinity in the stated field tower. To see this, in doubling the degree from $l$ to $`2l`$, low-low and both mixed quarters repeat the old support count. The high-high quarter contributes another old count plus at least $`l^2`$ from the nonzero lower half, since the tower constant is nonzero. Thus $`J_{2l}\ge4J_l+l^2`$.

Whenever the update bits differ, precisely one of the old and new partial sums agrees across the two words. Discard the initial constant at each output by ignoring its first update. Each named wire occurs in at most two remaining consecutive pairs. These expected counts imply (11). On the source alone, take $`t=1`$. Two distinct untouched positions differ in their agreement status with probability $`1/2`$, giving (11) by counting pairs.

For $`1\le k\lt N`$, form a uniform $k$-set by reserving a uniform pair, choosing $`k-1`$ other positions and including one fair member of the pair. If the pair straddles the difference set the parity is odd with probability $`1/2`$. Therefore the squared norm of the mean under that conditional probability of $`F_k`$ is at most
```math
 1-2\mathbb E\frac{d_0(N-d_0)}{N(N-1)}\le 1-c_2/t .
```
The possible different $I$ for different degrees cost nothing. Absorb the error in (10), and bound the degree $N$ component before its binomial weight by two in norm. The normalized vacuum component is exact. Since $`p_N\le 2^{1-N}(1-p_0)`$ for $`u\le1`$, summing the weighted squares proves (4) for sufficiently small absolute $`c_1`$.

## Passage to the actual experiment

To fix the source, for every prescribed power take $A$ sufficiently large. The contribution of widths above $`A\log_2 n`$ to forcing for a singleton is bounded by the geometric tail of $`2^{-m}`$. Divide by the original forced mass, at least $`3/(32q)`$, also when transferring the other failure estimates from the independent experiment. This loses only a polynomial factor. We estimated intersections with full rank and no short dependency. Both rank conditions hold with probability tending to one and a full rank source has the same forced mass for every $`x_*`$. Hence some fixed sources satisfy all requirements with arbitrarily high inverse-polynomial accuracy. A diagonal choice gives one sequence with negligible exceptional mass. Equivalently fix the constants in (4) as above and average the actual exceptional mass over the good sources. For every power this same average is bounded by that inverse power for all sufficiently large sizes. Choose a source below twice the average at each size. The choice is existential. None of the algorithms need to recognize this sequence.

For a succession of $T$ contractions with drift at most $`\eta`$ in (4), the unnormalized pass branch satisfies
```math
 a-T\eta\le \mathop{\rm Re}\langle\phi,v\rangle \le \|\phi\|\|v\|.
```
This uses the adjoint at each step and the fact that the current norm is at most one. For $`T\le\exp(cn)`$, $`Nu^2\le cn`$, we have $`a\ge\exp(-cn/2)`$. For one clause at a time the factor $`u^3`$ in (4) gives $`T\eta\le aD/4`$ even at arbitrarily small positive angles, since $`1-a^2\ge u^2/2`$. For the general band estimate use $`u\ge\exp(-cn)`$. The elementary estimate
```math
 a^2(1-D/4)^2\le(1-D)\|v\|^2
 \quad\Longrightarrow\quad a^2\le(1-D/2)\|v\|^2
```
proves (1) because $`\langle G,v\rangle=a`$ in the true trial. Such a branch has a wrong component even **after** exact conditioning on every pass. Ordinary amplification of its success flag preserves that component in the conditional state.

For the gap on the true trial, remove the projection of $`\phi`$ on $G$. The norm remaining is at least $`a(1-\|\phi\|)\ge aD/2`$ by the vacuum overlap. Its energy is at most the number of clauses times the squared one-clause defect. The Rayleigh quotient is exponentially small, using the same bounds on $`a,D`$ and the $`u^3`$ factor. On the false trial use $`\|\phi\|\ge a`$ directly. This proves the spectral statements. They do not presuppose that a small gap is by itself a runtime lower bound.

For $`Nu^2\gt cn`$ the ground component is conserved exactly whenever it exists. A branch preparing the true target with constant conditional fidelity has probability at most a constant times $`a^2`$. A capped repetition pays this probability, and the usual rotation through $L$ amplification rounds can multiply the starting success probability by at most $`(2L+1)^2`$.

## Direct checks and limits

The [executable control](../experiments/rotating_the_public_clauses_before_a_forced_reply.py) has two parts.

1. On three source names, use one ordinary sweep of the source tests. Record each rejection coherently. On all passes, a source word also passing the hash and the original verifier supplies its indicated answer. Otherwise a fresh coin answers. At width zero the complete inverse is applied on every path for all 1024 masks and both polarities. With $`p_x`$ the unnormalized all-pass probability of measuring $x$, the clean coefficients on a general seed are $`p_x`$ on each verified survivor's tag and zero elsewhere. This follows by inserting the hash predicate before answering. The failures cancel against their coin phases. The script sums the exact occupancy law over all widths for a singleton and three one-hot witnesses and also runs a contradiction. At $`u=1/2`$, the three-word control has conditional correlation about 0.33016945 and unconditional clean verified probability 0.04140223. The contradiction passes the source sweep with probability about 0.82444834 and yields no verified coefficient.
2. At eight source names use cyclic triples with offsets zero, one and three. From the signed rows elimination finds word 137. On 4103 names, 16426 proper rows including the padded pins, test widths zero and two and both polarities on both answer trials. The sparse public print and its complete lift agree on the intended sign. The possible $`8\binom{4103}3=92029206808`$ slots are counted by their layout and disabled defaults. For each of the 256 source words evaluate every actual gate. Pairwise overlaps $`(\cos\theta)^{d_0}`$ give the Gram matrix of the tilted completions. On one forbidden pattern both contributing source triples agree, so the energy uses the corresponding principal submatrix times $`\sin^6\theta`$. This avoids constructing a dense vector of dimension $`2^{4103}`$. Test cancellation on 136 combinations of radius and nonempty tested set. With width zero, polarity zero, slope $`1/128`$ and radius one, the false trial has squared normalized vacuum overlap 0.930013 and Rayleigh quotient about $`2.51\cdot10^{-12}`$. The true trial gives 0.931529 and $`1.52\cdot10^{-12}`$. These are finite checks on a different small matrix from the random existence proof.

[RotatedClauseShell](../lean/RotatedClauseShell.lean) checks the band width, exact cancellation by involution, contraction defect, telescoping and final scalar fidelity estimate over realified spaces. The random matrix, norm concentration, physical representation and complexity arguments are handwritten.

The adjacent-field comparison was with local consistency for random XOR and low-degree pseudoexpectations. [Schoenebeck, December 2008 full version, Theorem 12](https://schoeneb.people.si.umich.edu/papers/LasserreNew.pdf#page=8) concerns the random XOR-implied constraint law and the Lasserre hierarchy. Here the complete deterministic tag gates, the forced conditioning, the unique planted signing and the norm in (4) require separate arguments. The [local rewinding result](rewinding-clause-prefixes.md) requires intermediate subspace measurements with a surviving fraction in every relevant direction. Rewinding into other subspaces, changing angle inside the attempt and reading incomplete filters can all change this calculation. Priority for the combined statement remains open.

**What remains.** The fixed-angle ground-state accuracy promise fails on these inputs. A weak positive difference of two inaccurate pass probabilities would already be useful and (1) alone cannot rule it out. A reader may use the full public source to change its operation. Indeed the Gaussian reader recognizes the four forbiddances per triple, solves for the unique assignment, checks the source and hash, and returns $`z+h\cdot E(x)`$ on survival. It is exact on the forced histories here and has an ordinary reversible implementation with a polynomial clock. This bypass is part of the test. No uniform per-source advantage on all satisfiable proper formulas has been established.
