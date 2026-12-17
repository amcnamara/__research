# Aligning private signs before averaging a reprinted address

December 17 UTC · BIAS · r1877 · family 947.

**Conditional transfer.** The genuine measured response can have zero signed correlation with the old word at **every** setting of some extra measurement coefficients. Test instead whether the relevant frequency moves by one unknown parity of private coefficients per measured site. Inverse-polynomial mean squared correlation at these moving frequencies suffices for verified randomized search with logarithmically many copies of each raw bit. The private groups can have polynomial size and the frequency can move through exponentially many values. There is no common sign requirement, and the proof does not guess all the parities.

The missing operation is producing this moving correlation on every sufficiently large unique source. An uncontrolled common coefficient can make the premise true for every possible word simultaneously. The restriction on sharing is substantive.

## Actual signed reprints

Take $`c=1`$ in the [genuine signed family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Fix a unique proper source on $n$ raw bits with unknown solution $x$. Append $R$ equal copies per raw bit, with the ordinary proper padding and uniquely pinned auxiliaries. Write $`N=nR`$ and let $X$ be the vector on the copies. Use two private measurement chains of the first root bit. Fix their uniform base coefficients just as in the [joint reprint test](how-much-of-an-address-survives-pooling-the-reprints.md#two-shifts-at-one-measured-bit).

For each choice of binary rows $u$ of length $N$ and $v$ of any prescribed polynomial length, add $u$ to the first chain on the copies. Add $v$ to **both** chains at the same designated old sites. Sites used for $v$ may include the copies and one may add enough proper pinned sites before the polynomial padding. These are coefficient changes. Recompile the signed copy and XOR clauses and all downstream gates. The displacement from the base address $y$ is just $`u\cdot X`$ on the first bit. Unconditionally each individual print retains the generator law for uniform base rows. All costs use arity polynomial in $n$.

Fix the public generator data before these shifts. Let $`S_{u,v}(b)`$ be a bounded signed score of a pure cut parity at proposed displacement $b$. Use the [two-score convention](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) with test sign positive on agreement, and zero for a failed trial including failed distinctness. The chooser sees only the proper signed input. Allow any polynomial computation on it. Common early coordinates cancel on the pair, so given a guess for $y$ one evaluates both signs on the late gates. One may also test a generator computation using its own layout as an intermediate operation in the search reduction. Such a test does not give a reader of arbitrary received formulas.

Let
```math
 f_v(u)=\mathbb E[(S_{u,v}(0)-S_{u,v}(1))/2],\qquad
 \widehat f_v(a)=\mathbb E_u f_v(u)(-1)^{a\cdot u}.
```
Use fresh late and caller randomness. The true minus shared fair score conditional on $v$, averaged over $u$, is $`\widehat f_v(X)`$. All Walsh averages below use uniform independent inputs except for explicitly paired evaluations. It is enough to sample a bounded variable of mean $`f_v(u)`$, including zeros on failure. The same argument applies directly to any bounded response available in this way.

For each active index $i$ prescribe a public group $`J_i`$ of coordinates of $v$. First take disjoint groups. A compatible binary matrix $B$ has row $i$ supported in $`J_i`$. It need not be supplied, uniquely defined or of low rank. Here is the test on one frozen base with the correct guesses, for a known $`0\lt\delta\le1`$,
```math
    \text{there exists a compatible }B\text{ such that }
    C(X,B)=\mathbb E_v \widehat f_v(X+Bv)^2\ge\delta . \qquad (1)
```
The parameters used below are
```math
 p=\delta^3/512,\qquad L=2\lceil\log_2(2/p)\rceil,\qquad
 T=40L+32,\qquad R\ge 2T+1 .
```
Take a polynomial $R$, for example the lower endpoint. Require a fixed inverse-polynomial $`\delta`$ in **raw** length and an inverse-polynomial fraction of base freezes meeting (1) on all sufficiently large unique inputs with these choices. The premise is on the probabilities after applying all failure rules. Under this premise $`\mathrm{NP}=\mathrm{RP}`$.

The claim uses a classical ingredient twice. The [Goldreich–Levin list guarantee](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) in the [existing bounded-response form](recovering-the-old-word-from-shifted-address-pairs.md) finds all Walsh coefficients of magnitude at least $`\theta`$, with probability at least $`3/4`$ and polynomial cost in dimension and $`1/\theta`$. Fresh bounded responses replace exact signs by randomized rounding. One can cap the returned list at $`2^{\lceil\log_2(32/\theta^2)\rceil}`$ or smaller by estimating candidate means with fresh samples and retaining only magnitudes above half threshold. On the simultaneous accuracy event with error at most $`\theta/4`$, Parseval permits at most $`16/\theta^2`$ survivors. The two failure budgets can be made smaller than $`1/4`$ in total. We use the latter cap rounded to a power of two.

## Get one partial report

Define a paired response, evaluating twice independently at the **same** side row,
```math
 H_d(v)=\mathbb E_u f_v(u)f_v(u+d).
```
For any matrix $M$ of the same shape and binary word $a$,
```math
 \mathbb E_d (-1)^{a\cdot d}\widehat H_d(M^{\mathsf T}d)
  =\mathbb E_v \widehat f_v(a+Mv)^2=C(a,M). \qquad (2)
```
Indeed $`u,u+d`$ are independent uniform rows when averaging over $d$. The character with frequency $`a+Mv`$ splits as the product of the characters on those rows. The direction $d$ acts on the active row only. [Lean 4.19](../lean/AligningPrivateAddressSigns.lean) checks the unnormalized identity under the character and transpose hypotheses, with three declarations at trust zero and only standard axioms.

Draw $d$ uniformly. On at least a $`\delta/2`$ fraction of draws, $`|\widehat H_d(B^{\mathsf T}d)|\ge\delta/2`$ by (1) and (2). Run the list operation on $v$ at threshold $`\delta/2`$. Guess one output uniformly from a list padded to a power of two at most $`128/\delta^2`$, using zeros as default. The chance of obtaining the correct side frequency is at least $p$. On that event the restriction of the answer to $`J_i`$ equals row $i$ of $B$ whenever $`d_i=1`$, by disjointness. Return this partial report on the support of $d$. The caller knows the domain, with no indication whether it is correct. The probability bound is unconditional over all domains. Outside success anything can be reported, depending arbitrarily on the domain.

## Filter on agreement with one draw

The overlap comparison in [Impagliazzo, Jaiswal, Kabanets and Wigderson, STOC version, Theorem 1.3](https://www2.cs.sfu.ca/~kabanets/papers/IJKW-stoc.pdf#page=3) suggested using direct products. Here every domain is an independent Bernoulli subset rather than a fixed-size query, the alphabets may be very large, and we have one sampled answer per domain draw. We give the needed calculation including errors and the cost of rejection.

Choose one report as the reference. Analyze the event that **all** its reported symbols are correct, of probability at least $p$. Keep subsequent independent reports exactly when they agree with the reference everywhere the domains overlap. A correct reference accepts with probability at least $p$ since every correct report passes.

Fix one subsequent report with $j$ wrong entries. To keep it, a correct reference must omit every one of these entries. Conditional on correctness this costs at most $`2^{-j}/p`$. For a fixed correct reference write $`\mathbb E_{\rm keep}`$ for expectation under the accepted law and $E$ for the number of wrong reported symbols. Averaging over correct references, and paying the second factor $`1/p`$ for conditioning on acceptance, gives
```math
 \mathbb E_{\rm ref}\mathbb E_{\rm keep}(E-L)_+
 \le \frac{1}{p^2}\sum_{j\gt L} 2^{-j}
 = \frac{2^{-L}}{p^2}\le\frac14 .
```
For the inequality use the tail sum. For each threshold $j$ every report with at least $j$ errors has conditional pass probability at most $`2^{-j}/p`$ over the reference. Consequently at least three quarters of correct references give $`\mathbb E_{\rm keep} E\le L+1`$.

Fix such a reference. Let $I$ be the coordinates present with conditional probability below $`1/8`$. On at least half the accepted draws, at most $`|I|/4`$ of these coordinates are present. Unconditionally that event has probability at most
```math
 (2^{1/4}\cdot 3/4)^{|I|}\le 2^{-|I|/8}
```
by applying Markov's inequality to two to the negative number present, since the original domain bits are independent fair bits. Therefore $`|I|\le 8\log_2(2/p)`$. Also at most $`32(L+1)`$ coordinates have conditional probability above $`1/32`$ of a wrong reported symbol. Off these two sets the true symbol has probability at least $`3/32`$ and all wrong symbols together at most $`1/32`$, counting absent coordinates as neither.

Collect $`s=\lceil512\ln(16N)\rceil`$ accepted reports, with a hard cap of $`\lceil4s/p\rceil`$ attempts. The shortfall probability is at most $`\exp(-9s/8)`$ by the binomial lower tail. For the first $s$ successes in an unlimited independent sequence, each good coordinate has probability at most $`\exp(-s/512)`$ of a tie or loss against all wrong symbols combined, by the bounded sample mean inequality with range two. Union bound these errors and the shortfall. Take the most frequent observed value separately at each position, using any default on an empty vote. No enumeration of the alphabet is needed. With probability at least $`p/2`$ from the original reference choice, the estimated matrix $`\widetilde B`$ has at most $T$ incorrect rows.

## The second paired test

Take fresh calls to estimate the bounded function
```math
 D(d)=\mathbb E_v H_d(v)(-1)^{d\cdot\widetilde Bv}.
```
By (2) its Walsh coefficients are nonnegative. Let $W$ be the unknown erroneous row set. At each $v$ the word $`X+(B+\widetilde B)v`$ differs from $X$ only in $W$. Consequently
```math
 \sum_{a:\ \mathrm{supp}(a+X)\subseteq W}\widehat D(a)
 =\mathbb E_v\sum_{a:\ \mathrm{supp}(a+X)\subseteq W}
       \widehat f_v(a+\widetilde Bv)^2
 \ge C(X,B)\ge\delta .
```
At least one of at most $`2^T`$ frequencies reaches $`\delta 2^{-T}`$. Use the list operation at this threshold. For each candidate take a majority of the $R$ copies of each bit and verify on the original source. The guaranteed frequency returns the true word even though its location within this set is unknown and the coefficient at $X$ itself can vanish.

Each paired estimate uses two independent reprints. Make at most $`1+\lceil4s/p\rceil`$ list calls in side dimension at threshold $`\delta/2`$, then one in active dimension at threshold $`\delta 2^{-T}`$. The last threshold is inverse polynomial since $`T=O(\log(2/\delta))`$. The exponents can be very large. One trial on a successful base and correct guesses succeeds with probability at least $`3p/8`$. Try all $`2^{26k}`$ possible base measurements, with $k$ the outer power parameter, for each fresh freeze. Include every verification even on a bad freeze or reference. Each operation has a polynomial cap also on incorrect guesses and unpromised inputs. Use the [ordinary isolation, padding and verification step](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word). Polynomially many trials suffice at the stated probabilities with no acceptance on an unsatisfiable input.

A fixed number $b$ of colors also works. Require a given partition into $b$ classes within which side groups are disjoint. For each class in the first test restrict $d$ to that class, keeping $u$ fully uniform. At the true side frequency the average signed by $X$ is now the average square of the partial Walsh coefficient in that class. For each $v$ this dominates the full square by Cauchy–Schwarz over the remaining coordinates. Use independent references, combine estimates, and take $`bT`$ and repetition length at least $`2bT+1`$ in the final test. This costs joint success at least $`(p/2)^b`$ before the last list call.

## Why private groups and copies matter

For one shared side bit allow $`Bv=vX`$. The constant response $`f_v(u)=1`$ meets (1) at level at least $`1/2`$ for **every** possible word, using a different compatible matrix for each. Even with disjoint groups, without copies a constant response can meet (1) on all words of weight at most $h$ at level $`2^{-h}`$. For each word take its ones as the positions using one private bit each. At $h$ of order $`\log n`$ this can give more candidates than any polynomial. These limitations concern the test alone. The full signed formula still allows direct inspection.

At the other extreme take the planted response
```math
 f_v(u)=a\,{\bf1}_{v\ne0}(-1)^{v_1+(X+v)\cdot u}
```
for side length $N$. The original coefficient $`\widehat f_v(X)`$ vanishes at every $v$. With the identity as $B$ its moving square is $`a^2(1-2^{-N})`$. Directly
```math
 \widehat H_d(y)=a^2(-1)^{X\cdot d}
                  \big({\bf1}_{y=d}-2^{-N}\big).
```
The missing zero setting is counted as a loss.

The [finite check](../experiments/aligning_the_signs_of_private_address_reprints.py) uses $`a=1/8`$ and the publicly pinned $`X=10`$ on four old positions. Add $`u+v`$ and $v$ to the two chains. All $`256`$ combinations verify on the $`2{,}121`$ proper old clauses. At each root use the exact response of the [eight-choice diagonal test](how-much-of-an-address-survives-pooling-the-reprints.md#signed-checks), summing every choice of the small mask. This part reuses the checked layout and table. In the [numbered control](the-sign-left-after-aligning-rotations-of-an-address.md#signed-check-and-limits) the four print shifts correspond to $`(u,v)`$ equal to $`(2,0),(2,3),(4,0),(4,6)`$ here. The new caller uses the old pins and the first side bit to choose its orientation. The two zero cases contribute nothing. The direct sum is zero, (1) gives $`15/1024`$, and all side and second-test coefficients match (2), including all $`16`$ diagonal estimates.

A separate filter has six positions, three-bit symbols and four possible replies per domain. Under the exact accepted law all $`98`$ correct references out of $`256`$ lead to the right votes and the other $`158`$ lead to errors. All conditional tail tests pass. With three copies per raw bit on two bits, each of six choices of a faulty group admits an example where the desired coefficient vanishes while a single neighbor of mass $`1/2`$ returns the correct two-bit word. With a common side bit the same fixed response passes for all $`64`$ possible six-bit targets.

Directly reading the pins is cheaper on the printed control. On general unique sources the alignment could cost as much as finding $x$ itself. In particular the [equalized signed response](one-public-parity-law-with-equal-gain-at-every-legal-address.md) can agree at both proposed displacements, giving $`f_v=0`$ regardless of the private groups.
