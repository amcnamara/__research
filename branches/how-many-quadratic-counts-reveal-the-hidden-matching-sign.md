# How many quadratic counts reveal the hidden matching sign?

On the [same labelled matching cut](learning-one-long-parity-at-a-colored-matching-boundary.md), exact quadratic counts permit a **two-call coherent decision**. With no observations and all quadratic queries allowed, the minimum worst-case number of calls to recover the sign exactly is as follows.

| Reader | Even width | Odd width |
|---|---|---|
| Deterministic | 3 for $`m\ge6`$ | 4 for $`m\ge9`$ |
| Coherent | 2 for $`m\ge1024`$ | 2 for $`m\ge1024`$ |

The two-call constructions already work at even widths from four and odd widths from three. These are sign costs. For bounded error or the two physical names, the gain depends on precision. An inverse polynomial tolerance buys at most a polynomial factor over [arbitrary parity counts](learning-one-long-parity-at-a-colored-matching-boundary.md#why-classical-samples-change-the-exponent) on this family.

## Which count is being given?

Use f705e0a0 unchanged. There are $m$ binary data values, a guard and $2(m+1)$ crossing colors in the connected linear three-cycle construction with $162(7m+2)$ labelled edges before the last split. On the right, one word has $(g,x)=(0,0)$ and the live words have $g=1$ and $`a\cdot x=d`$, once each. The private support $a$ belongs to the set $A$ of words of weight at least $`\lceil m/2\rceil`$ and $d$ is a private bit. Give the same public cut, left side, sizes, defaults and small marginals as before. The left has one default and two live words with $x=0$. Equality on the cut gives the respective marker counts $(1,2)$ and $(1,0)$ for signs zero and one.

Each query names binary forms and takes the XOR of a linear form and at most $r$ products of two linear forms. An affine constant merely flips a known sign. This includes doing the same on the right color incidences themselves. With guard fixed, each such incidence is constant or a data bit in a known orientation. Every data bit has an exposed incidence. Give the live signed mean for the named polynomial $q$,
```math
 F_q=2^{1-m}\sum_{a\cdot x=d}f(x)
     =\widehat f(0)+(-1)^d\widehat f(a),
 \qquad f(x)=(-1)^{q(x)},\qquad
 \widehat f(b)=2^{-m}\sum_x f(x)(-1)^{b\cdot x}.
```
The last equality for $`F_q`$ uses the affine indicator. The default contribution to an unconditional count is public. For exact calls use XOR into a signed binary register containing $`2^{m-1}F_q`$ in two's complement with $m+1$ bits. For tolerance $`\epsilon`$ use a fixed table of dyadic approximations within absolute error $`\epsilon`$ on $`F_q`$, with polynomial word length sufficient for exact values and the known tolerance. This corresponds to error $`\epsilon/2`$ on the even fraction or $`2^{m-2}\epsilon`$ on the even count. Grant the coherent reader reversible access to this same table.

No query here reads an internal assignment. As [one specified ordered link](learning-one-long-parity-at-a-colored-matching-boundary.md#the-written-input-escape) already gives $d$, the written instance remains easy. There is no assumption of a cheap quadratic count service for general matchings.

## The translated product test

The polar form of $q$ is alternating of rank $`2h\le2r`$. Each product contributes rank at most two. Eliminate any pair with polar pairing one by splitting off its span and taking the orthogonal complement, then repeat. In these coordinates $q$ is the sum of $h$ disjoint products plus an affine polynomial, because the remaining difference has zero polar form. The radical coordinates give a single frequency. For each product the normalized two-bit transform is $`(-1)^{uv}/2`$ at frequency $(u,v)$. Thus the support of $`\widehat f`$ is an affine space of dimension $2h$, and on it the coefficients have amplitude $`2^{-h}`$ with signs given by a quadratic with nondegenerate polar form on the directions. The baseline $`\widehat f(0)`$ is computable in polynomial time. This is the quadratic Walsh spectrum calculation, also covered by [Carlet, Theorem 4](https://www.math.univ-paris13.fr/~carlet/chap-fcts-Bool-corr.pdf#page=70).

To probe a block $c+U$ of dimension $2h$, choose a basis of $U$ and call its evaluations on $x$ the columns $u,v$ of $h$ bits each. Write the coordinates of $a+c$ in this basis as $`(\alpha,\beta)`$ when they exist. For an invertible binary $h$ by $h$ matrix $B$ ask
```math
 q_B(x)=c\cdot x+u^\top B^{-1}v .
```
The residual after subtracting the public baseline vanishes outside the block. Inside it the residual is
```math
 2^{-h}(-1)^{d+\beta^\top B\alpha}.
```
Indeed summing over $u$ forces $`v=B\alpha`$. This uses the [inner product character](reading-inner-product-from-one-protected-regular-syndrome-bit.md#linear-syndromes-on-one-regular-matrix) with the translation paid in the address.

For $`h\ge2`$ use $B=I,J,I+J$. Take $J$ block diagonal with two-bit maps $`(x,y)\mapsto(y,x+y)`$ and, for odd $h$, one three-bit map $`(x,y,z)\mapsto(y,z,x+y)`$. Each is invertible and has no nonzero fixed vector. Multiply the three residual signs. The phases involving $a$ cancel, leaving $(-1)^d$. A miss costs just the first call. On a known occupied block, tolerance strictly below $`2^{-h}`$ suffices for that sign product. To detect occupancy too, use strictly less than $`2^{-h-1}`$. A singleton block takes an ordinary linear count.

## Rank, tolerance and samples together

Give $s$ independent classical live rows $X$ with $`0\le s\le m-10`$. For $`0\le\epsilon<1/2`$ put
```math
 R=\max\{h\in\mathbb Z_{\ge0}: h\le r,\quad 2h\le m,\quad 2^{-h}>\epsilon\},
 \qquad M=\max(1,2^{m-s-2R}).
```
Worst-case call counts are $`\Theta(M)`$ for randomized classical decision and $`\Theta(\sqrt M)`$ for coherent decision with error at most $1/3$. The same orders hold for returning the two physical names to variation $1/4$. At $`\epsilon\ge1/2`$ neither guarantee is possible in this sample range, even with unrestricted calls.

**Upper bound.** Use elimination on $`Xb={\bf1}`$. As in the [parity reader](learning-one-long-parity-at-a-colored-matching-boundary.md#algorithms-at-the-same-cut), dependence has probability below $`2^{s-m+1}`$. Otherwise the space has dimension $m-s$. Use parallel blocks of dimension $2h$ indexed by the remaining free bits, with $h$ largest subject to $`h\le r`$, $`2h\le m-s`$ and $`2^{-h}>2\epsilon`$. Replace $h=1$ by zero. There are at most $32M$ blocks, since the tolerance step drops at most one level, skipping one drops at most one more and rounding the dimension costs at most a bit.

For $`s>0`$ a hit means sign one and sign one guarantees a hit. For $s=0$ use the product test to recognize a hit with negative sign. Eligibility of other block members is irrelevant. This leaves zero or one marked block. Scan or use [Grover search](https://arxiv.org/abs/quant-ph/9605043) with reversible elimination and thresholding, computing then uncomputing the predicate. Scan fewer than sixteen blocks directly. Otherwise the same eight verified attempts as in the parity reader suffice, keeping total decision error below $1/16$. Each call needs polynomial surrounding work.

**Lower bound.** Choose $a$ uniformly in $A$, $`D=|A|\ge2^{m-1}`$. Under either sign the joint density of $a,X$ with respect to counting on $A$ and uniform rows is $`2^s[Xa=d{\bf1}]/D`$. The marginal sample variation between signs is at most $`\sqrt{(2^s-1)/D}`$ by the pair moment calculation in f705e0a0. For $`h>R`$ the adversary can always return the public baseline. For smaller $h$ give exact answers. A name can now differ from the all-baseline oracle on at most $4^R$ supports. In a reference run conditional on $X$, sum the probability on changed names over $a$. The sum is at most $4^R$, including coherent query weights. Hence the actual joint expected weight is at most $p=2^s4^R/D$ at each reference step. This argument charges arbitrary correlations between the observations and query addresses.

Couple to the reference until a hit, or use the [quantum hybrid bound](https://arxiv.org/abs/quant-ph/9701001) with a reference prefix and real suffix, charging twice the square root of changed weight in norm per step. Cauchy–Schwarz and the triangle inequality bound output variation between signs by
```math
 \sqrt{(2^s-1)/D}+
 \begin{cases}
  2Tp&\text{classical},\\[0pt]
  4T\sqrt p&\text{coherent}
 \end{cases}
```
after $T$ calls. The first term alone is below $1/7$, so the constant lower bound also holds for large $p$.

For $`\epsilon\ge1/2`$ partition $A$ as evenly as possible into $`A_0,A_1`$ and restrict sign $d$ to uniform supports in $`A_d`$. Return the baseline for all positive ranks. At a linear frequency in $`A_j`$, return the midpoint of the baseline and its exceptional reply under sign $j$. Use the baseline elsewhere, applying any public sign flip. One table serves both groups. With $`|A_j|\ge D/3`$ the sample variation is at most $`\sqrt{3(2^s-1)/D}<1/7`$ by comparing each group to uniform rows.

**Physical cost.** The [original lift and thermal estimate](learning-one-long-parity-at-a-colored-matching-boundary.md#the-physical-two-name-law) apply unchanged. At the floor the XOR-one probabilities are $2/3$ and zero with a fair first name. At repetition $2N+31$ for $N$ free bundles and $`0\lt w<2^{-7}`$, off-floor mass is below $`2^{-217}`$. Thus variation $1/4$ sampling forces output separation above $1/7$. Conversely sign error $1/16$ suffices by using a fair first bit and a uniform trit for the two-to-one choice on sign zero. Four rejection attempts add at most $1/256$ error.

## Exact deterministic depth without samples

Allow every quadratic. The three tests suffice in even dimension. In odd dimension try two complementary affine hyperplanes of dimension $m-1$, stopping at the first miss on the first plane and spending three calls on the other if needed. This gives at most four calls.

For the lower bound subtract the known baseline in every response. Each query has a public affine support with a fixed nonzero magnitude and a quadratic sign on that support. In even width put $G$ equal to the whole cube. In odd width every support is proper. Force a miss on the first query by taking $G$ to be an affine hyperplane disjoint from its support. We show that **two further queries cannot suffice on $`A\cap G`$**, including when the algorithm knows $G$.

Any degree at most three identity on $`A\cap G`$ holds throughout $G$ in the claimed width ranges. Extend from affine coordinates to the cube and multiply the difference by the indicator of $G$. This polynomial has degree at most three in even width or four in odd width. It vanishes on the ball about the all-ones vector of radius $`\lfloor m/2\rfloor`$. After translating the center to zero, evaluation on subsets up to that size determines every multilinear coefficient by inclusion and exclusion. In particular $`A\cap G`$ is nonempty. On any hyperplane $H$ of $G$, an identity of degree at most two on $`A\cap H`$ holds on $H$ by one further linear indicator.

Set $`g=\dim G`$. A full support on $G$ must equal $G$ since the maximum rank is $g$. A quadratic sign with nondegenerate polar form in dimension $g$ cannot be constant on a hyperplane. Its directions would be contained in their own orthogonal complement and hence have dimension at most $`g/2\lt g-1`$.

* If the next support misses part of $G$, force a miss on a hyperplane $H$ of $G$ disjoint from it. Both signs are still possible at every support in $`A\cap H`$. The last query must cover all of $`A\cap H`$ and its dual sign must be constant there. Otherwise a miss or two opposite signs give identical transcripts. Apply the preceding identities to the affine membership equations and to an extension of the dual sign exponent. The last support contains $H$ and its dual sign is constant on $H$. Its dimension is even, at least $g-1$ and at most $g$, so $H$ is a forbidden constant hyperplane.
* If the next support is full on $G$, take the branch with positive residual. It fixes $d=b(a)$ where $b$ is that dual quadratic exponent on $G$. A partial last support would force $b$ constant on $`A\cap H`$ for a hyperplane of misses, again impossible. A full last support with dual exponent $b'$ gives just the bit $b+b'$. To determine the nonconstant $b$ from this one bit requires an identity or a flip on the two possible outputs, so $b'$ would be constant on $`A\cap G`$ and hence on $G$.

These lower bounds are for exact sign recovery. At widths three, four and five a complete finite search instead gives depth two.

## Exact coherent readers

For even width, use two branches in equal superposition for the first two product tests. Each answer takes two publicly known integer values. Select a bit where they differ and initialize its target to the minus character, with the other targets in plus states. Compensate the phase of the positive-residual answer. After one XOR call and erasing the public preparations, a Hadamard gives the XOR of the first two sign bits. The third product test uses the second call.

For odd width, index a superposition by $x$. For every nonzero $x$ choose the frequency hyperplane $`b\cdot x=1`$ by elimination, then a product test on the whole hyperplane. Its baseline vanishes since the origin lies outside. The signed integer reply is zero or $`\pm 2^{(m-1)/2}`$. Bit $(m-1)/2$ from the least significant end detects either sign of a hit. Use its minus character. On $x=0$ use only plus states. Erase all public address and character preparations. In one query the phase is now $`(-1)^{a\cdot x}`$ everywhere. The [Bernstein–Vazirani transform](https://people.eecs.berkeley.edu/~vazirani/pubs/bv.pdf) recovers $a$ exactly. One linear count at $a$ reads $d$.

## Why a single coherent call fails

Suppose one query decides $d$ exactly. In a purified algorithm, the output states for any pair of opposite signs must be orthogonal, even for different supports. We give two averages of their real inner products that cannot both vanish. This tests the integer answer register itself and allows private work and arbitrary superpositions over query names.

Draw the support bits independently with probability $11/20$ of one, then condition on $A$. For $`m\ge1024`$ the omitted mass is at most
```math
 \mathbb E(9/11)^{|a|-m/2}=(\sqrt{99/100})^m < 1/145.
```
Thus each nonconstant linear character has bias at most $`(1/10+1/145)/(1-1/145)<1/9`$. For a fixed query let $p$ be the probability of a hit and $z$ the mean of its dual sign on hits, counting misses as zero. Codimension at least two gives $`p\le1/3`$ by expanding the two independent equations. For a hyperplane, $`4/9\le p\le5/9`$.

At maximal rank $2h=m$ or $m-1$ one has $`|z|<1/100`$. Indeed the signed hit function is $`2^h\widehat f`$. Its normalized Fourier coefficients have magnitude $`2^{h-m}\le 2^{-h}`$ by transforming twice. Before conditioning, summing absolute correlations bounds its mean by $`2^{-h}(1+1/10)^m\le 2(4/5)^m`$. Removing and renormalizing the omitted mass gives the stated estimate.

Fix a query name of nonzero input weight. Under its three possible replies let the normalized outgoing answer and work vectors be $`v_0,v_+,v_-`$ for a miss, a positive and a negative residual respectively. Unused branches can be assigned unit vectors arbitrarily. Write
```math
 u=(v_++v_-)/2,\quad w=(v_+-v_-)/2,\quad t=\|u\|,\quad
 \|w\|^2=1-t^2.
```
With independent supports at opposite signs the two mean vectors are $`(1-p)v_0+pu\pm zw`$. With identical supports the two outputs agree on a miss and use opposite residuals on a hit. The two respective real mean overlaps are
```math
 C=\|(1-p)v_0+pu\|^2-z^2(1-t^2),\qquad
 D'=1-2p(1-t^2).
```
The name register is unchanged by the oracle. Hence averaging each expression with the common incoming name weights gives zero, and subsequent input-independent gates preserve the overlaps. An inactive query gives both overlaps one.

* At $`p\le1/3`$ use $`|z|\le p`$. Then $`C\ge(1-p-pt)^2-p^2(1-t^2)\ge(1-2p)^2\ge1/9`$. The second inequality has slack $2p(1-t)(1-2p-pt)$. Both $`C\pm D'/16`$ are positive.
* At even maximal rank, $p=1$ gives $`C-D'/16\ge 1/16-1/10000>0`$.
* At odd maximal rank, $p$ is in the hyperplane interval. If $`t\ge1/2`$, then $`D'\ge1/6`$ and $`C\ge-1/10000`$. Otherwise $`D'\ge-1/9`$ and $`C\ge1/36-1/10000`$ by $`1-p-pt\ge1/6`$. Either way $`C+D'/16>0`$.

Rank is even, so at each fixed width one of these two linear combinations is strictly positive at **every** query name. This contradicts the two zero averages. No one-call bounded-error obstruction is inferred from orthogonality.

## Checks and limits

* [Translated product reader](../experiments/translated_quadratic_counts_on_hidden_prism_incidence_bits.py) and [checker](../experiments/check_quadratic_counts_on_hidden_prism_incidence_bits.py), d54d450c. Use the Python dependencies of f705e0a0. At widths three through five the search found 33, 900 and 11,061 distinct first partitions up to sign reversal. None decided the sign alone. Respectively 32, 317 and 4,256 allowed an adaptive final query on every branch. The width-four and width-six probes tested 352 and 1,344 hits and 4,032 misses over all shifts of the first four coordinates. Adversarial rounding cost 3,262 calls on 90 trials through width 124. A common half-tolerance table passed 11,264 comparisons.
* On actual labelled incidences, support 11 at width four gave the three signed counts $(0,4,0)$ and $(4,0,4)$ on the eight live words of the two signs. Support 45 at width six gave $(8,0,0)$ and $(0,8,8)$ on the 32 live words. The checker exercised 480 further translated calls, joined the matching words and checked the marked lift. The earlier parity checker also passed in the same clean archive.
* [Coherent control](../experiments/check_two_coherent_matching_reads_at_odd_and_even_width.py), ca1a676a. The signed archive checked the overlap constants, 680 odd and 1,728 even arithmetic cases and 132 candidate joins on the labelled width-three and width-five inputs. These are explicit amplitude calculations with the oracle simulated by enumeration. The physical comparison uses the previously proved equal lift factor and thermal bound.
* [QuadraticColorSign.lean](../lean/QuadraticColorSign.lean), 83ee90e9. With Lean 4.19 build `ShortParityBoundary`, `FiniteAffineProjectionFourier` and `HiddenColorParityQueries` first, then run `lean --trust=0 -DwarningAsError=true QuadraticColorSign.lean` with these modules on the path. The signed build reports only `propext`, `Classical.choice` and `Quot.sound` for `one` and `three`. They check the centered integer sum and three-sign cancellation given inverse hypotheses. The matrix constructions, graph, complexity and one-call lower bound are proved separately above or in the linked parent.
