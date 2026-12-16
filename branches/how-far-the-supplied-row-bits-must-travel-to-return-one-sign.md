# How far the supplied row bits must travel to return one sign

December 16, 2026. QBIAS, family 947. Here we test **arbitrary returned signs**, without a word register, a decoder, a single reading of the right side or an order bound on derivatives. Even the parity mask and all the nonconstant columns of the affine map can be known when arranging the computation. The price is for an actual restriction on access to the remaining pins. It is a communication bound, with a sharp dependence on the required advantage. The public problem itself allows repeated copies and unrestricted wiring.

## Result

Use a satisfiable source on $N$ names in the [ordinary experiment](one-witness-from-the-average-over-forced-histories.md#one-activated-input) with $W$ source words, $`H=\log_2 W=\Omega(N)`$. At each active row put its constant pin at its own site. This alone is enough for the test with $`r=1`$. More generally, choose $`r-1`$ source sites fixed to **one** on every source word. Include their coefficient pins in every row, each at its own site. The $r$ bits of that row enter through their XOR. Call them the private pins. These are independent pins of the original experiment. Grant the choice of fixed sites, without charging its computation in the lower bound. Make every other history bit and the entire formula available everywhere. This includes the mask, polarity, width and inactive fields. The private bits are independent and uniform even given these fields before scoring.

Place the $`mr`$ private pins on a line in any order chosen from those other fields. Here $m$ is the actual width. Count qubits crossing each successive boundary in **both** directions, summed over boundaries. A long wire pays at each boundary. Local work, entanglement and classical or quantum preprocessing independent of the private bits are free for this bound. Use fixed schedules selected by the public fields, including independent coins, with a worst-case total cap $C$ on every history. Private routes, control and timing must use charged wires. Local copies need not be counted. Remote copies, nonlinear summaries or an address chosen using private data cannot appear for free. Either one site returns a sign or the score uses the product of local signs. For a clean callable phase count its preparation, the local phase tests and the inverse. The lower bound applies to a single reader before any additional reversal.

For any fixed $`a\gt0`$, a signed correlation at least $`\delta\ge N^{-a}`$ conditional on forcing requires
```math
       C\ \ge\ \frac{rH^2}{8}
          -\frac{rH}{2}\log_2(1/\delta)-O_a(rH).                     \qquad (1)
```
Constants can also depend on the lower bound on $`H/N`$. The same price holds for the absolute value of correlation. We exhibit a proper bounded-occurrence family with $`r=\Theta(N)`$ on which (1) is attained to within the stated additive term for inverse-polynomial targets tending to zero, including polynomial local clocks. In particular the first-order cost is cubic there. With only constants private it is quadratic at exponential witness count. An arrangement fixed before receiving the private bits, no matter how well adapted to the mask, cannot avoid the price.

There are two issues with a direct cut argument. A row can be split between both parties. Also, allowing an error in each single-boundary price of the order of the logarithm in (1) would lose the whole saving. We handle the first issue by a partial Walsh transform and the second by pairing the two edges of a half-window. The full width law requires an estimate on typical fractions of low-load buckets.

## Independent signs on small buckets

Use $`q=2^{\lceil\log_2(N+2)\rceil}`$, $`t=\max(3,\lceil\log_2(N+1)\rceil^2-1)`$ as in the original experiment. Put $`Q=2^m`$, let $b$ be the $m$ parities of the private pins, and write the active equations as $`A x=b`$ on the remaining source coordinates. The source projects injectively on these coordinates. In counting we therefore have $W$ distinct words and $A$ is a uniform independent binary matrix. Compute the tag on the **original** word.

Fix the public fields except for the parity mask. For each $b$ put $`g_b=0`$ if dead or flexible, and equal to the forced sign including polarity otherwise. Thus the joint signed statistic for a mean response $P$ is the expectation of $`g_b P`$ including the original mass of every branch. We require the cap on all branches.

Take $`T=\lceil (2a+10)\log_2 N\rceil`$, ignore buckets with more than $T$ words, and call the resulting vector $g$ for the remainder of the matrix calculation. This change costs at most $`2^{1-T}`$ in expected absolute joint score at fixed $`A,m`$, even if all private layouts and responses depend on the mask. Indeed any $`2t`$ distinct tags are linearly independent. A dependence is necessarily even and would identify two subsets of size at most $t$ with equal power sums, contradicting [the odd power sum argument](decoding-chart-sketches.md#decoding-up-to-four-distinct-labels). Equivalently the equations for powers from zero through $`2t-1`$ follow by squaring in characteristic two, and a Vandermonde minor suffices. At any heavy bucket the signs on the first $T$ words must all agree. We use large enough $N$ throughout.

At a retained bucket of size $`X\ge1`$, $`g_b`$ is a fair sign with probability $`d_b=2^{1-X}`$ and zero otherwise. Put $`d_b=0`$ on empty or ignored buckets. Write
```math
     F=Q^{-1}\sum_b d_b,\qquad
     \lambda=\max(F,N^{-2a-10}),\qquad
     p=\left\lfloor\frac{t}{4T}\right\rfloor=\Theta_a(\log N).
```
The first $`8p`$ joint moments, including repetitions at any collection of indices, are exactly those obtained by using independent entries with these laws. In the independent experiment use $X$ independent fair bits at each retained index and output their common sign on agreement, zero otherwise. Each entry has polynomial degree at most $T$ in those bits. We will use the independent experiment only on polynomials in $g$ through total degree $`8p`$.

## All row divisions on the same mask

Fix a division of the private pins. Use row classes left only, right only and split. Form the label $`b=(u,v,w+w')`$ with ranges of sizes $`R,S,D`$, respectively, the first two from the exclusive rows and the last two variables from the split rows. Take $`R\le S`$ by exchange, so $`RSD=Q`$. Each nonempty portion of a row on one side has a uniform parity. Conditional on these local parities the remaining inputs can be generated by independent local randomness. Thus use a response matrix on indices $`(u,w),(v,w')`$ with the original uniform product weights. There are at most $`2\cdot3^m`$ row divisions up to local randomness, regardless of the number of pins, layout choices and private work systems.

Put $`G_{(u,w),(v,w')}=g_{u,v,w+w'}`$. To retain the dependence on force density let
```math
        l_u^2=\lambda+\mathbb E_{v,z}d_{u,v,z},
        \qquad r_v^2=\lambda+\mathbb E_{u,z}d_{u,v,z}
```
with positive roots. The local weights $`r_v`$ are unrelated to the number $r$ of pins. Define $B$ by dividing each entry of $G$ by $`l_u r_v`$. Apply normalized Walsh matrices on $`w,w'`$ on the two sides. The result is block diagonal with blocks $`\sqrt D\,B_j`$, where
```math
              B_j(u,v)=\frac{\sum_z\chi_j(z)g_{u,v,z}}
                                   {\sqrt D\,l_u r_v}.
```
This includes a single block when no row is split. The spectrum of the full XOR case is a special case of this calculation. [Sherstov, Lemma 4.2 and Theorem 4.3](https://arxiv.org/pdf/0906.4291#page=16) give the orthogonal-block comparison for pattern matrices. The blocks here have a different variance at every pair of exclusive inputs. In particular they need not be independent across $j$.

**Simultaneous bound.** At all widths $`m=\Omega(N)`$, for each fixed $A$, except for a $`2^{-\Omega(m)}`$ fraction of masks, all these divisions satisfy
```math
        Y=\sum_j {\rm Tr}\big((B_j B_j^\top)^p\big)
             \ \le\ DR\,[K(S/\lambda+p/\lambda^2)]^p                \qquad (2)
```
for an absolute constant $K$.

### Expected trace on the independent experiment

Here and below $K$ may increase by absolute factors. For fixed $j$ the entries are independent symmetric random variables. Their variances $`v_{uv}`$ have row and column sums at most $`V=S/\lambda`$. Let $`L=1/\lambda`$. For each $`d\ge1`$ their even moments are bounded by
```math
                 (2d-1)!!\, v_{uv} L^{2d-2}.
```
In the expansion of the normalized sum over $z$, odd multiplicities vanish. Cover the even tuples by pairings. Charge the first pair its actual variance sum and the other pairs only the squared bound $`1/(l_u r_v)^2`$ after summing their labels. If labels in different pairs coincide, this bound is still valid since the entries come from signs or zero. In particular $`v_{uv}\le L^2`$.

Use the rectangular walk comparison of [Bandeira and van Handel, proof of Theorem 3.1](https://arxiv.org/pdf/1408.6185#page=11). We spell out the application to these variables. In a length $`2s`$ trace walk with a fixed pattern of repeated vertices, every edge must occur evenly. If there are $d$ vertices, keep a spanning tree of $`d-1`$ distinct edges. Pay $`v_{uv}`$ once on each tree edge and $`L^2`$ on each remaining pair, together with the Gaussian pairing counts. Summing from the leaves costs at most
$`R V^{d-1} L^{2(s-d+1)}`$
times those pairing counts, rooting on the first side and allowing extra coincidences in this nonnegative sum. Compare with the same vertex pattern in a square matrix of independent standard Gaussians of side $`l=\lceil V/L^2\rceil+s+1`$. There are at least $`l(l-s)^{d-1}`$ injective labelings within the two shores, and each has the same pairing counts. Summing and bounding the Gaussian trace by $l$ times the $`2s`$ power of the operator norm gives
```math
          \mathbb E\,{\rm Tr}((B_jB_j^\top)^s)
                  \le R[K(V+sL^2)]^s .                         \qquad (3)
```
The Gaussian estimate used here is $`(\mathbb E\|Z\|^{2s})^{1/(2s)}\le K\sqrt{l+s}`$. For example test the two unit spheres on $`1/4`$ nets of size at most $`9^l`$. A union bound gives tail at most $`2\cdot 9^{2l}\exp(-u^2/8)`$ above $u$ and integration gives the estimate.

### Simultaneous concentration from the real tag length

In the independent experiment view $Y$ as a convex function of the entries $`g_b`$, by convexity of the $`2p`$-th power of a Schatten norm. The tensor-product variance bound gives
```math
                       {\rm Var}(Y)\le 4\mathbb E\|\nabla_g Y\|_2^2 .
```
Indeed, sum the expected variance when one entry is resampled at a time. This bounds the variance from above by the orthogonal decomposition into subsets of independent variables, or the martingale differences. For each such variance take the positive part of the difference between independent copies, squared. By convexity this is bounded by four times the squared partial derivative at the first copy.

The map from $g$ to the list of $`B_j`$'s applies diagonal scaling of norm at most $L$ and an orthogonal Walsh transform. This is the point of treating the list jointly. Differentiating the trace gives
```math
 {\rm Var}(Y)\le 16p^2 L^2
       \sum_j \mathbb E\,{\rm Tr}((B_j B_j^\top)^{2p-1})
 \le 16p^2 L^2 DR [K(V+pL^2)]^{2p-1}.
```
Apply the [Bonami lemma](https://arxiv.org/pdf/2105.10386#page=250) to $`Y-\mathbb E Y`$, of degree at most $`2pT`$ in the independent fair bits. Its fourth moment is at most $`9^{2pT}{\rm Var}(Y)^2`$. The mean and this centered fourth moment transfer **exactly** to the actual public mask because they require degree at most $`8p`$ in the entries. The gradient inequality itself was used only in the independent experiment.

Increasing the constant in (2) to cover twice the mean bound in (3), the probability of failure for one division is at most
```math
 \frac{9^{2pT} 2^{O(p)}p^4 L^4}{(DR)^2(V+pL^2)^2}
       \le Q^{-2}\,2^{O_a(\log^2 N)} .
```
Use $`V\ge S`$ and $`L\le N^{2a+10}`$. Since $`3^m/Q^2=(3/4)^m`$, a union bound proves (2). No layout is required to be independent of the mask.

## From moments to an actual answer

For the signed response matrix $P$ of a protocol communicating at most $c$ qubits across a division, the Hilbert-vector factorization norm $`\gamma_2(P)`$ is at most $`3\cdot 2^c`$. This follows from [Linial and Shraibman as stated in Sherstov, Theorem 2.6](https://web.cs.ucla.edu/~sherstov/pdf/qsdpt.pdf#page=14), converting a probability to a sign. Alternatively use the [signed path proof](retaining-the-public-hash-until-the-answer-mask-arrives.md#the-matrix-of-responses), replacing qubits by two classical bits each by teleportation. For a product of local answers insert a local sign contraction on each side. Each resulting signed effect squared is bounded by its unsigned effect. This changes none of the path weights. Taking local averages over the original pins at fixed parities preserves the vector norm caps.

Write $`P'`$ for $P$ multiplied by $`l_u r_v`$, and $`\|\cdot\|_s`$ for Schatten norms. Since $`|P_{ij}|\le1`$ and each average squared weight is at most $`2\lambda`$, we have
```math
          \|P'\|_2\le 2\lambda\sqrt{QD},\qquad
          \|P'\|_1\le 6\lambda\,2^c\sqrt{QD}.
```
For the second inequality put one weight on each side of a factorization of $P$ and multiply the Frobenius norms. Interpolate these two bounds with weight $`1-1/p`$ on the trace norm. The conjugate Schatten norm on $B$ has $`2p`$-th power $`D^p Y`$. Hence the absolute joint contribution at fixed fields satisfies
```math
 \begin{aligned}
 \left|\frac{\langle G,P\rangle}{QD}\right|
    &=\left|\frac{\langle B,P'\rangle}{QD}\right| \\[0pt]
    &\le K\sqrt{\lambda}\sqrt{1+\frac{p}{\lambda S}}
       \left(\frac{2^c}{\sqrt{RD}}\right)^{1-1/p}.                \qquad (4)
 \end{aligned}
```
The denominator counts **all** pairs of private inputs, including dead and flexible cases. The force cutoff in $g$ is just for this inequality. Its error is charged under the mask average.

Take a contiguous window of $`\lfloor mr/2\rfloor`$ private sites against its complement, allowing all parties in each side to cooperate for free. Both sides touch at least $`m/2-1`$ rows, because no row supplies more than $r$ sites. Thus $`\log_2(RD)\ge m/2-1`$. If $`S\ge2^{m/4}`$ the second square root in (4) is bounded for large $N$. Otherwise $`RD=Q/S\gt2^{3m/4}`$, and this larger size absorbs the polynomial factor. Thus (4) is bounded by
```math
                    K\sqrt{\lambda}\, 2^{(c-m/4)(1-1/p)} .       \qquad (5)
```
With $`l=\lfloor mr/2\rfloor`$, consider the $l$ windows with left boundary $`i=0,\ldots,l-1`$, right boundary $`i+l`$. The endpoint at zero costs zero. These boundary pairs use no edge twice. One such window therefore has $`c\le C/l`$, charging both outward and inward traffic. A long wire whose ends both lie outside the window may be counted twice in this upper bound, which is harmless. This is a deterministic existence statement on the same fields used for (5). Giving the outside sites free internal communication even across the entire window only strengthens the paired test.

## A square root before averaging the widths

The choice of $p$ is not needed for the following estimate. Put $`\mu=W/Q`$. We need
```math
                    \mathbb E_A\sqrt F\le K\min(1,\mu^{-2/3}).    \qquad (6)
```
The root is **outside** the average over $b$ at a fixed matrix. The [earlier retained-hash test](retaining-the-public-hash-until-the-answer-mask-arrives.md#every-hull-gives-two-moment-bounds) controls a root inside that average. The distinction matters even on affine sources. [Linear Hashing Is Poissonesque, Theorem 4](https://arxiv.org/pdf/2610.34750#page=5) controls all bins starting above mean load of order the log of the number of bins. We also need smaller loads and a probability varying with the load.

Suppose $`\mu\ge 2`$ and put $`\alpha=\mu^{-1/6}`$. On the remaining source coordinates let $`\phi(y)=W^{-1}\sum_x\chi_y(x)`$ for the projected solution set. Then $`\mathbb E_y\phi(y)^2=1/W`$, and by Fourier inversion the load satisfies
```math
       X_b/\mu-1=\sum_{s\ne0}\chi_s(b)\phi(A^\top s).
```
With probability at most $`Q/(W\alpha^2)=\mu^{-2/3}`$, some term samples a coefficient above $`\alpha`$ in magnitude. Pay one for $`\sqrt F`$ on this event. Let $`\psi=\phi\,1_{|\phi|\le\alpha}`$ and $Z$ be the displayed sum with $`\psi`$ in place of $`\phi`$.

We claim
```math
             \mathbb E_{A,b} Z^4\le
          \frac{\alpha^2}{\mu}+\frac{3}{\mu^2}
                          +\frac{(1+1/\alpha)^2}{\mu^3}.          \qquad (7)
```
Indeed the four nonzero frequency indices must sum to zero. All equal costs $`Q\mathbb E\psi^4\le Q\alpha^2/W`$. Two distinct pairs use independent images, giving at most $`3Q^2/W^2`$. For four distinct nonzero indices the first three are independent, and the fourth is their sum. Their expected product is $`\sum_x\widehat\psi(x)^4`$ by orthogonality, using normalized Fourier coefficients. Parseval gives $`\sum_x\widehat\psi(x)^2\le 1/W`$. Also
```math
 \|\widehat\psi\|_\infty\le
       1/W+\mathbb E_y|\phi(y)|\,1_{|\phi(y)|\gt\alpha}
                     \le (1+1/\alpha)/W .
```
There are at most $`Q^3`$ choices. This proves (7).

Outside the exceptional event, a load below $`\mu/2`$ implies $`|Z|\ge1/2`$. A higher load contributes at most $`2^{1-\mu/2}`$ to the retained force probability. Consequently
```math
       \mathbb E_A\sqrt F\le\mu^{-2/3}+
           \sqrt{16\mathbb E_{A,b}Z^4+2^{1-\mu/2}} .
```
This proves (6). The projected source can be any set of $W$ distinct words. Truncating the *source* spectrum, before evaluating the random hash, avoids a loss from rare rank-deficient restrictions.

## The original average

Put $`B=H/4-2C/(rH)`$, so (1) is equivalent to $`B\le\log_2(1/\delta)+O_a(1)`$. If $`B\le0`$ there is nothing to prove. Otherwise we may weaken the cap by replacing $B$ with $`B'=\min(B,(a+2)\log_2 N)`$. Work on $`|m-H|\le (a+4)\log_2 N`$. Uniformly there
```math
 \frac C{\lfloor mr/2\rfloor}-\frac m4
       \ \le\ \frac{H^2}{4m}-\frac m4-\frac{HB'}m+O(1)
       \ =\ \frac{H-m}{2}-B'+O_a(1) .
```
This uses $`H=\Omega(N)`$. The factor $`1-1/p`$ in (5) costs only an additive constant in this exponent. On that band the joint contribution at each width, averaging all fields, is at most
```math
 K_a\,2^{-B'}\sqrt\mu\left[\min(1,\mu^{-2/3})+N^{-a-5}\right]
                    +2^{1-T}+2^{-\Omega(m)} .
```
The first minimum pays for (6), the next term for the floor of $`\lambda`$. The leading sum over widths converges geometrically on both sides. In using the floor, $`\sqrt{\mu}`$ can be as large as $`N^{(a+4)/2}`$, but its contribution inside the sum is still bounded. Outside the band use the [actual width bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) $`\min(\mu,6/\mu)`$. Each width has probability at most $`5/q`$ and forcing has probability at least $`3/(32q)`$. The conditional advantage is therefore at most $`K'_a 2^{-B'}+o(N^{-a})`$. This rules out the truncation $`B'=(a+2)\log_2 N`$ for a successful circuit and proves (1).

### Consecutive pins in the original row order

There is another convention where each row has $`N+1`$ consecutive sites, coefficient pins included, in row order. Keep only the constants private and still give all the other fields everywhere. If one charges the full intervening distances in that order, replace $r$ in (1) by $`N+1`$. Indeed each half-window over the active rows now **contains** at least $`m/2-2`$ entire rows, and so does its complement. Thus (5) still holds with a constant change, and the count of disjoint boundary pairs uses the actual length. This is a statement about the layout of the history fields. A large printed activation or a wide uniform pair does not by itself impose such distances on an algorithm.

## An upper at the same advantage

Take $`N=3k`$ names in triples. On each require its first bit to be one by all four clauses with that positive literal and the other two in every polarity. Thus $`H=2k`$, $`r=k+1`$ and every name is used four times. Permutations are harmless. The public source identifies the constant bits. Use groups in row order. Take only width $H$ and an invertible restriction of $A$ to the $`2k`$ free sites. This event occurs with probability at least $`1/(8q)`$ for large $k$, since the width has mass at least $`1/(2q)`$ and the invertibility probability is above $`1/4`$. All buckets are then singletons. Off this event use a fair sign. This condition and the bounds on all clocks are independent of the private bits.

Use a public integer parameter $`d=O_a(\log N)`$. For $`\delta\ge N^{-a}`$ tending to zero take $`d=\lfloor 2\log_2(1/\delta)-20\rfloor`$ when nonnegative, and omit the first $d$ row parities from the long delivery. Collect all individual row parities by local XOR, one passing bit per group edge. Collect the first $d$ at their last group for $`O(rd^2)`$ cost, and send just one extra sign to the central reader. In detail, use $`2^d`$ independent fair signs $`\xi_i`$ available at both sites. Send $`\xi_{i_0}`$ at the real omitted value $`i_0`$. At the median of the remaining groups, collect the remaining parities. Compute the signed answer $`s_i`$ for **each** completion $i$ by binary elimination and the actual tag. Output
```math
                     \xi_{i_0}\ {\rm sign}\left(\sum_i s_i \xi_i\right),
```
breaking a tie by a fixed sign. Given all the other fields, $`i_0`$ is uniform. Averaging gives $`\mathbb E|\sum_i s_i\xi_i|/2^d\ge 2^{-d/2}/\sqrt3`$, by interpolation of the first and fourth moments to bound the second. The second moment of the sum is $`2^d`$ and its fourth moment is at most $`3\cdot 2^{2d}`$. Since total force probability is at most $`18/q`$, the conditional correlation exceeds $`\delta`$ for all sufficiently large $k$. This reader deliberately returns a sign without knowing a complete word. If all $d$ values were simply fixed in advance and one tried only that completion, the matching probability would instead be $`2^{-d}`$.

Use [dense coding](https://doi.org/10.1103/PhysRevLett.69.2881) for each successive edge of the delivery to the median. A prior Bell pair per two bits per edge suffices. In the forward direction the two-bit calculation is to apply the Pauli encoding controlled by the bits, transmit one qubit, then decode the Bell basis on the other side. This preserves computational-basis copies if desired. Pair across rows at each site with one pad bit if needed. With $`H-d`$ groups at spacing $r$, their sum of distances to a median is $`r\lfloor (H-d)^2/4\rfloor`$ by using one fixed position in each group. Pay half this sum and $`O(rH)`$ further for rounding, the initial XORs and the extra sign. Thus
```math
          C\le \frac{rH^2}{8}-\frac{rH}{2}\log_2(1/\delta)+O_a(rH).
```
The same accounting gives the variant with spacing $`N+1`$. All local computations can use uniform polynomial reversible clocks. The fair signs can be purified by prior shared pairs or coherent copies. Keep every local and transmitted register through sign evaluation. For callable access, phase on the sign, reverse the copies, transmissions and all local computation, restoring the prior registers. This explicit extra reversal doubles the forward communication cost. Creating the prior entanglement is free **only in this comparison**. Preparing Bell pairs across the used edges and distributing the sign table from scratch also has polynomial cost. The two original public activations, their pins, local tag evaluation and any copies must all be supplied in a timed implementation.

For $`d=0`$ the event above also gives a fixed positive conditional correlation. Reaching arbitrary constant targets or minimizing communication for a complete clean phase oracle are separate questions. At weak bias the leading term and the saving in (1) already hold for the reader, before duplicating it to use the inverse.

## Arbitrary wiring with single input pins

Equation (4) gives another necessary condition with no line in the model. Give each of the private bits its own terminal vertex in a circuit, and include **all** wires carrying information depending on them, classical or quantum. The graph may depend on the other fields, and the input-independent auxiliary state can be arbitrarily entangled. Any distributed product of output signs is allowed. Gate degree is bounded, counting arcs with multiplicity, and one wire transmits one bit or qubit. Multiple uses of a private bit must descend from its one terminal, with all fanout charged. Dropping directions gives the undirected graph used here.

For correlation at least $`N^{-a}`$ there must be a choice of public fields in the band above, with (2) holding, giving absolute joint score on the retained vector at least $`N^{-a-2}`$ over the uniform private pins. In fact the total original joint score has magnitude at least $`3N^{-a}/(32q)`$, and all the discarded contributions together are $`o(N^{-a}/q)`$. At this **one** choice, every division with at least $s$ incident rows on each side has at least
```math
                       s/2-O_a(\log N)
```
crossing wires. Indeed $`RD\ge 2^s`$ and both the prefactor in (4) and the reciprocal of the required score are polynomially bounded. A crossing wire can be simulated by a single transmission, giving the claim simultaneously over all circuit cuts.

In particular the circuit has treewidth $`\Omega(H)`$ at those fields. To see this, assign the weight of each terminal to any one of its bags in a tree decomposition. A weighted centroid bag leaves at most $`mr/2`$ terminals in each graph component after removal. One obtains such a bag by moving toward any heavier side in the tree. Every vertex outside the bag occurs on just one side by connectivity of its bags, and edges cannot join two sides. If the bag contains at least $`mr/6`$ vertices we are done. Else put components on the first side until there are at least $`mr/4`$ terminals there. Use a single component if one reaches that threshold, so this side has at most $`mr/2`$ terminals in either case. Include the bag with the second side. Each side touches at least $`m/4`$ rows. All crossing wires meet the bag, forcing $`\Omega(m)`$ bag vertices by bounded degree. This argument also works at $`r=1`$. Polynomial size does not imply sublinear treewidth.

## Checks

[Program](../experiments/how_far_the_right_side_travels_for_one_forced_sign.py) and [finite sums](../lean/PairedHistoryWindows.lean) at `b07259e65`.

- Four literal sources on six names gave $`18\,724`$ load matrices through width four. The fourth moment was checked by direct expansion and by the three terms sorted by equalities of indices. At three words and width four the two placements of the square root give $`0.409516`$ and $`0.172686`$.
- On seven words with one dependent row the program constructs physical masks realizing all $`128`$ sign patterns. On $`3\,456`$ weighted matrices it checks the partial Walsh blocks and the moment comparison including the gradient estimate. These are finite tests, with no use of the asymptotic concentration conclusion at this size.
- For the four-dimensional solution set on six names the program checks Bell encoding and reversal on all four inputs. At one invertible restriction the smaller choice $`d=2`$ gives mean $`3/8`$ over $`65\,536`$ pin and sign choices. The program checks both public requests at sampled pins, $`66`$ checks in all. Full forcing mass by exact rank recursion is $`1761327446304289/18014398509481984`$. The event used has probability $`315/16384`$. Averaging the sign scheme on that event and using a fair sign elsewhere gives conditional correlation $`0.07373973`$. With a second copy of every private input at the median the event alone gives $`0.19663928`$ at zero delivery cost. At this size the tag rank is checked to be $`16`$, so the rank recursion uses exact agreement probabilities on all surviving sets.
- At $`H=2048,r=1025,d=22`$ the forward traffic count is $`529\,804\,052`$. This last test counts wires only. Lean 4.19 at trust zero checks `PairedHistoryWindows.pair` for the disjoint boundaries, `light` for the index count in (7) and `localSign` for the majority identity, with the standard axioms. The probabilistic and operator estimates are mathematical arguments above.

The bound applies to the public problem only with the stated restrictions on delivering the pins. Even an affine source that can orient the actual predicate in polynomial time has the communication price. The construction gives no orientation for general bounded-occurrence clauses.
