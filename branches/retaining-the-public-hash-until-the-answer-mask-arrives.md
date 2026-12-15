# Retaining the public hash until the answer mask arrives

Fix any satisfiable source on $n$ names in [the aggregate public experiment](one-witness-from-the-average-over-forced-histories.md), and write $M$ for its number of source words. The reader gets the mask after the hash. How much of the hash must survive? The optimal conditional correlation on **the whole forced law** is, up to absolute factors,

```math
\min\left(1,\frac{J}{\sqrt M}\right)
```

with the following resources for a worst-case budget $b$.

| Resource | $J$ |
| --- | --- |
| One message of $b$ qubits with no prior entanglement | $`2^{b/2}`$ |
| $b$ classical bits in total, allowing prior entanglement and interaction | $`2^{b/2}`$ |
| $b$ qubits in total, allowing prior entanglement and interaction | $`2^b`$ |

The bounds include arbitrarily weak biases and zero communication. The same estimate holds when the statistic uses only positive widths. Even though width zero alone needs no message, its probability under the prescribed draw is below five times the reciprocal of the number of widths.

For a specified correlation $`0\lt\delta\le1`$ the cost, to within an additive constant, is

```math
\max\left(0,\log_2 M-2\log_2(1/\delta)\right)
```

bits or unassisted one-way qubits, or half as many qubits with prior entanglement. Perfect correlation costs exactly $`\lceil\log_2 M\rceil`$ in the first two models or $`\lceil(\log_2 M)/2\rceil`$ in the last. These are communication or retained dimension statements, allowing unbounded computation. The proof also gives a polynomial implementation on one growing public family.

## What is separated

Both parties can use the full source activation, the ordered layout of both public matrices and any source-dependent computation independent of the sampled question. The sender gets the hash part $`\sigma=(u,v,R)`$. The reader gets the mask $h$ and polarity $z$. They are independent before scoring. Free public coins, private coins and permitted prior entanglement are independent of the question. No hash copy, width, earlier timing, location of an address, training sample correlated with the fresh request or other side information crosses this separation for free. Local copies of each party's classical input are harmless. Messages have fixed public locations and lengths or use a public transcript tree. Every history is handled, including empty buckets and flexible masks. The protocol gives a bounded response, with the cost cap on **all** inputs. The success statistic conditions on the actual forced questions, without revealing which ones those are. We count correlation, twice the success probability minus one.

For memory alone the sender disappears after preparing the register. Interaction instead allows further queries to that party, charged in both directions. In particular there is no bound here on a computation with the original joint input still accessible. The ordering of the public pins does not enforce this separation.

Grant the two signed trials, the forced-mask identity and forced mass estimates of the aggregate experiment. Search comparisons included inner product communication, one-way quantum random access, state discrimination with advice, quantum-proof extraction, and factorization of a biased sign matrix.

* [Nayak and Salzman, version one, Theorem 1.1](https://arxiv.org/pdf/quant-ph/0206122v1#page=2) bounds the success of communicating a full uniform word. [The earlier memory comparison](the-dimension-of-a-late-parity-memory.md) uses a complete list of parity questions on one hidden word. A varying bucket can have many forced answers shared between several words. Its conditional query law also varies.
* Use the Linial–Shraibman factor bound as stated in [Sherstov, Theorem 2.6](https://web.cs.ucla.edu/~sherstov/pdf/qsdpt.pdf#page=14). It prices a matrix of acceptance probabilities for an interactive protocol, even with prior entanglement. The calculation below includes a direct transcript version for signed responses with a classical budget.
* [The passive experiment](passive-parity-examples-with-the-verifier-in-view.md) charged a small hull to a particular original witness. Here an element of **any** hull has a field projection satisfying the same hash. That projection can fail the source verifier. Counting it in the hash experiment anyway removes the hull-size cutoff.

## The matrix of responses

Write $`g_\sigma(h)`$ for the mean answer sign, corrected by $`(-1)^z`$ and averaged over $z$. We use real Hilbert space vectors satisfying

```math
g_\sigma(h)=\langle U_\sigma,V_h\rangle,\qquad
\|U_\sigma\|\le1,\qquad
\mathbb E_h\|V_h\|^2\le J^2 .
\qquad (1)
```

For one-way unassisted qubits use the density matrix and the signed observable as Hilbert–Schmidt vectors. The norm of the first is at most one and the squared norm of the second is bounded by the dimension. Independent public coins can be fixed and averaged, also by direct sums with square-root weights.

For the interactive versions, first use teleportation to replace any transmitted qubit by two classical bits and an additional prior Bell pair, or start directly with classical bits. Here is the factor calculation for $c$ classical bits. Purify the prior state to a unit vector $`\psi`$ including local workspaces. Fix a public transcript leaf $r$ with $i$ bits sent by the sender and $j$ by the reader. Local operations along this path give contractions $A$ and $B$ on the respective registers. Keep all local records. At each transmitted bit the two local continuations have effects summing to the current effect and the other party has yet to act on that bit. The expected signed output at this leaf, including its probability, is

```math
\left\langle\psi,(A^*A\otimes B^* O B)\psi\right\rangle,
```

where $O$ is the reader's signed observable, a Hermitian contraction. For this fixed leaf $A$ depends only on the sender input and $`B,O`$ only on the reader input. In the direct sum use vectors

```math
2^{-j/2}(A^*A\otimes I)\psi,\qquad
2^{j/2}(I\otimes B^* O B)\psi.
```

Take real inner products. The squared norm of the first summed over leaves is at most one. Indeed $`(A^*A)^2\preceq A^*A`$, and the sum weighted by $`2^{-j}`$ corresponds to substituting fair bits for every incoming message. For the second use $`(B^* O B)^2\preceq B^*B`$ and $`2^j\le 2^c 2^{-i}`$, then the same argument with parties exchanged. Thus $`J=2^{c/2}`$. This proof works for a speaking order determined by the public transcript. It includes any classical feed-forward and prior resources. The communication accounting assumes a classical schedule of message slots and charges their full dimensions.

## Every hull gives two moment bounds

Use $`q=2^{\lceil\log_2(n+2)\rceil}`$, uniform $`0\le u,v\lt q`$, and independent uniform affine binary rows $R$. Take the first $m$ rows with $`m=u`$ if $`v\ge4`$, zero rows otherwise. The survivors among the $M$ source solutions form a bucket of size $X$. The original word includes **every** source auxiliary. Write $`A_\sigma`$ for the binary affine hull of their tags $`E(x)=(1,x,x^3,\ldots,x^{2t-1})`$, with the same injective linear padding of each word into the binary extension field. Write $`p_\sigma=1/|A_\sigma|`$ for the fraction of forced masks and $`f=\sqrt{p_\sigma}`$. Set both to zero for empty buckets and use an empty hull. The bit is $`z+h\cdot E(x)`$ on a survivor.

Two observations use only the first two field components.

1. Distinct unordered pairs of distinct words have distinct tag sums. From the nonzero sum $s$ and the sum of cubes $r$ recover the product $`(r+s^3)/s`$, hence both roots. All pair sums lie in the linear difference space of the hull, separately from zero. Therefore $`|A_\sigma|\ge1+\binom X2`$ when live, so $`Xf\le2`$.
2. Every $`a\in A_\sigma`$ is an odd sum of tags. Its first field component is the padded sum of the same words. That sum satisfies all prefix rows, including their affine constants. For a fixed label $a$ with such a component let $y$ be this projected word. If the component cannot come from a padded word the label never occurs.

Fix the width $m$ and write $`\pi=2^{-m}`$, $`\lambda=M\pi`$. Before any conditioning, $X$ has mean $`\lambda`$ and variance at most $`\lambda`$. Conditional on $y$ passing the hash, its mean is at least $`\lambda`$ and its variance is still at most $`\lambda`$, even if $y$ fails the source. The hash passes $y$ with probability $`\pi`$. Any three distinct augmented words are linearly independent over the binary field, so the other survival indicators remain pairwise independent with parameter $`\pi`$. A copy of $y$ in the source set is now deterministic.

For either law put $`T=\lambda\mathbb E f`$. Then

```math
T\le\mathbb E[Xf]+|\mathrm{Cov}(X,f)|
\le2+\sqrt{\lambda\mathbb E f}=2+\sqrt T ,
```

using $`f^2\le f`$. Thus $`T\le4`$. In the unconditioned law at fixed width this gives

```math
\mathbb E f\le\min(\lambda,4/\lambda),\qquad
\mathbb E\left[f 1_{\{a\in A_\sigma\}}\right]
\le\pi\min(1,4/\lambda).
\qquad (2)
```

The trivial bounds use the chance of nonemptiness for the first and the projection test for the second.

## Summing over widths without a loss in bias

For fixed $`\sigma`$, average the signed answer score over $h$ with the forced indicator, assigning zero on other masks. By the affine-hull identity it is

```math
a_\sigma=p_\sigma\sum_{a\in A_\sigma}
\langle U_\sigma,\widehat V(a)\rangle,\qquad
\widehat V(a)=\mathbb E_h (-1)^{a\cdot h}V_h.
```

Consequently

```math
|a_\sigma|\le f\sqrt{\sum_{a\in A_\sigma}\|\widehat V(a)\|^2}.
```

Take the width-conditioned mean and use Cauchy–Schwarz with weight $f$. By (2) and Parseval,

```math
\begin{aligned}
(\mathbb E |a_\sigma|)^2
&\le(\mathbb E f)
\sum_a \|\widehat V(a)\|^2
\mathbb E[f1_{\{a\in A_\sigma\}}]\\[0pt]
&\le J^2\pi\min(\lambda,4/\lambda)\min(1,4/\lambda).
\end{aligned}
```

Substitute $`\pi=\lambda/M`$. The absolute score at this width is bounded in mean by

```math
\frac{J}{\sqrt M}\min(\lambda,4/\sqrt{\lambda}).
```

Over all widths the $`\lambda`$ values halve at each step. The sum of the minima is less than $`2+4/(1-1/\sqrt2)\lt16`$. Each positive width occurs with probability at most $`1/q`$. Width zero gets less than $`5/q`$, so using its additional mass costs at most another $`16/q`$ in this sum. Both the full forced mass and the mass of forced questions with positive width lie in $`[3/(32q),18/q]`$. Indeed the lower estimate uses the single positive width $`\lceil\log_2 M\rceil+1\le q-1`$ with probability at least $`1/(2q)`$ and singleton probability at least $`3/16`$. Dividing gives, in either experiment,

```math
|\mathrm{correlation}|\le\min(1,342 J/\sqrt M).
\qquad (3)
```

Here $V$ only required the mean square estimate in (1). This fact will give a lower bound even for readers with no message.

For perfect correlation one can argue directly. For each solution take the width $n$ and rows selecting just that word, a hash with positive probability. Every mask is forced there. The corresponding rows of $g$ are the $M$ orthogonal characters indexed by their tags. By (1) each corresponding vector $`\widehat V(E(x))`$ has norm at least one. Thus $`J^2\ge M`$. Sending a solution index matches with integer rounding, using ordinary dense coding with one prior Bell pair per qubit in the last model. If the bucket is empty send any valid index. Generating the prior pairs would use an additional qubit per pair if their distribution were charged.

## Matching lower bounds on achievable correlation

First suppose there is no message. Fix one of the two experiments, all widths or positive widths. Let $`H(h)`$ be the expected signed target over the original hash law at mask $h$, with zero for dead or flexible cases and for excluded widths, divided by the **overall mass** of scored questions. The polarity has already been corrected. Thus a bounded mask rule $g$ scores $`\mathbb E_h g(h)H(h)`$. Equation (3) before taking the minimum also applies to every scalar mask rule of mean square one. Take the rule proportional to $H$ to get $`\|H\|_2\le342/\sqrt M`$. This use of an unbounded test function is only duality.

Define

```math
S(h)=M^{-1/2}\sum_{x\models F}(-1)^{h\cdot E(x)} .
```

Distinct pair sums give $`\mathbb E S^4\le3`$. Every Walsh coefficient of $H$ is nonnegative by the hull formula. Singleton buckets alone have at least $`1/192`$ of the scored mass and put all their Fourier weight on source tags. Hence

```math
\frac1{192\sqrt M}
\le\mathbb E HS
\le\sqrt{\mathbb E|H|}\sqrt{\mathbb E |H|S^2}
\le\sqrt{\|H\|_1\|H\|_2\sqrt3}.
```

The rule giving the sign of $H$ therefore achieves $`\Omega(1/\sqrt M)`$. Evaluating this sign may use exhaustive counting. The claim concerns communication only.

Now let $c$ be the number of classical bits transmittable, namely $b$ in the first two models and $`2b`$ in the third by dense coding. For $`1\le c\lt\lceil\log_2 M\rceil`$, order all solutions and split them into at most $`2^{c-1}`$ bins of size at most $`L=\lceil M/2^{c-1}\rceil`$. Use a public list of $L$ independent fair signs, reused at the same offsets in every bin. Find any survivor independently of these signs. Send its bin number and the sign at its offset. On dead histories send any message. The reader takes the majority of the masked answer signs in this bin, multiplying each by its public sign, then multiplies the result by the received sign. Break ties by a fixed sign before the final multiplication.

For **each** live seed and mask, relative to the chosen survivor's true answer the expected score equals $`\mathbb E|\sum_{i=1}^s r_i|/s`$, where $s$ is the bin size and the $`r_i`$ are independent fair signs. Indeed absorbing the fixed answers into the signs preserves independence, and the expected contribution of each position to the signed vote is the same. The second and fourth moments of their sum are $s$ and $`3s^2-2s`$. Hölder gives a score at least $`1/\sqrt{3s}`$. This applies to every forced mask including both signs. Larger budgets allow exact transmission. These bounds and the zero-message case prove the claimed scale. To achieve a specified $`\delta`$, one can use bins of size at most $`\lfloor1/(3\delta^2)\rfloor`$ whenever this is positive, or send the exact index. The extra sign and rounding cost only a constant number of bits.

## Computing the message on actual activations

The sender's solution acquisition and the codebook cost extra time. Arbitrary sources permit enumeration of all $`2^n`$ source words, with the deterministic verifier checked each time. The affine family from [the joint reader](passive-parity-examples-with-the-verifier-in-view.md#a-joint-public-reader) permits much less work.

Use $j$ disjoint parity triples on $`n=3j`$ bits. Both parties read the same triples from the public activations by checking their local parity tables. Two free bits per triple index all $`M=2^{2j}`$ words. At the sender, add the actual affine hash equations and eliminate in polynomial time. This finds a survivor or certifies the dead case. At the reader, a bin can be enumerated in its size times a polynomial by filling each third bit. One may use equal power-of-two bins. For inverse polynomial $`\delta`$, the size and the public random list can both be bounded by $`O(\delta^{-2})`$. Prior Bell pairs and dense coding require local work linear in the number of transmitted bits. All public layouts, masks, source bits and verification gates have polynomial size. If a joint reader retains the whole prefix, it simply performs the elimination and evaluates the tag on that word itself. The original public access allows this.

### The signed test

[The receiver](../experiments/late_masks_on_the_public_hash_body.py) gets a common empty-source layout and the actual activated suffix. [The checker](../experiments/check_signed_buckets_as_an_early_quantum_message.py) uses two triples of opposite parity. It verifies the following statements on the sparse signed rows, granting the parent uniform matrix equivalence. The amplified matrices were not materialized.

* There are $2087$ final names, $7855$ active triples and $16$ source words. The $128$ possible affine rows induce $32$ distinct restrictions of equal mass. Starting at the full bucket, intersect successively with these restrictions and carry each multiplicity forward. The $308$ reached sets have sizes $`0,1,2,4,8,16`$ with counts $`1,16,120,140,30,1`$. With denominator $`2^{54}`$ the forced, dead and flexible numerators are respectively $1761327446304289$, $3334123707072512$ and $12918947356105183$. The first includes $309237645312$ from width zero.
* On one full prefix per reachable live set and both polarities, the sender worked with a dummy zero mask. The selected index was the first in low-bit-first lexicographic order. In fact elimination pivots on the highest remaining bit, so a first possible difference with the chosen word must be at a free bit, set to zero by this procedure. The actual mask was then supplied. All $614$ completed words passed, while flipping the claimed bit on the same source word failed. There were $85$ forced cases of each sign and $444$ flexible. The empty set was detected.
* The $16$ tags are independent. All $65536$ truth tables therefore have the same mask probability. Summing the hull spectra and transforming gives best fixed parity correlation $`177821059937569/1761327446304289`$ and optimum with no message $`545236652350279/1761327446304289\approx0.3095601`$. The public random-sign constructions with one and two classical bits give $`12870/65536`$ and $`70/256`$. Even a qubit sending a random signed axis from two groups and measuring along the two-component signed vote gives only about $0.22112$ in that construction. These universal strategies miss the optimum free rule on this small example.
* A stronger test partitions the selected index by its two low bits. Let $`C_i`$ denote the contribution to $H$ with selected residue $i$. Sending the residue by dense coding gives mean $`\sum_i |C_i|`$, about $0.4617521$. For a pairing $`(0,i),(j,k)`$ of the residues a classical grouping gives mean $`|C_0+C_i|+|C_j+C_k|`$. Instead send one of four qubit states along opposite signed axes in the two pairs. At a fixed mask the best binary measurement gives

```math
\max\left(|H|,\sqrt{(C_0-C_i)^2+(C_j-C_k)^2}\right).
```

Indeed this is the trace norm of the signed sum of those four density matrices. Over the three pairings, the best displayed bit and qubit constructions give respectively between $0.3764038$ and $0.3764039$, and between $0.3779291$ and $0.3779292$. Integer square roots certify the bounds. This is a comparison of particular encodings. It does not separate the optimal bit and qubit costs.

Finally, $2540$ tests of sums of $17$ surviving tags, beyond the small-list guarantee at this size, gave $285$ projected words outside the chosen source. Every projection still satisfied its hash. [Lean](../lean/LaterMaskWeights.lean) checks the pair-count inequality, the covariance step, the weighted coefficient inequality and the last scalar product estimate for large occupancy. The full communication and witness arguments are mathematical.

This determines the information crossing one prescribed division of the public input. Neither the rank of the source constraints nor a count of solutions is provided to the general algorithm. No efficient arbitrary-source witness finder or unrestricted complexity lower bound follows.
