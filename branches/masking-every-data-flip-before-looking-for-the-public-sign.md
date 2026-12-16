# Masking every data flip before looking for the public sign

December 16, 2026. QBIAS, family 947. In the [previous decoder test](reading-a-pauli-record-before-reversing-the-public-decoder.md) an extra blank qubit per data bit can defeat a bound based on all preserved $X$ directions. The actual work kept in the inverse matters. Here we **use** that freedom, reading all the joint flip eigenvalues first and then choosing the effective Pauli tests depending on those values. At typical active widths this violates condition (A) of that test by a linear number of dimensions. The new estimate uses signed cancellation across the masked branches.

## The two reads

Use the same $k$ disjoint three-site product relations in public signs and order, $`W=4^k`$ source words, the same chart and the actual hash on the $`3k`$ names. Thus
```math
 f(x)=a+Ax+Cq(x),\qquad q_i(x)=x_{2i-1}x_{2i},\qquad
 Q=2^m,\qquad \mu=W/Q.
```
Here $x$ has $`2k`$ bits, and $`A,C`$ are jointly uniform. Nothing requires that the hash be one-to-one. Use the same initial phase, decoder, subtraction and inverse as in the preceding test. The input amplitudes have magnitude constant on all pairs of a word and an old label, with a possible word phase and the given Walsh character. Again let $`V_h`$ be the returned operator on the conjugate branch $h$ of the old label. In particular it is fixed independently of the supplied right side. For the upper bound each $`V_h`$ may be an unrelated contraction. We price success with verification, all work and all conjugate branches kept.

First preserve every simultaneous flip $`X_i X_{a_i}`$ of a data bit and a fresh mask bit. The whole mask register starts blank. Change coordinates to logical data $`x_{\rm data}+a_{\rm mask}`$ and the same mask, then Walsh transform the mask. In these coordinates the returned operator is controlled by a uniform coherent label $`r\in\mathbb F_2^{2k}`$. Let $`T_{r,h}`$ be its action on the logical data and the rest of the work. Requiring this controlled form alone costs nothing. We could apply the same desired operation at every $r$.

After seeing $r$ preserve a commuting Pauli group on the remaining registers. Require that its logical flips **without further work flips** span a space $`D_r`$ of dimension at least $L$. The group may depend arbitrarily on $r$ and the fixed public fields, including the coefficients, final parity mask and polarity, but is common across all $h$. The computation inside each block, any workspace and the full inverse are allowed. We can weaken the group condition. Write
```math
 F_{r,h}(x)_{d,w}=\langle x+d,w|T_{r,h}|x,0\rangle .
```
It suffices that for each $`u\in D_r`$ translating $x$ by $u$ multiplies each component by a unit scalar independent of $x$. Indeed for the stated Pauli, the sign from its data $Z$ part is evaluated on $d$, and the work sign is evaluated on $w$. Each $`F_{r,h}(x)`$ has norm at most one.

**Claim.** Inverse-polynomial conditional verified success requires $`L=O(\log k)`$. In fact above an absolute constant times $`\log(6k)`$ the conditional success is at most $`O(2^{-\Omega(L)})`$. This includes the first read in full, with a different second space allowed for every first answer. It leaves open interleaving the two reads or adaptively changing the second space based on its own outcomes.

## An ordered four-corner test

Use $`\chi_j(x)=(-1)^{j\cdot x}`$. Put
```math
 K_{j,h}(x)=\sum_{y:f(y)=f(x)+h}\chi_j(x+y).
```
Let $J$ be the dephased verified mass for uniform $`x,h`$ on the actual initialized columns. The probability $p$ on the real coherent input, averaged over uniform right side, obeys $`p^2\le (W^{-1}\sum_c X_c^2)J`$ by [the column test](reading-a-pauli-record-before-reversing-the-public-decoder.md#column-test-and-a-failed-normalization), where $`X_c=\# f^{-1}(c)`$.

For output data $y$ and logical shift $d$, the output mask is $`x+y+d`$. Thus the amplitude on this outcome and work $w$ is the uniform average over $r$ of $`\chi_r(x+y+d) F_{r,h}(x)_{d,w}`$. Squaring and summing yields
```math
 J=\mathbb E_{r,s,h,x} K_{r+s,h}(x)
       \sum_{d,w} \chi_{r+s}(d)
           \overline{F_{r,h}(x)_{d,w}} F_{s,h}(x)_{d,w}.                \qquad (1)
```

Define
```math
 B_j(u,v)=\mathbb E_{h,x}
      \prod_{e\in (0,u,v,u+v)} K_{j,h}(x+e),
```
with multiplicity. For fixed $`r,s`$, the fourth power of the absolute contribution in (1) is bounded by
```math
                   \mathbb E_{u\in D_r,\ v\in D_s} B_{r+s}(u,v).        \qquad (2)
```
To see this write the input as $`x+u+v`$ for uniform $`x,u,v`$. At fixed $`x,h`$, move the phase on the first vector caused by $u$ to the second vector, and that caused by $v$ on the second to the first, using conjugation where necessary. Absorb the diagonal signs as well. This leaves unit-ball vectors depending only on $u$ and only on $v$, respectively. For scalar kernel $`K(x+u+v)`$ their averaged inner product with that kernel has fourth power bounded by the box average. First use Cauchy in $u$ to remove its vector, giving a square norm averaged over $u$. Expand using $`v,v'`$. Then use Cauchy on $`v,v'`$ and the bound one on their inner product. The result has four scalar factors at the rectangle $`u,u',v,v'`$. Average over $`x,h`$ by convexity and shift $x$ to the first corner. The two differences are independent uniform in their respective spaces. They need not be disjoint spaces.

The issue is to control (2) **after** the public matrices are visible. Only $`j=r+s`$ is still uniform conditional on the matrices. The two spaces can encode information about $j$. We give a simultaneous estimate on individual pairs of directions. The unequal-weight case needs a separate argument.

## Cutting away rare Fourier terms

Let $`|u|_*`$ count nonzero two-bit blocks. Use widths $`|m-2k|\le k/100`$. Fourier expansion in $h$ gives
```math
 K_{j,h}(x)=\chi_j(x)\sum_t b_t(j)\chi_t(h+f(x)),\qquad
 b_t(j)=Q^{-1}\sum_y \chi_j(y)\chi_t(f(y)).
```
Delete terms with $`|C^\top t|\lt k/10`$, using ordinary binary weight here. Write tildes for expressions using this deletion. At fixed $t$ of weight parameter $`i=|C^\top t|`$, $`b_t(j)`$ has support at most $`4^i`$ in $j$, since the other cells contribute only a linear character. For uniform $j$ independent of $H$, the chance of deleting any nonzero term is at most
```math
              W^{-1} + ((Q-1)/W)2^{-k}\sum_{i\lt k/10}{k\choose i}4^i
                    \le O(2^{-0.31k}).
```
For $`t=0`$ the contribution is $`1/W`$ instead of a binomial expectation for that term. Call the pairs with no nonzero deletion good. This is an analysis event. The computation never tests it. For any pair the absolute contribution to (1) is at most $`\mu`$ before deletion, by averaging the load over $h$.

## The common moment calculation

For this section fix $`j,u,v`$. In $`\widetilde B_j(u,v)`$, averaging over $h$ makes the four labels sum to zero. In the expansion of its $p$-th power, allow restrictions on the label tuples alone, with $p$ a positive integer. In block $i$ the four labels have the form
```math
                t_i,\quad t_i+a_i,\quad t_i+b_i,\quad t_i+a_i+b_i .
```
Here $`b_i`$ is a direction in label space, separate from the Fourier coefficient notation. Write $D$ for the rank of the $`4p`$ labels, $d$ for the rank of all the $`a_i,b_i`$, and $S$ for the binary matrix with those $`4p`$ labels as columns. Use $`M=1+\mu`$. We will bound absolute values **after** expectation over the public random coefficients.

Expand each Fourier coefficient into its sum over $y$, pulling out $`\mu^{4p}`$ to use uniform averages. At every cell of the $`4p`$ words, averaging over the corresponding two columns of $A$ fixes the images under $S$ of the two length-$`4p`$ binary coordinate vectors. Their targets use the four shifts but are independent of the starting $x$'s because of the four-label sum. This costs $`2^{-2D}`$ per cell or $`W^{-D}`$ altogether. The two vectors at each cell are now independent uniform on translates of $`\ker S`$. The constant $a$ of $f$ cancels even if correlated with the columns.

There are at most $`2^{16p^2}Q^D`$ tuples of rank $D$ using the bound on the number of subspaces of $`\mathbb F_2^{4p}`$ for the row space followed by choosing the $m$ rows there. Counting all row spaces together, $`\mu^{4p}W^{-D} Q^D=\mu^{4p-D}\le M^{4p}`$. It remains to multiply $`2^{16p^2}M^{4p}`$ by any uniform bound on the remaining average. We use two bounds.

**Many independent differences.** At a cell with column $c$ of $C$, write $`u_*,v_*`$ for its two-bit directions. The product of the four outer signs $`\chi_j`$ is one. Averaging the two $x$ bits of each block in $`\chi_t(f(x+e))`$ leaves the conditions
```math
                  (c\cdot b_i)u_* + (c\cdot a_i)v_* =0
                       \qquad (1\le i\le p).
```
Indeed the quadratic and affine-linear terms in $x$ common to the four labels cancel and the polar form of the product interchanges the two bit indices. For a nonzero pair of directions the constraints contain one or more of the three lists $`a_i,b_i,a_i+b_i`$. Any two lists span all differences. At most one list has rank below $`d/2`$. The number of cells where a list of rank at least $`d/2`$ is required is at least
```math
                     t_*=\min(|u|_*,|v|_*,|u+v|_*).
```
For instance if only the list $`b_i`$ might have lower rank, every cell with $`v_*\ne0`$ works. The case of the sum list uses the cells where the directions differ. Independence of the columns of $C$ gives the multiplier $`2^{-d t_*/2}`$. The deletion can only reduce the probability of passing all these tests.

**Few independent differences.** Fix $C$ on a retained tuple. Let $E$ be the product of $p$ even-weight four-bit spaces. The restriction of $S$ to $E$ has image of dimension $d$, by the pair differences. At one cell the two coordinate vectors of the $y$'s have a bilinear phase with matrix $`{\rm diag}(S^\top c)`$, plus linear phases. Its rank restricted in both arguments to $E$ is twice the number of blocks with a nonzero four-bit pattern of $`S^\top c`$. In fact each pattern is even. Weight two gives a nonsingular pairing on the two selected coordinates, and at weight four the radical is the all-ones line. Further restricting both arguments to $`E\cap\ker S`$ loses at most $`2d`$ in rank. This is a lower bound on the rank on $`\ker S`$. Each block is active on at least $`k/10`$ cells by the deletion. Thus the summed rank is at least $`pk/5-2dk`$. The normalized average of a bilinear sign of rank $r$ on independent uniform affine inputs, with arbitrary added linear phases, has magnitude at most $`2^{-r}`$, by first averaging one input. For $`d\le p/20`$ this gives multiplier $`2^{-pk/10}`$.

In particular, for even $p$,
```math
 \mathbb E_H |\widetilde B_j(u,v)|^p
        \le 2^{16p^2}M^{4p} 2^{-p t_*/40}.                          \qquad (3)
```
If the three distances are comparable this already pays for selecting the directions after seeing the matrix. A rare short direction alongside a long one would make a direct union bound too costly.

## One short direction and one long one

Use the normalized Fourier coefficient in $h$
```math
 D_z(x)=\mathbb E_h \chi_z(h)\widetilde K_{j,h}(x)
                  \widetilde K_{j,h}(x+u),\qquad
 b_z(u,v)=\mathbb E_x D_z(x)D_z(x+v),\qquad e_z(u)=b_z(u,0).
```
Thus $`\widetilde B_j(u,v)=\sum_z b_z(u,v)`$, $`|b_z(u,v)|\le e_z(u)`$. On a good pair
```math
             \sum_z e_z(u)\le M_4=Q^{-1}\sum_c X_c^4
```
by Parseval, Cauchy and uniform $h$. Also $`\mathbb E_H M_4=O(M^4)`$. Indeed any one to three distinct augmented words are linearly independent. For four distinct, rank below four requires their sum to vanish, giving at most $`W^3`$ tuples of rank three. Sum the contributions $`Q^{-{\rm rank}}`$ including repetitions.

In the four-label expansion $`b_z(u,v)`$ simply selects $`a_i=z`$. We need two consequences, for even $`p\ge40`$.

- For $`\sum_z e_z(u)^p`$ all $`a_i`$ are the same, so $`\{b_i\}`$ has rank at least $`d-1`$. The first calculation at $`v=0`$ therefore gives $`2^{-(d-1)|u|_*}`$. Using the other calculation at small $d$,
```math
      \mathbb E_H \sum_z e_z(u)^p
        \le 2^{16p^2}M^{4p}2^{-p|u|_*/40}.                        \qquad (4)
```
There is no extra $Q$ for summing $z$, as each label tuple has just one such value.

- Split $`(\sum_z b_z(u,v))^p`$ by the rank of its $p$ values of $z$. Denote the rank at least $`p/2`$ part by $`R(u,v)`$. In its square there are $`2p`$ blocks and the list of first differences has rank at least $`p/2`$. For $`|v|_*\ge2|u|_*`$, at least $`|v|_*/2`$ cells have $`u_*=0,\ v_*\ne0`$, giving
```math
      \mathbb E_H |R(u,v)|^2
       \le 2^{64p^2}M^{8p}2^{-p|v|_*/4}.                           \qquad (5)
```

For the lower-rank part, choose independent positions in at most $`2^p`$ ways. Each remaining position has at most $`2^p`$ choices and there are at least $`p/2`$ such positions. On good pairs, with $`E_u=\max_z e_z(u)`$, its absolute value is at most
```math
                       2^{p+p^2}(M_4 E_u)^{p/2}.
```
Indeed each independent position costs at most $`M_4`$ after summation and $`E_u\le M_4`$. This rank split permits logarithmic distance even when the other direction has full weight.

## Uniform bound and width average

For clarity take $p$ the smallest even integer above $`1024\log_2(6k)`$, using $p$ now only as a moment order. Suppose $`s_0=\lfloor L/64\rfloor\ge 65536p`$. Work at each fixed $j$, keeping the event of no deletion only when stated. Relabel a parallelogram by making $u$ a shortest nonzero side or diagonal. All three differences give the same parallelogram on relabeling. For pairs with $`t_*\ge s_0`$, this means $`|v|_*\ge|u|_*\ge s_0`$.

There are at most $`(6k)^a`$ directions of block weight at most $a$ for $`1\le a\le k`$, by listing the changed cells and one of three values there, with padding. For $`|v|_*\le2|u|_*`$, at fixed $`|u|_*=a`$ the union bound in (3) costs at most $`(6k)^{3a}`$. Take the $p$-th root after summing. The expected maximum of $`|\widetilde B_j|`$ on these pairs is at most $`O(M^4 2^{-s_0/80})`$. Explicitly the exponent before taking roots, besides $`M^{4p}`$, is at most
```math
                    16p^2+3a\log_2(6k)-pa/40 ,
```
summable geometrically with the stated slack. The same bound holds for the expected maximum of $`E_u`$ over all $`|u|_*\ge s_0`$ using (4). For $`|v|_*\gt2|u|_*`$, at fixed $`|v|_*=a`$ use at most $`(6k)^{2a}`$ pairs and (5). The expected maximum of $`|R|^{1/p}`$ is at most $`O(M^4 2^{-s_0/16})`$ after the $`2p`$-th root. The low-rank part contributes at most $`2^{p+1}\sqrt{M_4\max_u E_u}`$ on good pairs after the $p$-th root. Cauchy gives the following joint bound, uniform in the fixed $j$:
```math
  \mathbb E_H\left[1_{\rm good}\max_{t_*\ge s_0}|B_j(u,v)|\right]
                         \le O(M^4 2^{-s_0/200}).                    \qquad (6)
```
An empty maximum is zero. We never take a union over the families of spaces or assume that a protocol selected before the matrix is known suffices.

For independent uniform differences in the two spaces in (2), the chance that one of the three block weights is below $`s_0`$ is at most $`3\cdot 2^{-L/2}`$. Each is uniform on a space of dimension at least $L$, including their sum. Project onto $L$ independent bits and count the binary ball of radius $`2s_0`$. On these pairs use $`|B_j|\le M_4`$ by Hölder. Average (2) over good pairs and coefficients, using (6) and that $j$ is uniform. On bad pairs use the direct first moment. This yields
```math
                    \mathbb E_H J \le O(M 2^{-s_0/800}).
```
Averaging includes any fixed-field choices of the protocol, since the estimates hold simultaneously. Thus by the column comparison and the expected size-biased load at most $M$, the average verified mass at this width is at most $`O(M2^{-s_0/1600})`$. Take the minimum with $`\mu,6/\mu`$ for the joint forced and verified mass, including the other widths by the force tails alone. At widths outside the band their sum is $`O(2^{-k/100})`$. The [same two geometric sums](reading-a-pauli-record-before-reversing-the-public-decoder.md#non-clifford-prefix-gates-and-the-actual-law) and the actual width and forcing probabilities now give $`O(2^{-s_0/3200})`$ conditional verified mass.

As before this bounds the honest sign with a fair failure output and the unverified word sign if the candidate law does not use the parity mask. Verification, the two trial conventions, controlled phase access and the full adjoint stay charged. A solver using a fresh nonlinear look at the right side or a general mask-dependent scoring rule is outside the test.

## Checks and limits

The [two-player step](https://arxiv.org/pdf/1811.11068#page=15) of Bannink, Briët, Buhrman, Labib and Lee, Proposition 4.1 and the proof in Section 4, supplies the box comparison after fixing the origin and $h$. The game questions there are independent. Here the choices of space depend on the public matrix. The extra estimate is simultaneous in the directions in (6). The [earlier decoding comparisons](reading-a-pauli-record-before-reversing-the-public-decoder.md#checks-and-unresolved-step) apply on these same inputs. No computational hardness or priority assumption is used.

The [column and moment checks](../experiments/masking_and_unmasking_every_flip_of_a_public_decoder.py) at `2b21aea49` keep the joint flips, select different commuting tests according to the joint eigenvalues, including data $Y$ and work $Z$ factors, and use complex unitaries on their eigenspaces. Eighteen scrambled product instances at one and two cells give mean verified mass $`0.27377291`$ across right sides before conditioning, with mean $`J=0.27380213`$. All 2,448 ordered pairs in (2) passed. Inserting dephasing in $r$ makes every physical output word uniform, with mean success $`1/Q`$ at that width. Keeping $r$ coherent on the invertible affine control gives success one. The complete trial signs were checked on 52 live and 20 dead calls.

For $`k=m=2,j=3,u=5,v=4`$ in little-endian integer notation, all 4,096 pulled-back matrices give the same average as expanding the ordered terms then summing the surviving linear images. The truncated second moment, split by rank below two versus rank two for the first differences, is
```math
            (83\,047\,219\,200-805\,306\,368)/268\,435\,456.
```
The second part can be negative, which is why (5) estimates its square. Separately, 16,384 individual compressed rank checks include 1,728 losses of four. The four-cell replay includes equal, zero, short and long differences and both Fourier deletion outcomes. None of these sizes is in the asymptotic range of the stated sufficient constants.

[Lean 4.19](../lean/MaskedReturnBox.lean) verifies `corners`, the vector estimate before averaging over the origin, and `one` and `both`, the finite-dimensional rank losses on restriction, at trust zero with standard axioms. The moment counts, Pauli reduction and forcing estimates are handwritten. A vanishing cost for the first mask read alone still leaves unrestricted computation in the logical registers. The initial orientation on arbitrary public inputs is unresolved.
