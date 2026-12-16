# Choosing the masked clause directions after the old label

December 16, 2026. QBIAS, family 947. The [masked flip test](masking-every-data-flip-before-looking-for-the-public-sign.md) kept the same space of translations on all the conjugate branches $h$ of the old decoder label. Here each branch may choose a different space. This extra freedom is real even in a decoder followed by its own exact inverse.

Keep all notation there. In particular, $k$ proper signed product cells give $`W=4^k`$ words, $`f(x)=a+Ax+Cq(x)`$ at width $m$, $`Q=2^m`$, where $`A,C`$ are jointly uniform on $`m\times 2k,m\times k`$ binary matrices. The right side $b$ is uniform. The old label is used in the original single phase. We do not give an independent copy of $b$ to the decoder. For a conjugate branch $h$ the return $`V_h`$ must still be independent of $b$. General contractions are allowed in this comparison. All averages use original mass, with no conditioning on a favorable work value.

**Result.** The same exponential bound for verified probability conditional on forcing holds when the second space is $`D_{r,h}`$ of dimension at least $L$, varying arbitrarily with the joint flip outcome $r$, the old branch $h$ and the same public fields. In particular inverse-polynomial success requires $`L=O(\log k)`$. There is still no restriction on how much work survives elsewhere. We use the components of the returned column, not a distribution on forward guesses.

## The uniform estimate needed

Use the block weight $`|x|_*`$ counting nonzero pairs in a word, and $`\chi_j(x)=(-1)^{j\cdot x}`$. For the rest of the proof $`\mathbb E`$ on free word and frequency variables denotes independent uniform averaging. Set
```math
 \begin{aligned}
 K_h(x)&=\sum_{y:f(y)=f(x)+h}\chi_j(y+x),\\[0pt]
 B_h(u,v)&=\mathbb E_x \prod_{e\in(0,u,v,u+v)}K_h(x+e),\\[0pt]
 \widehat B_z(u,v)&=\mathbb E_h \chi_z(h) B_h(u,v).
 \end{aligned}
```
Keep multiplicities and suppress $j$ in these expressions. Our new estimate, for a sufficiently small absolute $`\nu\gt0`$ and $`|m-2k|\le\nu k`$, is
```math
  \Pr_{A,C,h}\left[
   \max_{j,u,v}|B_h(u,v)-\widehat B_0(u,v)|\gt 2^{-\Omega(k)}
   \right]\le 2^{-\Omega(k)} .                                      \qquad (1)
```
The constants in the two exponents need only be positive. For example $`h=0`$ can be exceptional. There is no such exception in the maximum over directions or the signs $j$.

To apply (1), at fixed $`r,s,h`$ the fourth-power comparison of the [ordered test](masking-every-data-flip-before-looking-for-the-public-sign.md#an-ordered-four-corner-test) holds with $`B_h`$, averaging only over $x$ in that comparison. On the good event replace it by $`\widehat B_0`$ with the stated additive error. The previous estimates at (6) are simultaneous in the two directions for fixed $`j=r+s`$. The binary-ball argument also works at fixed $h$. The pairs with a Fourier deletion in that proof are exceptional independently of $h$, so their actual contribution is bounded by averaging the unsigned load over $h$ as before. For a bad instance of (1) we can discard the **whole** dephased verified mass on $h$, which is at most one. Then apply the [same column and width average](masking-every-data-flip-before-looking-for-the-public-sign.md#uniform-bound-and-width-average), with the thinner band and an additional exponentially small term. In detail, $`M=1+W/Q`$, so the column estimate gives an extra $`O(\sqrt M\,2^{-\Omega(k)})`$. Taking the minimum with the force tails before summing over widths still gives $`2^{-\Omega(k)}`$. This proves the result, again above the large absolute logarithmic cutoff there.

## Every nonzero two-factor frequency

We give details of (1). The following hierarchy fixes constant choices. Take $`\tau=1/4096`$. Below, $`\eta`$ is a small positive constant for a load cap $`2^{\eta k}`$. Both $`\eta`$ and $`\nu`$ can be chosen arbitrarily small with $`\nu\lt\eta/2`$. We will fix their order at the end. Integer moments are large constants independent of $k$.

Except for probability $`2^{-\Omega(k)}`$, $C$ has column rank $k$, and every nonzero $z$ has
```math
     S_z=\{i:\text{the two entries of } A^\top z
          \text{ and the entry of }C^\top z\text{ at }i
          \text{ are not all zero}\},\qquad |S_z|\ge k/16 .
```
This follows from the binary rank union bound and
$`Q\,2^{-3k}\sum_{i\le k/16}{k\choose i}7^i=2^{-\Omega(k)}`$.
Also the maximum load $`N=\max_c\# f^{-1}(c)`$ is at most $`2^{\eta k}`$ except with exponentially small probability. Translate off $a$. For each bucket the expected $n$-th load moment is bounded by $`2^{n^2}(1+W/Q)^n`$. Count $n$ words by the row space of their $`2k\times n`$ column matrix. At rank $d$ there are at most $`W^d`$ choices per row space and probability at most $`Q^{-d}`$ after averaging $A$ at fixed $C$. Choose $n$ large enough to sum over the $Q$ buckets.

For $`D_z(x)=\mathbb E_h\chi_z(h) K_h(x)K_h(x+u)`$ we claim, simultaneously,
```math
             \max_{j,x,u,\ z\ne0}|D_z(x)|\le 2^{-\tau k/3} .          \qquad (2)
```
Again there is an exceptional probability $`2^{-\Omega(k)}`$. To see this take $`\Delta=f(x)+f(x+u)`$ and fix the difference $d$ of the two output words in the sum over the two factors. Up to a sign, its contribution is
```math
          Q^{-1}\sum_{y:f(y)+f(y+d)=\Delta} \chi_z(f(y)).
```
At a nonzero cell of $d$ the derivative of the product is a nonconstant affine bit. At each zero cell of $d$ the input bits are still free. Their signed normalized sum has magnitude at most $`1/2`$ if the cell is in $`S_z`$, by the four-bit-pattern product table. With $C$ injective the absolute contribution is at most
```math
  (W/Q)\,2^{-|d|_*}\,2^{-|S_z\setminus {\rm supp}(d)|}\,
     1_{\Delta\in A d+C q(d)+{\rm span}\{C_i:d_i\ne0\}} .            \qquad (3)
```
Here $`d_i`$ is the two-bit cell, and $`C_i`$ the column. Sum directly up to weight $`\tau k`$, using
$`\sum_{i\le\tau k}{k\choose i}3^i\le 2^{k/100}`$ for large $k$.

For larger weights drop $`W/Q`$ for now. Work with any fixed set $S$ of size at least $`k/16`$ and any $`\Delta`$, so their dependence on $A$ will cause no problem. Raise the sum of the remaining nonnegative terms of (3) to the $n$-th power. Choose $l$ independent displacements among its positions in at most $`2^n`$ ways. Each other position has at most $`2^n`$ choices and costs at most $`2^{-\tau k}`$. In the independent positions the values of $`A d`$ are independent uniform. Each indicator costs at most $`2^{|d|_*}/Q`$ in expectation. Summing over that displacement costs
```math
                  (W/Q)(7/8)^{|S|}
```
or less, since a uniform block is zero with probability $`1/4`$. This is at most $`2^{-\tau k}`$ for small $`\nu`$. The moment is at most $`2^{n+n^2-\tau kn}`$. Use Markov at $`2^{-\tau k/2}`$ with $n$ large enough to sum over $`2^k Q`$ choices. Restoring the leading $`W/Q`$ and the short displacements proves (2) if $`\nu\lt \tau/12`$.

## Every nonzero four-factor frequency

Let $`\omega=1/64`$. There is an absolute constant $`\lambda\gt0`$, independent of how small we subsequently choose $`\eta,\nu`$, such that
```math
            \max_{j,u,v,\ z\ne0}|\widehat B_z(u,v)|\le2^{-\lambda k}  \qquad (4)
```
outside exponentially small probability.

We may relabel the four corners, taking $u$ shortest and $v$ longest among the three differences. First suppose $`|v|_*\lt\omega k`$. In the full Fourier expansion of the four factors over $h$, the four labels sum to $z$. On cells outside the supports of $`u,v`$ the remaining dependence on $x$ is just $`\chi_z(f(x))`$ restricted to these cells. There is no multiplicity loss here. For fixed other cells, varying those outside changes each $`f(x+e)`$ by the same amount. All four factors $`\chi_j(x+e)`$ multiply to one. Thus this is just a translation in $h$ of the product, whose Fourier coefficient costs at most $`N^4`$ in magnitude. This gives $`N^4 2^{-(1/16-2\omega)k}`$.

Otherwise use
```math
    \widehat B_z=\sum_a b_a,\qquad
    b_a=\mathbb E_x D_a(x)D_{a+z}(x+v).
```
We have $`\sum_a |b_a|\le N^4`$ by Parseval and Cauchy. By (2), $`\max_a |b_a|\le 2^{-\tau k/3} N^2`$ since $`z\ne0`$. Expand the $p$-th power for a large even constant $p$. The terms with $p$ values of $a$ spanning dimension below $`p/2`$ sum in absolute value to at most
```math
                2^{p+p^2}N^{4p}2^{-\tau kp/6}.
```
Choose the independent positions and sum the costs there. Use the maximum in all the others, allowing $`2^p`$ choices per position.

For the high-rank sum square first. There are now $`n=2p`$ blocks and the combined list of the $`a_i`$'s has rank at least $`p/2`$. The four labels at a block are
```math
                 t_i,\quad t_i+a_i,\quad t_i+b_i,\quad t_i+a_i+b_i+z ,
```
with $`b_i`$ here a second direction, independent of the notation for scalar costs. As in the [averaged moment](masking-every-data-flip-before-looking-for-the-public-sign.md#the-common-moment-calculation), expand in output words. If $S$ is the $`m\times4n`$ label matrix of rank $D$, averaging over $A$ costs $`W^{-D}`$. For each cell it fixes the images under $S$ of the two output coordinates, now depending on the $n$ origin cells only through their two-bit sum. The normalization, number of row spaces, choices of labels and linear constraints together cost at most $`2^{16n^2}M^{4n}`$ before further savings.

Fix the two-bit sum of origins at each cell, then the output words subject to the linear constraints. The origins are still independent across cells. At a cell with column $c$ of $C$ there are two cases.

- If $`c\cdot z=1`$, the quadratic part on the $n$ origins is the dot product of their two binary coordinates with each other. Each is uniform on a parity slice. Restricting the pairing loses rank at most two. The magnitude after averaging is at most $`2^{2-n}`$.
- If $`c\cdot z=0`$, only a linear phase on the origins remains. Its average is zero unless
```math
                    (c\cdot b_i)u_*+(c\cdot a_i)v_*
```
is constant across $i$ at this cell. Here the star on a direction denotes its two-bit value at that cell. Equivalently $c$ must annihilate all pair differences in one or more lists chosen from $`a_i,b_i,a_i+b_i`$.

If $`|v|_*\ge2|u|_*`$, at least $`|v|_*/2`$ cells require the first list in the second case. Otherwise at least that many require a list of rank at least $`p/4`$. Indeed any two lists together span all $`a_i`$, and the shortest of the three block distances exceeds half the longest. At those cells the second case has probability at most $`2^{1-p/4}`$, as taking pair differences costs at most one dimension. Averaging the two cases gives a multiplier at most $`2^{-p/8}`$ per such cell for large $p$. The columns of $C$ are independent. The second moment of the high part is therefore at most
```math
                  2^{64p^2} M^{8p} 2^{-\omega p k/16}.
```
Taking $p$ large enough and then $`\eta,\nu`$ sufficiently small gives (4) by Markov and a union bound over $`W^3 Q`$ choices. For example we may use $`\lambda=\tau/32`$ and test both parts against $`2^{-2\lambda pk}`$.

## Why individual Fourier coefficients do not yet suffice

There are $`Q-1`$ nonzero frequencies, far too many for direct summation in (4). We now show how to account for their joint contribution. Put $`\delta=\lambda/16`$. Raise the difference in (1) to a large even power $p$, which may differ from that in (4). A tuple of frequencies $`z_i\ne0`$ contributes with the sign $`\chi_{\sum_i z_i}(h)`$. Use two dimensions
```math
               g={\rm rank}\{z_i\},\qquad g'={\rm rank}\{C^\top z_i\}.
```

For $`g'\lt\delta p/2`$ and $`g\lt\delta p`$ apply (4). There are at most $`2^{p+p^2}Q^{\delta p}`$ tuples and each term costs at most $`2^{-\lambda k p}`$. For $`g'\lt\delta p/2`$ and $`g\ge\delta p`$, square the sum. At fixed labels in the first copy this rank drop has probability at most $`2^{p^2-\delta pk/2}`$, by restricting $`C^\top`$ to the span of a basis and counting subspaces containing its rows in those coordinates. The $A$ constraints cost $`W^{-D}`$ as before, with $D$ computed on all $`8p`$ Fourier labels. This calculation holds even at fixed $h$. Hence the squared expectation bound for this second part is
```math
                       2^{65p^2}M^{8p} 2^{-\delta p k/2}.
```
No conditioning on (4) is needed in this square.

It remains to estimate $`g'\ge\delta p/2`$. Here we must use the actual received word. Assume $C$ has full column rank and apply an invertible change of row coordinates depending only on $C$. The two parts of $f$, after removing the constant, are
```math
           \bar A x,\qquad A' x+q(x).
```
The last $k$ Fourier coordinates are precisely $`C^\top z`$. The matrices $`\bar A,A'`$ remain jointly uniform. Split $`h=(\bar h,h')`$ correspondingly. Except with probability at most
$`2^{k/100-(m-k)}`$, the coset $`\{d:\bar A d=\bar h\}`$ has no word of block weight below $`\tau k`$. This uses **uniform** $h$. On this event every odd sum of any number of members of this coset is also long. An empty coset is allowed.

## A triangular test on odd sums

First remove the restrictions $`z_i\ne0`$ by inclusion-exclusion. If $`p-b`$ positions have been set to zero, factor out $`\widehat B_0^{\,p-b}`$, bounded in magnitude by $`N^{4(p-b)}`$ on the load event. In the remaining $b$ positions we have the condition that the rank of the **last** frequencies be at least $`\delta p/2`$, with unrestricted first frequencies. Now sum the first frequencies by Fourier inversion. This is exactly evaluation at $`\bar h`$. Thus for each of the four factors with input $`x_i+e`$ the displacement
$`d_l=y_l+x_i+e`$ must satisfy $`\bar A d_l=\bar h`$. Only an indicator on the last $k$ coordinates remains to be expanded. The cost of removing the restrictions is $`2^p`$ summands, at constant $p$.

Square this remaining sum and multiply by the indicator of the long-coset event. There are $`n=2b`$ blocks, $`4n`$ displacements, and an active Fourier matrix $T$ of size $`k\times 4n`$. Its columns are the last-coordinate Fourier labels of the individual factors. Their sums over the respective blocks must have rank at least $`\delta p/2`$. Write $`R\subseteq\mathbb F_2^{4n}`$ for the row space of the displacement matrix with columns $`d_l`$, and $`a=\dim R`$.

1. The first-coordinate equations cost at most $`2^{-(m-k)a}`$ after averaging $`\bar A`$, even at fixed $`\bar h`$. We can also require that all odd sums of these displacements be long, because all lie in the same coset. For given $R$ there are at most $`W^a`$ displacement matrices.
2. Averaging $`A'`$ requires every row of $T$ to belong to $`R^\perp`$. Without any other tests these labels and the normalization $`2^{-4nk}`$ cost $`2^{-ka}`$.
3. Average the origins $`x_i`$ with the displacements fixed. The sign from $j$ depends only on these displacements. At cell $c$ the derivative of $q$ leaves the two conditions per block
```math
     \sum_{l\text{ in block }i} T_{cl} (d_l)_{c,s}=0,\qquad s=1,2.
```
Here $`(d_l)_{c,s}`$ denotes one of the two bits at that cell. Index interchange in the polar form does not affect the pair of conditions. We will count their rank even though $T$ itself was summed coherently.

Work modulo $R$ on binary vectors of length $`4n`$. The block indicators $`J_i`$ consisting of four ones each must span dimension at least $`\delta p/2`$ in this quotient. Otherwise no $T$ as above could attain the required rank. Greedily pick a block with indicator outside the span of **all individual coordinate vectors** of previously picked blocks. Stop when all indicators are spanned. Each choice adds at most four dimensions, so at least $`\delta p/8`$ blocks were picked.

For each picked block take a functional on the quotient killing all previous individual coordinates and equal to one on its own indicator. It selects an odd number of positions within this block. The corresponding sum of their displacement columns has at least $`\tau k`$ active cells. In each of those cells one of the two conditions in step 3 has coefficient vector on which the functional equals one. At that cell the vectors so selected from all contributing blocks are independent modulo $R$ by triangularity, even if different bits were selected at different blocks. Their total rank across cells is at least $`\tau k\delta p/8`$. This gives an additional factor $`2^{-\tau k\delta p/8}`$ in the count on $`R^\perp`$. This argument uses only the existence of an admissible label matrix at this $R$. After specifying the independent conditions one can drop the rank test on the label matrix when counting.

There are at most $`2^{16n^2}`$ row spaces. Multiplying the three bounds, using $`W^a 2^{-ma}\le M^{4n}`$, bounds the expected square times the long-coset indicator by
```math
                 2^{64p^2} M^{8p} 2^{-\tau k\delta p/8}.              \qquad (5)
```
The expectation in (5) can be taken conditional on any full-rank $C$, with any fixed transformed value of $h$. It is the probability of the discarded short-coset event that uses uniform $h$. This is why a supplied special value of the old label cannot simply be substituted here.

Take, for example, $`\eta=\tau\delta/4096,\ \nu=\eta/4`$. Use Markov at $`2^{-\tau\delta pk/64}`$ in absolute value on the sums whose second moments were bounded, before restoring the factors $`N^{4(p-b)}`$. These estimates allow the union over $`W^3`$ triples and $`2^p`$ subsets for large enough fixed $p$. With exponentially high probability all restored terms together and the small-rank bound are at most $`2^{-\tau\delta pk/128}`$ for large enough $k$. Take the $p$-th root to obtain (1).

The rank test on the four-frequency differences and the rank test on the block sums do different work. The former sees a long direction even when another is short. The latter uses common displacement information from the unconditioned old label. In particular no simultaneous choice of directions made in advance of the public matrix, the masked read and the old label was assumed.

## A return with no common direction

For $`3\mid 2k`$, split the data bits into triples. Use the phase $`P(x)`$ given by minus one for each all-one triple, multiplied over triples. For an invertible binary matrix $G$ on the data at $`m=2k`$, take the decoder with entries
```math
                      U_{t,x}=W^{-1/2}\chi_t(Gx) P(x).
```
Guess the output index itself. The conjugated sign on $h$ sends $x$ to $`x+d`$, $`d=G^{-1}h`$, with sign $`P(x)P(x+d)`$. On each triple any translation by the local portion of $d$ preserves the sign. If that portion vanishes the entire triple is available. Thus at fixed $h$ at least $`2k/3`$ independent directions work. Yet no nonzero direction is valid on every $h$, even allowing sign changes independent of the input. Such a direction $u$ would make $`P(x)P(x+u)`$ a constant times a character, since every first difference would be constant. On a triple with $u$ nonzero it has a nonzero quadratic coefficient, which is impossible. This control uses only cubic signs, an invertible linear map and Walsh gates. It also works inside the masked construction using a different $G$ according to a chosen parity of $r$.

Take $`G=A`$ on the event it is invertible and $C$ has full column rank. The uniform-right-side success with a **common** matrix is exactly $`(5/8)^k`$. Indeed $`y=x+A^{-1}h`$ fixes $x$ given $`y,h`$, so there is no cross term between those inputs. The verified fraction is the probability that independent words $`x,y`$ have equal product vectors, giving $`5/8`$ per cell. This is a comparison inside the restricted model. The occurrence of these matrix ranks is not a subroutine for fixing any right side.

The [replay](../experiments/choosing_masked_clause_directions_after_the_old_label.py) at `45a9ca157` checks six actual scrambled three-cell inputs and both choices of parity branch, before conditioning on forcing. The 768 direction sets have sizes four, sixteen and 64 with multiplicities 588, 168 and 12. Each common-matrix verified probability is $`0.244140625`$. Varying the matrix by the parity of the mask outcome gives mean verified mass $`0.08339437`$ and mean dephased $`J=0.08341471`$. The check retains all mask outputs and all old labels. It verifies 24 original signed trials. For two cells the script also tests 15,360 signed displacement charges and 262,144 Fourier products, including a nonvanishing difference from dropping the exclusion of zero frequencies.

On the displacement side it checks all 196,608 two-block tuples in three nonzero cosets on two cells. For six cells the first coordinates come from the quotient of actual coefficients. The script extracts the odd subset and the independent conditions in 940 cases. The maximum total triangular charge was 43. Merely requiring each individual displacement to be long fails on the zero coset. In four cells take the two blocks of little-endian displacements
```math
              (5,10,15,5),\qquad (80,160,240,80).
```
Use the eight quotient columns $`(1,2,1,2,4,8,4,8)`$. Each displacement has block weight two, the indicators span dimension two modulo the row space, but the extra rank of the origin conditions is zero. The first three displacements in either block sum to zero. This rules out replacing the odd-sum hypothesis by separate bounds on each displacement.

[Lean 4.19](../lean/OddShiftCharge.lean) verifies `triangular` and `total` at trust zero with standard axioms. These give the independence test and total rank given the ordered witnesses and cell counts. Finding them in the quotient, the probability estimates and the transfer back to signed histories are handwritten. We grant the [same prior comparisons](masking-every-data-flip-before-looking-for-the-public-sign.md#checks-and-limits) concerning two-player Cauchy, Pauli records and decoding. For the rank counting, [Linial and Mosheiff, Proposition 1 and Section 2.1](https://arxiv.org/pdf/1806.08392#page=5) use the random kernel probability and the moments of the number of codewords of one weight. Here an affine constraint at fixed rank costs the same when consistent. Its rank alone does not account for the signs at four corners, as the zero-coset control illustrates. The directional exclusion leaves the public bias on arbitrary inputs unresolved. Unrestricted decoding, dependency of the second space on its own measured answers and direct signed scoring beyond the specified mask rule remain open.
