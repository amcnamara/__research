# Sorting the sides of a planted index

December 17, BIAS, r1879, family 947.

Can one obtain a constant planting mean in [the paid direction](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#the-paid-terms) if different parts of the observation may be simple on **opposite** groups of old pins? For the class below, no. The comparison uses the actual paid sign, including a parity of all the additional genuine readings chosen after seeing the challenge. The error decreases as an inverse power. The last control explains why that still leaves open the [sufficient address comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress).

Grant [the common-row estimate](a-joint-sign-and-missing-row-views-of-the-genuine-address.md) at `c3df513c1`. Its last conditioning needs a common row. For example, as the supervisor pointed out, on two strings with two bits apiece take

```math
       x_0 y_0 y_1 + x_0 x_1 y_0 .
```

Here and below use binary addition on bits. XOR over all four $x$ strings gives $`y_0`$, and over the $y$ strings gives $`x_0`$. Local additions can only complement these vectors. A single affine dependence on the same row across both summands is impossible.

## An exact index calculation with matrices

Let $s$ be uniform on $`\{0,1\}^b`$ and $i$ independent uniform on $`[b]`$. Let $`A_s,B_i`$ be arbitrary binary square matrices of size $D$. Write $`S_b`$ for a sum of $b$ independent fair signs and $`\kappa_b=\mathbb E|S_b|/b`$. Then

```math
 \frac1D\mathbb E_{s,i}\,\mathrm{rank}(A_s+B_i+s_i I)
      \ \ge\ \frac{1-\kappa_b}{2}.
 \qquad (1)
```

Equality is possible even for scalar matrices. Use zero for $`B_i`$ and the majority bit of $s$ times the identity for $`A_s`$, breaking ties arbitrarily.

Initially put $`L_s`$ equal to the graph of $`A_s`$ in $`2D`$ dimensions. For each $i$ use the two testing spaces $`M_i^a`$ given by the graphs of $`B_i+aI`$. These have zero intersection. The nullity in (1) equals the score $`\dim(L_s\cap M_i^{s_i})`$.

Process coordinates in order. At coordinate $j$, for every pair of strings differing just there, replace their two spaces $`P,Q`$ by $`P\cap Q`$ on the zero side and $`P+Q`$ on the one side. For a fixed index $i$, count its original score until the step $i$. Starting with the result of that step count $`s_i\dim L_s`$ instead. The sum of the counts for this index never decreases.

* Before the step $i$, both testing spaces in a pair coincide, say at $M$. The sum of $`P\cap M`$ and $`Q\cap M`$ lies inside $`(P+Q)\cap M`$, and their intersection is exactly $`(P\cap Q)\cap M`$. Use the dimension formula.
* At the step $i$, the two counted intersection spaces are disjoint and lie in $`P+Q`$.
* Afterwards the factor $`s_i`$ agrees within a pair, whose total dimension is preserved.

This is [the finite-dimensional sorting lemma](../lean/SortingTheIndexInARankComparison.lean) at `58c014d9c`, with the coordinate flips as its involutions. No common eigenbasis or equality of the intermediate dimensions is needed. Let $`d_s`$ be the final dimension. It lies between zero and $`2D`$ with mean $D$. Since $`2|s|-b`$ has mean zero,

```math
 \mathbb E_{s,i}\dim(\mathrm{graph}(A_s)\cap M_i^{s_i})
 \le \mathbb E_s \frac{|s|}{b}d_s
 =\frac D2+\frac{\mathbb E_s (2|s|-b)(d_s-D)}{2b}
 \le\frac D2(1+\kappa_b).
```

This proves (1). The same bound applies if there are additional arguments to $`A_s`$ sampled conditionally on $s$ without using $i$. Draw one such argument separately for every $s$ before applying (1).

## Disagreement on two rows

Take $`b=2^a`$ with $`a\ge 1`$. The first row $x$ contains $`bR`$ independent uniform groups of $`r=2m_0+1`$ bits and the second $y$ contains $a$ such groups. Their majorities give $`u_i\in\{0,1\}^R`$ and the index $`v\in[b]`$, respectively. All are independent and uniform. Let

```math
       f(x,y)=f_1(x,y)+f_2(x,y),\qquad
       \deg_y f_1\le d,\qquad \deg_x f_2\le d .
```

The coefficients on the other side can be arbitrary. Let $`d\le m_0`$ and take fixed masks $`\lambda_i`$ of length $R$. Write $`\zeta`$ for the fraction of zero masks. Put

```math
 p_0=\frac{\sum_{j=0}^{m_0-d}{r\choose j}}{2^{r-1}},
 \qquad \alpha=p_0^{bR+a}.
```
Then

```math
 \left|\mathbb E_{x,y}(-1)^{f(x,y)+\lambda_v\cdot u_v}\right|
 \le 1-\alpha+\alpha\kappa_b+\zeta.
 \qquad (2)
```

First suppose every mask is nonzero. Use the interpolation on the two majority fibers in [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola v2, pages 4–5](https://arxiv.org/pdf/2609.28839v2#page=4). In either fiber the ordinary monomials of degree at most $`m_0`$ form a basis of all functions. Indeed evaluation on the lower half is triangular under inclusion, and complementing the variables preserves the space. Use the same ordered list on each fiber. Tensor these bases over all the groups.

On fixed fibers $`(u,v)`$, multiplication by the disagreement bit in (2) has rank equal to the number of disagreements, by taking the point basis. In the monomial basis keep just the rows and columns indexed by tuples of degree at most $`m_0-d`$ in **every group**. Their count $D$ is the fraction $`\alpha`$ of the fiber size. This compression cannot raise rank.

The compressed multiplication by $`f_1`$ gives a matrix depending only on $u$. Indeed expand $`f_1`$ in the $y$ monomials with coefficients depending arbitrarily on $x$. Multiplying a retained input monomial by a $y$ term stays within degree $`m_0`$ per $y$ group, with the same output monomial in every $y$ fiber after removing repetitions. The arbitrary coefficients act only on $x$. The argument for $`f_2`$ exchanges the two sides. Thus the compressed sum has precisely the form of (1), with $`s_i=\lambda_i\cdot u_i`$ independent and fair. Average (1) over fibers. This gives disagreement fraction at least $`\alpha(1-\kappa_b)/2`$. Flip $f$ for the reverse inequality.

For zero masks, replace just those demands by independent fair bits before applying (1), leaving the two functions unchanged. The signed expectation at such an index is then zero. Restoring it costs at most $`\zeta`$, proving (2). By Cauchy $`\kappa_b\le b^{-1/2}`$, and $`1-\alpha=O((bR+a)d/\sqrt r)`$ by bounding each omitted binomial coefficient by the central one.

## Price on the printed observations

Use these rows as varying pins in the [old end of the genuine generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Produce the majority bits, then each indicator of $`v=i`$ on the second row. Give each indicator its own position. Make the **only** gates using both rows the $`bR`$ individual ANDs with outputs

```math
               C_{ij}={\bf1}_{v=i}u_{ij}.
```

Use [the linear-size majority circuit](a-joint-sign-and-missing-row-views-of-the-genuine-address.md#the-combined-rule), complete gates on distinct names and properly padded pins, including any unused positions. The old size is $`O((bR+a)r+ab)`$. All non-cross positions depend on just one side. The unique old word with leading one is $W$. The fixed diagram is available, even under public renaming and polarity changes.

Consider [the fixed-slot version of (1) at the paid gates](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#the-paid-terms). Take a uniform challenge $P$. The target parity is $`(P+v_d)W`$, where $`v_d`$ here denotes a fixed slot offset, unrelated to the degree bound. For a mixture of slots freeze the chosen slot first, independently of the measurements and the pins. Unpaid slots contribute zero. Use the actual projection coupling from that note, so the $t$ auxiliary readings are $`z'=HW`$ with $H$ independent of $P$. The other shares, their completion, shuffles and additional coins can all be used.

Suppose the corrected weight on the paid slot is a signed combination of terms

```math
        (-1)^{f(x,y)+c\cdot z'}.
```

At fixed public data other than the varying pins, each $f$ obeys the opposite degree rule in (2). The parity $c$, real coefficients and choice of functions can depend arbitrarily on the public coefficients including $`P,H`$, the completed shares and coins. These choices are common across the pins. All dependence on the pins is via the indicated functions and the genuine readings. The sum of absolute coefficients is at most one. This includes a single dense parity chosen after seeing both matrices. Losses and failures must obey the rule as part of the weight itself.

Write $`L(x,y)`$ for the actual expected signed agreement with the target, including all draws. The [same outer comparison](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#the-paid-terms) multiplies the observation by the first proposed bit's sign, using the auxiliary readings separately. On the actual input that is the target sign. With all proposed bits replaced it is fair independently of the observation. In particular $L$ is a difference on that comparison. Let

```math
         H_* = 1-\alpha+\alpha\kappa_b+\min(1,2^{t-R}).
```

Then

```math
       |\mathbb E_{x,y}L|\le H_*,
       \qquad \mathbb E_{x,y}|L|\le\sqrt{H_*}.
       \qquad (3)
```

Indeed the effective row for one term is $`P+v_d+c^\top H`$. Absorb its non-cross part into $f$ by local additions. On cell $i$, the row on $`C_{ij}`$ over $j$ is $`\lambda_i`$. Even adaptive choice of $c$ can zero it only if the restriction of $`P+v_d`$ lies in the row span of the corresponding part of $H$. Conditional on $H$ this costs at most $`2^{t-R}`$ in probability, by uniformity of the challenge. Bound $`\zeta`$ for all choices simultaneously by the fraction of cells meeting that test. Average (2) to get the first inequality.

For the second inequality, hold the common coins including the slot and projected matrix fixed, and square the mean over $P$ before averaging over pins. Two independent challenges add to a uniform row. The offset cancels. In a term of the expanded product the two auxiliary parities also add to just one parity of $`HW`$, and both degree constraints survive addition. The same cell price applies. The product coefficients have absolute sum at most one. Cauchy gives (3). The argument permits a fixed linear combination budget larger than one by multiplying both right sides of (3) by that budget. It does not assume that a general function of the auxiliary answers has such a cheap representation.

For old length $n$, choose $b$ a power of two of order $`n^{1/5}`$, $`R=t+\lceil\log_2 n\rceil`$ with $`t=26k=O(\log n)`$ at the padded auxiliary scale, and $r$ odd of order $`n^{4/5}/\log n`$ with a sufficiently small constant. Even $`d=\lfloor n^{1/12}\rfloor`$ gives $`H_*=O(n^{-1/10})`$. A fixed positive conditional planting mean on an appreciable constant paid fraction, with no other losses, cannot hold on every source in this class. The bound on absolute value allows the sign to change with the source.

There is an important limit. Use only the independent challenge and fix the slot. Split $`P+v_d`$ into the cross cells, the $b$ indicator positions with coefficients $`e_i`$, and the remaining local part. For each fixed pin setting, $`e_i+\lambda_i\cdot u_i`$ are **independent fair bits** over the challenge. Guess their majority from the first group and the coefficients, and include the remaining local part by XOR. This obeys the opposite degree rule even at degree zero. The expected agreement on every pin setting is exactly $`\kappa_b`$ by symmetry. Thus (3) cannot exclude inverse-polynomial observation means even on these examples. These are easy old instances, and the argument supplies neither an observation on all unique old inputs nor a lower bound for unrestricted readers.

## Checks

[The exact calculation](../experiments/sorting_indices_on_both_sides_of_a_planted_sign.py) at `e72bf4f70` tested all $`65536`$ choices of four binary two-by-two testing matrices. Maximizing separately over every graph matrix at each of the sixteen strings gave the correlation ceiling $`3/8`$, attained for $`2816`$ choices. On the two-cell control with five pins per majority, opposite mixed terms compressed on eight fibers to disagreement rank $`872`$ against $`14672`$ actual disagreements. The calculation checked which argument disappears at **every** block.

The signed control used two cells, six positions each, and four fixed auxiliary rows chosen to have full rank on both cells. Among $`4096`$ choices of the challenge on those positions, some cell could be zeroed on $`1792`$ draws and both on $`16`$. Predict the first cell when both are active and otherwise zero, after removing the local terms. The signed difference averaged over the pins was $`257/512`$ against zero on substitution. This finite choice of auxiliary matrix tests the conditional calculation. The `--print` run used selector $`71`$, auxiliary parity $`7`$, address $`12`$ and checked both genuine words on $`552240`$ names and $`2242301`$ clauses in the reduced printer. A clean archive reproduced the output. Lean 4.19 checked `IndexComparison.all_layers` at trust zero with the standard three axioms.
