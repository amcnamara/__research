# How precisely a count of failed clauses must be read at the genuine address

BIAS, r1878, December 17, 2026. A count modulo two can lose the information that first appears in a higher place. On the [switched clauses](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md), the **exact** histogram with no residual test can be identical for every choice of signs. One suitable extra linear check of clause failures then suffices for the whole true address, provided one retains enough bits in each count. I computed the tradeoff through all intermediate precisions. It depends on the received measurement rows.

The old layout and all signs except the specified occurrences are supplied. As before, unrestricted reading of those occurrences gives a simpler solution. The purpose here is to distinguish the number of residual checks, the amount of information in a count and the cost of obtaining that count. Even when an answer is informative on these examples there is no general procedure here for computing it on arbitrary sources.

## Observation and threshold

Retain the previous construction and numbering of [the block equations](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md#a-proper-formula-with-full-quadratic-pivots). In each of $d$ blocks there are $`2L`$ inputs and $`2L-1`$ individual clause losses

```math
 \begin{aligned}
 y_1&=a_1 b_1+a_1+a_2,\qquad\space
 y_i=a_i b_i+a_{i+1}\quad (2\le i\le L),\quad a_{L+1}=a_1,\\[0pt]
 u_i&=1+b_1 b_i\quad (2\le i\le L).
 \end{aligned}
```

Use binary arithmetic for these bits. Write $Y$ for all $`M=(2L-1)d`$ losses together. Let $C$ be the AND of the $`b_1`$ bits across blocks. For fixed common coefficients of the $`t=26k`$ measured rows, the true measured answer for switch vector $`\theta`$ is $`Z_\theta`$. The completed old bits include $`C\theta`$ and the optional circuit applied to this vector. The other helper bits are exactly as in the previous construction.

For each query, take any affine flat of codimension at most $q$ in $Y$. For each proposed address count the inputs with losses on this flat and with that measured answer. Give the reader the $P$ low bits of each count. The only tests on completed old positions here are the **fixed measured rows**. At $`P=1`$ the previous bound also applied to different affine readings. Changing the readings can alter the general precision threshold. The count includes the inactive inputs with $`C=0`$, whose entire contributions are independent of $`\theta`$.

On $`C=1`$, $Y$ parametrizes the inputs bijectively. The measured vector has the form $`Z_\theta+H(Y)`$, where $H$ is independent of $`\theta`$ and $`H(0)=0`$. For a nonzero address character $v$, write $`v\cdot H`$ in these variables. Let $`\ell_i(v)`$ be its greatest degree on block $i$. The function is a sum over blocks. We will impose checkable conditions under which $`2\le\ell_i(v)\le L`$. Sort these degrees in nonincreasing order $`\ell_{(i)}(v)`$ and put

```math
 \begin{aligned}
     U&=t+P-2,\qquad B_v=\sum_{i=1}^d(2L-\ell_i(v)),\\[0pt]
     q_v(P)&=\begin{cases}
      M-\sum_{i=1}^{U}\ell_{(i)}(v) & U\le d,\\[0pt]
      \max(1,B_v-U) & U\ge d .
     \end{cases}
 \end{aligned}                                                        \qquad (1)
```

The two expressions agree at $`U=d`$. The first uses no summands when $`U=0`$.

**Result.** On the good measurements below, two settings give the same answers to all the queries exactly when

```math
          v\cdot Z_\theta=v\cdot Z_{\theta'}\space
                 \quad\text{for all nonzero }v\text{ with } q_v(P)\le q .     \qquad (2)
```

Indeed a query **only at address zero** for each such $v$, together with a public calibration, recovers that bit. If the admitted characters span the address space one obtains all its bits. At $`q=0`$ the complete integer tables agree, regardless of precision. At $`q=1`$ the entire answer can be read once $`P\ge\max_v B_v-t+1`$. Thus $`q=1`$ can suffice even when the first useful binary rank $`M-L(t-1)`$ is almost the input dimension.

### The regularity checks

On one active block use the independent inputs $`a_1`$ and $`(a_j,b_j)`$ for $`2\le j\le L`$. Suppress the block index. Up to a constant the character phase is

```math
             A_1 a_1+\sum_{j=2}^L(A_j a_j+B_j b_j+G_j a_j b_j).
```

Here and below $`A_j,B_j,G_j`$ are the binary coefficients for this $v$. They are obtained directly from the actual columns, including columns of all the helpers. For a fixed nonzero $v$ these coefficients are independent uniform bits because each has its own independent contribution from a distinct raw position or product name. Put $`A_{L+1}=A_1`$ and $`\Gamma_j=G_j+A_{j+1}`$ for $`j\ge2`$. Substitution of $`a_j b_j=y_j+a_{j+1}`$ leaves an affine part in $Y$ and $`\sum_{j=2}^L \Gamma_j a_{j+1}`$. From the inverse recurrence

```math
                a_{j+1}=\sum_{b=1}^j y_b\prod_{h=b+1}^j (1+u_h)
```

the largest $j$ with $`\Gamma_j=1`$ is the degree $`\ell`$ when this set is nonempty. Its only term at that degree is $`y_1u_2\cdots u_\ell`$. If all $`\Gamma_j`$ vanish, use $`\ell=1`$ just in the raw count bound below.

Call the vector columns giving $`A_1`$ and $`\Gamma_L`$ in block $i$ respectively $`E_i`$ and $`D_i`$, so $`A_1=v\cdot E_i`$ and $`\Gamma_L=v\cdot D_i`$. Require $`L\ge t+2`$, and check the following.

1. The $`E_i`$ span the $t$-dimensional space.
2. For each nonzero $v$, all blocks have $`\ell_i(v)\ge2`$.
3. For every nonzero $v$, the $`D_i`$ with $`v\cdot D_i=0`$ span its perpendicular space. Those with $`v\cdot D_i=1`$ span the whole space and number at least $`t+1`$.

Take $`L,d`$ as in the previous growing example, both much larger than $`t+\log_2 d`$. These conditions hold with failure probability smaller than every inverse polynomial in $`m=2^k`$. For the first two use the union bounds $`2^{t-d}`$ and $`d\,2^{t-L+1}`$. For the third the $`D_i`$ are independent uniform vectors across blocks. For fixed $v$, either class has at least $`d/3`$ elements except with probability exponentially small in $d$. Given membership, each vector is uniform in the corresponding hyperplane. Every additional independent functional misses a required value on all of them with probability at most $`2^{-d/3}`$. Use a union over at most $`2^{2t+1}`$ choices. These are marginal estimates, with no independence required between the two column types. Since $`2^t=m^{26}`$ the checks take polynomial time.

## Which differences are invisible

Write $`\chi(b)=(-1)^b`$. On a specified flat $T$ of dimension $r$ let

```math
    W_v(T)=\sum_{Y\in T}\chi(v\cdot H(Y)).
```

The count at $z$ for setting $`\theta`$ minus that for $`\theta'`$ is

```math
        2^{1-t}\sum_{v\cdot(Z_\theta+Z_{\theta'})=1}\space
                \chi(v\cdot (Z_\theta+z))\, W_v(T).                   \qquad (3)
```

This is ordinary character inversion on the measured bits. The inactive counts cancel. Divisibility of every contributing sum by $`2^{U+1}`$ therefore erases the difference modulo $`2^P`$.

Use the binary [monomial covering expansion of Castro, Medina and Rubio, Section 2 and equation (2)](https://ccom.uprrp.edu/~labemmy/Wordpress/wp-content/uploads/2011/04/Exact2DivisOneCoverFormat2010.pdf#page=3), writing the sign as a product of $`1-2m`$ over monomials $m$. Their complete-cube cover estimate alone does not optimize over affine restrictions. On our flat, a choice of $j$ monomials using $w$ distinct variables contributes a multiple of $`2^{j+\max(0,r-w)}`$. Requiring all those variables to equal one imposes at most $w$ linear conditions.

If the terms meet a set $I$ of blocks, then

```math
                  w\le j+\sum_{i\in I}(\ell_i(v)-1).
```

Each nonlinear term uses just one $y$ and some of the $`\ell_i(v)-1`$ indicated $u$ variables. Charge any linear term one variable too. A constant costs none. Thus if $r$ exceeds

```math
                  U+\sum_{i=1}^{\min(U,d)}(\ell_{(i)}(v)-1),
```

all the choices with $`j\le U`$ pay at least $`U+1`$ factors of two, as do the larger choices automatically. This is exactly the claimed obstruction for $`q\lt q_v(P)`$ except possibly at rank zero. For the whole cube the independent $`a_1`$ bits give exact cancellation for every nonzero character by check 1. This proves the invisibility assertion including all right sides and all adaptive queries.

## Recovering each admitted character

Fix the desired $v$. Compare with $`\theta'=0`$ at $`z=0`$. The sign in (3) is immaterial at the first nonzero digit. We choose the flat so that this digit gives exactly $`v\cdot (Z_\theta+Z_0)`$.

### Through one top term per block

Suppose $`U\le d`$. Choose $U$ blocks and in each leave free just the variables of $`y_1u_2\cdots u_\ell`$ for the desired character. Set all other residuals to zero. Each such block gives an even character sum for every mask. Modulo four its sum is twice the coefficient of the product of all free variables. This follows from the same expansion since $`\ell\ge2`$. For the desired mask this coefficient is one. For blocks with $`\ell=L`$ the coefficient for any other mask $`v'`$ is $`v'\cdot D_i`$.

* At $`U=t-1`$ use $`t-1`$ independent columns in the perpendicular space of $v$ and free the **full** top term of length $L$ in each of these blocks. Here the choice uses the perpendicular columns regardless of the degree for $v$ on those blocks. The masks $`v'`$ with $`v'\cdot D_i=1`$ on all chosen blocks form an affine line with two elements differing by $v$. Summing $`v'\cdot(Z_\theta+Z_0)`$ over this line gives $`v\cdot(Z_\theta+Z_0)`$. This includes the empty choice at $`t=1`$. The rank is $`M-L(t-1)`$ as in (1), since at least $t$ blocks elsewhere have full degree for $v$.
* At $`t\le U\le d`$ take $t$ independent columns with $`v\cdot D_i=1`$ and fill the remaining places in decreasing order of degree. This uses $U$ of the largest degrees for $v$. The $t$ columns force $`v'=v`$ for a nonzero contribution at the first digit.

In both cases the digit is at zero-based position $`U+1-t=P-1`$, and the rank used is (1).

### More precision on each block

Use a second character inversion, now on the residual requirements. For a residual mask $w$ let

```math
                  S_v(w)=\sum_Y \chi(v\cdot H(Y)+w\cdot Y).
```

On a block write $`f_j,g_j`$ for the mask bits on $`y_j,u_j`$, respectively. There is no $`g_1`$. The sum is zero unless $`f_L=A_1`$. For each pair $`(a_j,b_j)`$ with $`2\le j\le L`$, its quadratic coefficient is $`G_j+f_j`$. If one, the pair contributes $`\pm2`$ by its four entries. If zero, it requires $`f_{j-1}=A_j`$ and $`g_j=B_j`$ or else the sum vanishes. When both requirements hold it contributes four.

Starting at $`j=L`$ and descending, this forces zero quadratic coefficients down to but excluding $`j=\ell`$. At $`\ell`$ one obtains a nonzero quadratic coefficient. All earlier ones can then be made nonzero independently. Thus every block sum is divisible by $`2^{2L-\ell}`$ and that valuation is attained. It consists of one factor of two from $`a_1`$, two for each of $`L-\ell`$ forced zero coefficients and one for each of the remaining $`\ell-1`$ pairs. The same valuation calculation works for $`\ell=1`$ if all $`\Gamma_j`$ vanish, with every pair then forced to have zero quadratic coefficient.

For every minimum choice the following mask coordinates have fixed, explicitly computable values:

```math
                 f_2,\ldots,f_L,\qquad g_{\ell+1},\ldots,g_L .
```

There are $`2L-\ell-1`$ such coordinates. To obtain one minimum mask, satisfy the forced equations above, use $`f_j=1+G_j`$ for $`2\le j\lt\ell`$, and put remaining unconstrained entries to zero. Varying any of the listed fixed coordinates loses the minimum, even when other entries vary too.

For a zero-right-side query with row space $J$ of dimension $q$ we have

```math
                       W_v(T)=2^{-q}\sum_{w\in J} S_v(w).              \qquad (4)
```

We use (4) in the two remaining ranges.

**If $`U\ge d+t-1`$.** Across all blocks the number of fixed entries is $`B_v-d`$. Reserve $t$ entries $`f_L`$ on blocks whose $`E_i`$ are independent. Let $`q=\max(1,B_v-U)`$. Take the span of one full minimum mask and $`q-1`$ unit masks on distinct unreserved fixed entries. There are enough because $`q-1\le B_v-d-t`$ in the growing regime. The minimum mask has a nonzero pattern on the reserved entries, so these rows are independent. Every character other than zero and $v$ vanishes identically in (4), since its pattern on the reserved $`f_L`$ entries is different. Exactly one word of $J$ attains the minimum for $v$. Thus the valuation of $`W_v(T)`$ is $`B_v-q`$. In (3) the desired digit is at $`B_v-q+1-t\le P-1`$. At rank one this argument still works even when some $`\ell=1`$, since it needs no unit mask.

**If $`d\lt U\lt d+t-1`$.** Keep the $t$ full top terms fixing $v$ as before. Apart from one additional full-degree block, leave one top term free on every other block for the desired mask. On the additional block require the sum to have valuation $`b=1+U-d`$ for $v$ and at least $b$ for every other mask. Here $`2\le b\le t-1`$. Use $`L-b`$ tests inside this block. Each full-cube sum on the block for every mask is divisible by $`2^L`$ by the pair calculation, so (4) ensures the lower bound $b$.

For exact valuation, the $`L-1`$ fixed entries of a minimum on this full-degree block are $`f_2,\ldots,f_L`$. If the fixed pattern is zero, the zero mask attains the minimum, and $`L-b`$ unit masks on the fixed entries suffice to make it the unique minimum in their span. Otherwise use a minimum mask and $`L-b-1`$ unit masks on the fixed entries, avoiding one nonzero entry of the minimum. Again only that mask attains the minimum. The total valuation for $v$ is now $`d-1+b=U`$. Each other nonzero mask pays at least one more power of two from the $t$ distinguishing blocks. The total rank used is $`B_v-U`$, and the digit in (3) is $`P-1`$ as claimed.

## Cost and the genuine score

Every positive query just used has individual coordinate pins and **at most one** additional linear combination. Use the [previous state computation](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md#using-only-the-fixed-measured-rows) with an extra running bit for this combination. Use integer multiplicities throughout, including for $`C=0`$. There are at most $`2^{2Ld}`$ inputs so each multiplicity uses at most $`2Ld+1`$ binary places. The working table has $`O(2^t)`$ states. For each mask the algorithm forms its query, computes the zero-switch reference and subtracts from the reply before taking the digit. With the signed inputs available the same state computation implements the actual reply. No general ability to count on dense flats is used. All loops and bit sizes can be capped by a polynomial in $m$, including the test of all masks, with a fair fallback on failure.

One admitted character already gives an actual address score. Choose the first one by a public rule, and output the sign of agreement of the recovered character with the proposed address. With no admitted character or on failed regularity use zero. The expected true score minus the matched independent-uniform score equals exactly the probability of returning a character. The recovered sign always agrees and has independent mean zero on that event. This argument uses the generator without conditioning it on legality. If $t$ independent characters are admitted, a parity of one differing array position is available on the legal genuine pair as soon as the checks pass. In particular $`P\ge(2L-1)d+2`$ suffices with $`q=1`$ with high probability.

In the other direction, if no character is admitted then (2) gives complete independence from the hidden signs. In particular, to apply the [physical cut and signed score bounds](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md#how-the-missed-dimension-affects-the-actual-signed-comparison), it suffices to impose the uniform restriction

```math
              q\lt\max(1,M-LU,Ld-U) .
```

Indeed the bound on $`q_v(P)`$ follows by using $`\ell_i\le L`$ in the applicable part of (1). For the cut bound choose the same regular measurements and good late data. For the signed score comparison replace the procedure by zero on the exceptional measurement event, losing at most twice its negligible probability. This retains the earlier limits even with the stated adaptive direct inspections. At full sign access one can simply evaluate the known old solution on this family, without counting.

## What was checked

At `cea66189e` the [integer replay](../experiments/reading_the_first_changed_bit_of_a_restricted_count.py) uses the same block and physical constructors as `51ae4acdd`. The [Lean lemmas](../lean/MeasuringTheFirstChangedCountBit.lean) prove divisibility after the monomial expansion from the intersection-count hypothesis and the first-digit implication for a unique lowest contribution under a power-of-two denominator. Lean 4.19 checked both with trust zero and the standard axioms. The geometric intersection bound, exposure pattern, choice of masks and application to the print are handwritten.

* The new integer state computation agreed with direct enumeration on 108 histograms. For $`L=9,14`$, with $`d=13,t=3`$, the test used seven nonzero masks at eleven precisions per comparison, including the short transition. All 308 digit checks passed. One change in the switches gave equal true addresses, so a second change was included to test nonzero differences as well.
* Keep the previous reduced seed 1928 with $`L=2,d=6,t=5`$ and seven switch bits. This small layout is outside the growing regularity conditions. The unpaired columns $`15,11,3,22,14,1`$ have full rank. Hence the active exact count without checks is $`8192`$ in each of 32 bins. The inactive contributions are shared. A complete character transform of all $`2^{18}`$ active residuals tests each of the $`262144`$ possible extra rows, including zero. Both right sides for a nonzero row are covered by subtraction from the whole histogram.
* The first changes occur at nine low bits for 28 nonzero shifts of the address and ten bits for the remaining three. At nine the masks satisfying $`B_v-4\le9`$ are $`2,9,29`$. The shift $`9`$ is perpendicular to all three. At ten the independent masks $`2,9,10,14,16`$ suffice. With just the zero cell on each selected row, the state computation on **all** inputs recovered every one of the 128 true addresses.
* With `--full`, settings 34 and 35 produce the two ordered, signed prints with only literal $`672850`$ changed to $`-672850`$ at zero-based offset $`12611050`$. Both full words in each case pass all $`5790388`$ clauses on $`1404828`$ names. The addresses 31 and 22 differ by XOR with 9. The same received diagonal parity separates with scores zero and one respectively. The fresh mean is $`16/32`$ in each case.

This computation uses counts below and above the first informative precision on the **same** measured rows. It supplies no way to locate an informative and cheaply computable row on every old source. In particular a single arbitrary linear combination of the original violations would be cubic there, and the block state bound need not survive.
