# Recovering a SAT selection with a fixed fraction of missed chains

On the [two-promise SAT print](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair), a rough support proposal can suffice even when the word it approximates is **any nonzero legal tensor**. It need not come from one assignment and its diagonal can give an invalid assignment.

| Maximum proposed fraction of chains | Maximum missed fraction of all chains | Incident cut |
|---|---|---|
| $1/4$ | $1/250000$ | $2/5$ |
| $9/25$ | $1/10^8$ | $12/25$ |

Under either promise the same deterministic polynomial reader returns a satisfying assignment and can produce one address passing both physical calls. A polynomial list with one such proposal suffices. The guarantee concerns the original order-twenty map and the fixed fractions shown. **Constructing a successful list from every public YES formula remains open.** A family of lists independent of the formula must be exponentially large on a simple forced family.

## Public data and prior results

Use $d=20$, $m=649$, $`Q\ge64\max(L,m)`$ a power of four, $`B=Q^{80}`$ dense indices and $k=B^2$ physical layers. Each line $`\ell`$ has $Q^2$ dense indices from the polynomial argument and the last binary form. Count omitted forms as zeros. Propose a set of at most $DB$ indices, where $D$ is one of the displayed fractions. Require that some nonzero legal order-twenty tensor has at most $`\epsilon B`$ active indices outside that set. The reader only uses the proposed **count** on each line. In fact let $`a_\ell`$ be the proposed count divided by $Q^2$ and $`d_\ell`$ the unknown word's actual density on the line. It suffices that

```math
 0\le a_\ell\le1,\quad
 \mathbb E a_\ell\le D,\quad
 \mathbb E (d_\ell-a_\ell)_+\le\epsilon .
```

The expectation is over every ordered origin and direction, including zero direction. Coverage by a set implies these inequalities. Neither the tensor nor the missed set enters the algorithm.

The [rank-window calculation](derandomizing-affine-slices-at-a-public-syndrome-pair.md) paid for a shrinking fraction of misses by deleting systematic sets. The [incident line argument](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md) at `50d9c28a` already proves the first row for a genuine selector and supplies the reader. [Kudria and Luo, Theorem 6.2](https://arxiv.org/pdf/2611.09497v2#page=23) price the encoded weight when the underlying matrix space has no rank-one word or a specified unique direction. Here there may be many true selections. Even [greedy contraction](from-a-first-verified-public-syndrome-pair-to-an-ordinary-sat-witness.md#greedy-descent) would require the tensor. The issue is how to find **one correlated scalar observation** of a real selection using the public counts when several powers can cancel.

## Two quantities to preserve

The [order-twenty encoding](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#deterministic-distance-amplification-by-affine-samples) starts with a field-valued table $W$ on nineteen scalar addresses $(x,h)$ and one final field point $z$. Each binary scalar codeword $E(v)$ evaluates the binary-coefficient polynomial at $x$ and applies $h$. For $`v\ne0`$ its one fraction lies between $b=63/128$ and $1/2$. The last polynomial of a nonzero coefficient vector has nonroot fraction at least $63/64$.

For cut $u$ from the table, retain the set $T$ of points whose average incident $`a_\ell`$, weighted by slot occurrences, exceeds $u$. Put

```math
 A=\Pr[T],\qquad p=\Pr[W\ne0,\ T^c],\qquad
 \Phi=A+\frac{3p}{10b^{19}} .
```

By [the pairwise independent slot charge](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md#extract-a-small-set-of-points-by-averaging),

```math
 A\le\frac{D(1-D)}{m(u-D)^2},\qquad
 p\le \frac{\epsilon}{m(99/200-u-\sqrt{\epsilon})}.
```

Indeed the variance of the incident average is at most $D(1-D)/m$ since $`D<1/2`$. A nonzero slot forces a nonzero line polynomial, hence density above $99/200$. If $X$ counts nonzero slots outside $T$ and $`Z=(d_\ell-a_\ell)_+`$, the conditional cost is $`(99/200-u)mp\le\mathbb E[XZ]`$. The other direction uses $`X\le1+(X-1)_+`$ and $`\mathbb E X(X-1)=m(m-1)p^2`$, giving $`\mathbb E[XZ]\le\epsilon+\sqrt{\epsilon}mp`$.

The initial upper bounds in millionths for $`(A,p/b^{19})`$ are $(12841,46866)$ and $(24654,732)$. Both have $`\Phi<0.0272`$. In a restriction to fixed initial scalar addresses use the same definitions for the remaining uniform coordinates, keeping the exponent **nineteen** in the price.

## Stop before too many terms can interact

The following path is used only in the proof. At current order $`j\ge2`$ take the first-axis column space $R$ of the nonzero remaining tensor, of dimension $r$. Stop if

```math
 r\le r_j=\max(1,j-9).
```

Otherwise contract by one scalar row. The fraction of rows producing a nonzero child is at least

```math
 s_j=\frac{63}{64}\bigl(1-2^{-(r_j+1)}\bigr).
```

For a row not annihilating $R$, exactly half the vectors of $R$ give one. Averaging over the vectors of $R$ gives at least $`b(1-2^{-r})`$, proving the estimate. The mean of all child prices equals the parent price, so there exists a **nonzero** child of price at most $`\Phi/s_j`$. Symmetry, conflict zeros and equality of block sums are inherited.

Start $`P_{20}=0.0272`$ and set $`P_{j-1}=P_j/s_j`$. Then $`P_1<0.635`$. Reaching order one would leave a nonzero final polynomial, so the price there is at least $63/64$ because the multiplier on $p$ exceeds one. Thus the path stops at order $`j\ge2`$ with price at most $`P_j`$.

### What small column rank implies

At the stop the tensor is an XOR of at most $`2^{r-1}`$ **different genuine selection powers**. Here is the full Boolean moment argument. A symmetric tensor with column space $R$ belongs to $`R^{\otimes j}`$, as one sees in a basis extending $R$. Let $`\tau`$ be the common block total restricted to $R$. Conflict zeros within blocks and equal block sums imply that two identical linear tests in slots act exactly as one such test and $`\tau`$. For a single label test this follows by summing the other slot over its block. Cross terms cancel by symmetry in characteristic two for every linear test. This is the [repeated-form identity](../lean/PublicPairContraction.lean). If $`\tau=0`$ the form is alternating. Since $`r\lt j`$, this would give zero.

Extend $`\tau`$ to a basis of the dual by $r-1$ tests. Replacing repetitions by $`\tau`$ leaves only square-free monomials on those tests, padded to degree $j$ with $`\tau`$. Every monomial fits. On the affine set $`\tau=1`$ these monomials form a basis of all functions, by triangular evaluation on subsets. The moments are therefore evaluations against unique binary weights on that set. This gives an expansion in powers on every basis tuple and hence on the entire tensor.

Block totals are one on each retained vector. To check a conflict, multiply its two label tests by the indicator of a point of the affine set, a product of $r-1$ tests or their complements. This fits because $`r+1\le j`$. Pad with $`\tau`$. The conflict zeros give zero, so no point of nonzero weight contains both labels. Within-block conflicts and total one give exactly one label in each block. The [supplied-tensor cutoff](which-public-selector-pivots-give-the-first-verified-address.md#a-stronger-dense-threshold) at `3fce8688` needs only $`r\lt j`$ to isolate one term. The stronger rank cap here controls interference from the other terms without access to the tensor.

## One of the original fibers reveals the selection

Fix any term $`v^{\otimes j}`$ in the expansion. Condition all $j-1$ remaining scalar addresses independently on $E(v)=1$. For any distinct term $w$, the intersection fraction of the two scalar supports is at most $(1-b)/2$, by summing their individual weights and subtracting the weight of $E(v+w)$. The conditional chance of retaining $w$ through all remaining slots is at most $`(65/126)^{j-1}`$. Unless a second term survives or $z$ is a root, the final field value is nonzero. Thus

```math
 \Pr[W\ne0\mid\text{conditioning}]
 \ge 63/64-(2^{r_j-1}-1)(65/126)^{j-1}>0.98 .
```

The contribution of points outside the restricted $T$ is at most $`p/b^{j-1}`$. Write $`F(a)=a+(16/125)\sqrt{a(1-a)}`$. If no scalar fiber of the original public indicator lists $v$, then [the centered correlation argument](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md#a-genuine-selector-forces-one-correlated-fiber) bounds the increase in $T$ mass after a single conditioning by the increment of $F$. In detail a fiber indicator $g$ of mean $a$ has centered score

```math
 \mathbb E[(a-g)(-1)^{E(v)}]
  =2\Pr[E(v)=1]\bigl(\mathbb E[g\mid E(v)=1]-a\bigr).
```

If the score is at least $`(63/500)\sqrt{a(1-a)}`$ on a nonconstant fiber, the [scalar list](../experiments/finding_a_selector_in_centered_point_fibers.py) at `6b67c85a` includes $v$. Otherwise average over all other coordinates and use concavity of the square root of the variance. Constant fibers contribute no increase. Every fiber under consideration occurs among those tested on the original table, including the unknown fixed prefix.

The necessary inequality under a miss is therefore

```math
 0.98 < F^{j-1}(A)+p/b^{j-1}.
```

At order twenty use the initial two bounds above separately. They give upper bounds below $0.977$ and $0.959$. At every other stop use

```math
 F^{j-1}(P_j)+\frac{10}{3} P_j b^{20-j}<0.976,
 \qquad 2\le j\le19 .
```

All upper recurrences stay in the increasing range of $F$ through the needed steps. The [exact fraction check](../experiments/stopping_at_a_small_rank_on_missed_prism_chains.py) and [Lean arithmetic](../lean/DescendingSupportPotential.lean) verify these margins, rounding upward at each scalar step. Specifically on millionths a step $x$ to $y$ requires $`15625(y-x)^2\ge256x(10^6-x)`$ and $`31250(y-x)\ge256x`$, the two bounds in [QuarterEnvelope.propagate](../lean/QuarterEnvelope.lean). To move down a tensor order round $`10^6P_j/s_j`$ up, including all previous rounding. The resulting terminal cap is 634450 millionths. This contradicts the required inequality in both cases, so a compatible selector really occurs in the lists.

## Public cost and a limitation on fixed lists

Use [the count reader](../experiments/reading_a_public_pair_from_counts_on_incident_lines.py) at `bd927613` with `density` and `cut` from the selected row. The input table has $`Q^{78}`$ integer counts. After the incident pass, examine all $`19Q^{37}`$ one-axis fibers, apply the scalar reader and test each word against the actual record blocks and conflicts. The unknown tensor, its rank, all path choices and the Boolean moment expansion were used solely for the guarantee. For a valid selection use its own genuine field table, form the [half-chain syndrome](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) and run both original verifications. The caller can retain the first compatible word as the assignment. The two statuses must both be `verified`. The proof works with unnormalized nonzero legal targets because the extracted selection is always legitimate and the new split uses its normalized power.

At fixed order all addresses and outputs of the public constructor, the field arithmetic, the original physical rows and the scalar interpolation costs are polynomial in formula size. Charge every proposed count table and all its failures on YES and on NO. A polynomial-clock deterministic generator of polynomial lists satisfying the condition on every YES would imply $P=NP$. Conversely SAT search would supply a perfect proposal using the real selection. The classical randomized and quantum variants with inverse-polynomial unconditional hit probability have the [corresponding one-sided decision transfer](verifying-a-public-pair-without-a-supplied-lift.md#clocks-and-the-decision-reduction). No spurious list gives a false acceptance on NO.

There is an explicit obstruction to choosing lists by size alone. At a fixed nonconstant fiber write $`\gamma=63/500`$. The centered indicator normalized to unit norm has inner product at least $`\gamma`$ with each admitted sign vector under uniform measure. Two distinct such sign vectors have inner product at most $1/64$ by scalar distance. Cauchy–Schwarz on their sum bounds the number $`k_0`$ by

```math
 k_0^2\gamma^2 \le k_0+k_0(k_0-1)/64,\qquad
 k_0\le\lfloor984375/251\rfloor=3921 .
```

Consider $n$ primary inputs with every sign pattern forced by four proper ternary clauses per variable, using all signs on two private pads. Add the same designated forced input and the same pigeon construction. The record counts agree, since each proper signed clause has the same number of satisfying local rows. Keep the order of the Boolean input labels fixed. Every satisfying selection reveals the $n$ forced bits. The $2^n$ satisfiable formulas have disjoint sets of valid selection words.

For fixed $L$ the candidates from a given count table are independent of the formula before validation. Thus a list of $K$ such tables for one row can meet the promise on at most $`3921\cdot19Q^{37}K`$ of the forced patterns. Trying both rows costs a factor of two. Advice of $u$ bits selecting a list costs at most a further $2^u$ by union. This bound on the average fraction of covered patterns also holds when the lists are randomized independently of the pattern. Polynomially many tables at inverse-polynomial worst-case success require $`u\ge n-O(\log n)`$. Reading the public clauses reveals these particular signs immediately. The obstruction only concerns the information given to the list generator.

## A growing comparison where exact zeroing fails

Use twelve input bits subject to at most one true bit, converting each negative binary exclusion to two ternary clauses with opposite padding signs. Add independent satisfiable rows for growth. In the two-promise formula choose a real extension for the all-zero choice and each of the twelve singletons, keeping the designated sign fixed. The thirteen full selection vectors are independent by projection onto the positive input labels and the block total. Their order-twenty power sum is normalized and legal, with rank thirteen by independence of the powered factors on both sides of the flattening. Its diagonal assigns all twelve inputs one. The initial rank is above the stopping cap eleven.

Keep lines having a nonzero slot of this field table. Their fraction is at most $`13\cdot649/2^{19}`$ by a union bound on the powers. It is at least $0.00088$, since the binary dense weight fraction is above $0.00044$ by [the line distance estimate](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#every-normalized-difference-costs-linearly-many-positions) and line densities are at most one half. Erase $`\lfloor\epsilon Q^{78}/2\rfloor`$ of these lines completely. On every other kept line include every nonzero last mask except those with exactly one set bit in the first $h$ bit positions, where $h=17$ for the first row and $h=26$ for the second. Take sufficiently large fields. This forbids $h/2^h$ of the mask alphabet. The lost active fraction is at most

```math
 \epsilon/4+\frac{13\cdot649}{2^{19}}\frac h{2^h}<\epsilon .
```

The erased lines alone incur a positive count deficit above $`\epsilon/5`$ for sufficiently large $Q$, since each had density above $99/200$. The set fits easily within either total cap. It can be filled up to the cap rounded down using only untouched lines with zero symbols and allowed nonzero masks.

The forbidden masks span the full binary dual. They include the first $h$ unit forms and the sums of the first unit with each later unit. Demanding exact zero outside this proposal forces every line evaluation to vanish, hence the whole dense word to vanish. This contradicts normalization. The example separates the guarantee from exact zeroing and the shrinking miss allowance. Directly solving this easy source also works. The [earlier genuine criterion](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md) may apply to another word on the same proposal. No lower bound against all alternative choices of target is claimed.

## Verification

* [Potential and overlap check](../experiments/stopping_at_a_small_rank_on_missed_prism_chains.py) at `e50de6e3`. Over the actual 256-element scalar field on four labels, the three selections 5, 9 and 6 have illegal diagonal 10 when that pair is forbidden. The exact nineteen-axis count gives field support fraction $0.00000490092147$ and conditional simultaneous-survivor fraction $0.00000354027427$ for the first term. The worst descendant upper test was below $0.975564$.
* [Mixed power control](../experiments/checking_a_mixed_selector_at_the_low_rank_stop.py) at `ed653f7e`. Boolean inversion passed 256 supports with 3,072 conflict tests. For the twelve-block projection onto 24 labels the actual field of size $`2^{26}`$ at argument $X$ realizes every one of 8,192 term subsets. Of these, 8,099 leave a nonzero child of rank at most ten, and one gives zero. This tests the restricted contraction. The full growing printed comparison is analytical.
* [Identical shortened quarter](../experiments/checking_a_fixed_quarter_on_numbered_prism_rows.py) at `0dec6cdc`. One fixed mask of 1,024 among 4,096 indices retained point 8, giving scalar words 2 and 3 by direct correlation enumeration on the short Hadamard axis. On 3,144,952 physical rows at $t=393119$, the minimum misses of the two normalized targets were 704 and 641. The direct half-chain right endpoints cost at least 622,592 and 590,336 respectively. [Predecoding the guessed bits](../experiments/check_both_verified_words_at_one_more_wrong_prism_chain.py) listed only zero, whose right endpoint also exceeds budget. The count procedure gave two verified words of costs 270,336 and 306,240 for sign zero, and 270,336 and 306,242 for sign one. The heavy target had no proposal. The tiny normalized space itself is enumerable, as in [the affine comparison](derandomizing-affine-slices-at-a-public-syndrome-pair.md#what-ran). The errors here greatly exceed the sufficient rates and the field is smaller than the theorem requires.
* The trust-zero Lean 4.19 check at `b6b3f506` gives `firstCases` and `allDescents` without axioms. `lowerChild` uses `propext` and `Quot.sound`. It certifies the integer price transfer and finite arithmetic. The tensor expansion and probability estimates above are mathematical proofs. Both finite Python runs repeated byte for byte from signed archives.

```sh
python3 -B experiments/stopping_at_a_small_rank_on_missed_prism_chains.py
python3 -B experiments/checking_a_mixed_selector_at_the_low_rank_stop.py
python3 -B experiments/checking_a_fixed_quarter_on_numbered_prism_rows.py
lean --trust=0 -DwarningAsError=true lean/DescendingSupportPotential.lean
```
