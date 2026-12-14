# When a plane cancels a public selector

The [mixed-power reader](recovering-a-sat-selection-with-a-fixed-fraction-of-missed-chains.md) at `4dbee6b8` works at both stated count budgets. This independent check widens its proof's stopping rule to $`r\le\max(1,j-3)`$ at order $j$. In particular rank 17 suffices at order 20. The reader still needs only the public SAT input and the proposed counts. Its proof may condition on a hidden selector. The algorithm cannot assume one.

There are two separate restrictions. Local moment equations must imply an expansion into actual selection powers. Enough of one term must remain visible after possible cancellations. They have different rank limits.

## What the local equations force

Use the [binary selector tensor equations](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) on a nonzero symmetric order-$`j`$ tensor $U$ with $`j\ge2`$. Every conflict pair has all its entries zero, including pairs of different labels of one block. Every column has equal block totals. Write $R$ for the span of the columns, $r$ for its dimension, $`\tau`$ for the common total form on $R$, and $`\mu=U(\tau,\ldots,\tau)`$. Symmetry gives $`U\in R^{\otimes j}`$ by extending a basis of $R$. A repeated label test in two places acts as one copy and one block total, by summing that block. Expanding and cancelling cross terms gives the [same identity for repeated forms](../lean/PublicPairContraction.lean).

**Claim.** If $`r\lt j`$, or if $r=j$ and $`\mu=1`$, then $U$ is a unique XOR of different selection powers with vectors in $R$.

If $`\tau`$ vanishes, the multilinear form on the dual of $R$ is alternating and needs dimension at least $j$. In the equality case $`\mu=1`$ already implies $`\tau\ne0`$. Choose coordinates on $R$ beginning with $`\tau`$. On the affine slice $`\tau=1`$, every polynomial function has a unique square-free representation in the other $r-1$ coordinates, by evaluating on subsets in size order. Apply $U$ to the factors of each such monomial padded to length $j$ by $`\tau`$. This defines a functional on all functions, hence a unique set of point weights. On a general basis tuple the repeated-form identity reduces it to exactly that padded test. Thus those weights expand the **whole tensor** into powers on the slice.

For a conflict, restrict the slice to points with both labels one. With $`r\lt j`$, one may isolate each such point by $r-1$ additional affine tests. With $r=j$ a **proper**, nonempty restriction has dimension at most $j-2$, so at most $j-2$ more tests suffice. Use a basis of affine coordinates on that restriction and extend each test linearly on $R$ using $`\tau`$ for the constant. Multiply them by the two conflict tests and pad by $`\tau`$. This forces the isolated weight to vanish. If both conflict tests are one on the entire slice, each is $`\tau`$ on $R$, contradicting $`\mu=1`$ in the equality case. All remaining weights therefore respect every conflict. Odd block sums and the within-block exclusions give exactly one label per block.

### The first failures are sharp

Use $j+1$ two-choice blocks with bits $`x_1,\dots,x_{j+1}`$. Forbid 00 and 11 on the first two blocks. Take the XOR of all $`2^{j-1}`$ powers with $`x_1=x_2=1`$, letting the other bits vary. Every entry containing the offending pair has only $j-2$ remaining slots, so at least one free bit cancels it. The other forbidden entries vanish term by term. Block totals agree and $`\mu=0`$.

Its column space is the span of those vectors, of dimension $j$. Fixing one label in each free block gives each vector as a literal column. Thus $`\tau\ne0`$. Every genuine selection obeys $`x_1+x_2=\tau`$ over the binary field. The displayed columns violate this linear equality, excluding even an expansion using genuine vectors **outside** $R$. Adding any one genuine power changes $`\mu`$ to one while preserving the failure. The new rank is at most $j+1$ and must equal it by the claim. These are local selector systems. No assumption that the hostile tensors arise via a particular public SAT encoder or lie in its low-weight ball is needed.

## Cancellation after choosing a term

At the smaller stopping ranks take any term $v$ of the expansion. Condition the remaining $j-1$ independent scalar rows on $E(v)=1$. Here the event means that the selected evaluation and binary form give bit one. As in the [original contraction](recovering-a-sat-selection-with-a-fixed-fraction-of-missed-chains.md#one-of-the-original-fibers-reveals-the-selection), the bit probability lies in $`[b,1/2]`$ with $b=63/128$ for every nonzero vector.

All surviving vectors lie in $v+K$, where $K$ is the subspace of $`\ker\tau`$ annihilated by the chosen rows. If their XOR is zero there must be at least four survivors. The number is even by $`\tau`$, and two distinct vectors cannot cancel. Consequently $K$ contains a plane.

Fix such a candidate plane with basis $a,b'$ and let $`\beta(w)=\mathbb E(-1)^{E(w)}`$ for a fresh uniform scalar row. For $`w\ne0`$, $`0\le\beta(w)\le1/64`$. With $H$ this plane, its conditional survival probability on one row equals

```math
 \frac{1+\sum_{0\ne w\in H}\beta(w)-\sum_{w\in H}\beta(v+w)}
      {4(1-\beta(v))}
 \ \le\ \frac{1+3/64-\beta(v)}{4(1-\beta(v))}
 \ \le\ \frac{11}{42}.
```

This is the expansion of the three indicators for bit one on $v$ and zero on the two basis vectors, divided by the probability of bit one. In particular the negative term for $v$ is retained. With $`s=2^{r-1}`$ the number of planes is $(s-1)(s-2)/6$, by counting ordered bases. A nonzero XOR gives a nonzero final polynomial, independently evaluated with nonroot probability at least $63/64$. The conditional nonzero fraction is therefore at least

```math
 L(j,r)=\frac{63}{64}\left(1-\frac{(s-1)(s-2)}6
                              (11/42)^{j-1}\right).
```

For $`2\le j\le20`$ and $`r\le c_j=\max(1,j-3)`$ this exceeds $0.978$. At $j=20,r=18$ the estimate falls to about $0.959558$. It then fails the first budget comparison below. This last observation concerns the estimate only.

## Reversing the numerical test

Grant [the centered decoder](a-selector-on-either-side-of-the-centered-public-cut.md) and the incident count bound, retaining all slot occurrences. Use $m=649$ and the two triples of density, average lost mass and incidence cut $`(D,\epsilon,u)`$ in the [parent table](recovering-a-sat-selection-with-a-fixed-fraction-of-missed-chains.md). At order twenty the indicator mass $A$ and lost nonzero point mass $p$ satisfy

```math
 A\le\frac{D(1-D)}{m(u-D)^2},\qquad
 p\le\frac{\epsilon}{m(99/200-u-\sqrt\epsilon)} .
```

The upper masses are $25/1947$ and $16/649$, and the respective upper bounds on $`p/b^{19}`$ are below $0.046866$ and $0.000732$. Both give $`A+0.3p/b^{19}\le P_{20}=0.0272`$. Keep that denominator after each restriction. If $`r>c_j`$, a uniform row leaves a nonzero tensor with probability at least $`(63/64)(1-2^{-c_j-1})`$. Indeed a row nonzero on $R$ accepts exactly half its vectors, while every nonzero vector is accepted on at least fraction $b$ of rows. Averaging the nonnegative price allows a nonzero child with price at most $`P_{j-1}`$ obtained by dividing $`P_j`$ by this survival bound. All local equations persist. At order one a nonzero final polynomial would cost at least $63/64$ against $`P_1<0.113`$.

At a stop, if every public scalar fiber missed $v$, the conditioning argument of the parent would give

```math
       L(j,r)\le F^{j-1}(A)+p/b^{j-1},\qquad
       F(x)=x+(16/125)\sqrt{x(1-x)} .
```

All fixed prefix addresses in this comparison occur in the public fiber enumeration. At order twenty use the separate bounds above. Lower down use $`A\le P_j`$ and $`p/b^{j-1}\le P_j b^{20-j}/0.3`$.

To check the contradiction independently, subtract the allowed loss from $0.978$ and work **backwards**. The least $x$ attaining $`F(x)\ge y`$ for $`0\lt y<1`$ is the unique root in $(0,y)$ of $125^2(y-x)^2=16^2 x(1-x)$. Smaller values fail, and values from $y$ upwards always pass. Binary search rounded down to units of $`10^{-12}`$ at each inverse step gives a necessary lower bound on the starting mass. In all cases it exceeds the available upper bound by more than $0.00054$. With the parent's original single-term interference estimate, rank buffer nine and target $0.98$, the same check gives more than $0.00119$ of slack. For the failed rank-18 comparison at order twenty, rounding the inverse **upwards** instead verifies that even the computed necessary mass fits the first cap.

## Independent controls

Run `python3 -B experiments/check_mixed_selector_stops_on_full_moment_kernels.py` at [`cc26ffc3`](../experiments/check_mixed_selector_stops_on_full_moment_kernels.py).

* Gaussian elimination starts from all symmetric cells including repetitions. It enumerates 857 nonzero legal tensors in seven systems at orders 2, 3, 4, 5, 11 and 12. In each of the 347 cases below rank $j$, and also at normalized equality, solving directly against the genuine powers in the measured column space gives an independent list and reconstructs the original entries. The three allowed pairs excluding 11 have XOR diagonal 11 at both orders 11 and 12. The first failure constructions above were checked at orders two through five.
* All four powers on two binary blocks give a genuine cancellation at order 12. At field size 256 the first term survives 32,640 rows. Among these 8,064 preserve the whole plane. The exact conditional probability of cancellation over eleven rows is $`(21/85)^{11}`$.
* A separate slot test uses all ordered lines over sixteen points with five slots, a field table supported at point 1 and enough extra counts on lines through 0. The two budgets cost 14,720 and 16,358 out of 65,536, without misses. Counting the zero direction once at 0 would reject that point. Counting all five copies accepts, agreeing with the receiver at both cuts. This small test exercises indexing and multiplicity. The order-twenty comparison is analytical.

No new public generator follows. With a successful proposal the reader still validates the actual block choices, all conflicts and both physical statuses. The tensor, its expansion and the contraction path are proof objects only.
