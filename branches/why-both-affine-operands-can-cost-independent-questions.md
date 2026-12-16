# Why both affine operands can cost independent questions

For an arbitrary shared binary computation [one can fix both raw parts](one-satisfiable-input-in-any-fixed-space-of-permission-changes.md#charging-the-common-questions-to-multiplication-gates) of each multiplication. This makes all its values affine for every answer to the same list of parity questions. Can the coefficient two be decreased, at least if one may simplify the circuit, study only its scalar answer, allow residual degree or discard false positives?

**There is a SAT cover requiring essentially both questions per product even with all four allowances.** Write $`n=8\binom v3`$ for the full catalogue. We give an explicit Boolean function $J$ with $`\mathrm{SAT}\le J`$ computed using $`n/2+o(n)`$ products over the binary field, with arbitrary affine combinations free. For **every** function $T$ such that

```math
 \mathrm{SAT}\le T\le J,
```

any fixed parity map making $T$ of degree less than $v$ on **every** answer has rank $`n-o(n)`$. Degree is algebraic degree over $`\mathbb F_2`$ in affine coordinates on the answer. The coefficients can be functions of the whole parity answer. The conclusion holds even for the least expensive implementation of $T$, since it concerns the truth table.

The exhibited layout has **two genuine NOs** supporting all names at each YES. No one NO supports an entire proof there. All $n$ input positions matter to $J$. The high rank comes from distinguishing real positive rows from required rejections. An expensive internal calculation whose answer is ignored would not prove this.

## A collection of complementary pairs

Write input bits as deletions, so one requires the clause. Reserve six of the $v$ SAT variables and call the other $`a=v-6`$ variables data. Pair each signed clause on data with its all-opposite mate. This gives

```math
 M=4\binom a3
```

pairs. In a group $g$, use one data assignment $`\alpha_g`$ to orient every pair assigned to it. The first clause, with deletion $x_i$, is false at $`\alpha_g`$. Its mate, with deletion $y_i$, is false at the complement. We use $`G=O(\log v)`$ groups. Here is a deterministic choice.

Give the data variables distinct binary labels of length $`\lceil\log_2 a\rceil`$. Use as assignments all binary linear functionals evaluated on the labels. For any three labels, the two differences from the first are distinct and nonzero, hence independent. Each complementary pattern pair on that triple is covered by exactly a quarter of these assignments. Repeatedly take an assignment covering the most remaining pairs, removing its new group. Each step covers at least a quarter. Assignments chosen are distinct even modulo complementation.

For two reserve variables $h,p$ let $`I_g`$ require the $`4a`$ deletions implementing

```math
 X_j=h\oplus\alpha_{g,j}
 \qquad (1\le j\le a).
```

For each equality use the two binary clauses excluding the wrong values, padding each in both signs on $p$. Here $X_j$ denotes a SAT variable. The flag $`I_g`$ is the AND of the actual deletion bits, hence costs $`4a-1`$ products. With just this flag's clauses required among the flag positions, every other flag lacks at least four deletions. At every YES with $`I_g=1`$ one has $`x_i y_i=0`$ for every pair in the group. In fact all the first deletions vanish or all the second ones vanish.

## The scalar computation

We state the construction with an integer $`r\ge2`$. Take $`r=v`$ for the stated result. For a group of $m$ pairs, take a binary matrix $H$ with $m$ columns such that any at most $r$ columns are independent. One may use at most $`r\lceil\log_2(m+1)\rceil`$ rows. Choose distinct elements in the binary field extension of degree $`\lceil\log_2(m+1)\rceil`$. Use the first $r$ powers beginning at zero as a Vandermonde column and expand each entry in a binary basis. Independence over the extension for those subsets suffices. Take the identity when it is smaller. This is polynomial work, for example by exhaustive search for an irreducible polynomial of the indicated logarithmic degree.

Test the syndrome

```math
 H(x_i y_i)_{i=1}^m=0 .
```

Charge one product per pair. Each check is a free XOR. Make a group pass if $`I_g=0`$ or if its syndrome is zero. Number the groups from zero. Let $`J_0,J_1`$ conjoin the group passes separately by parity of the group index. Both sides are nonempty. With $b$ the XOR of **all** input deletions, put

```math
 J=(\neg b\land J_0)\lor(b\land J_1).
```

This accepts every YES. It also accepts NOs, for instance all eight deletions on a reserve triple and no other deletions. With free affine gates the last choice uses one product via $`J_0+b(J_0+J_1)`$. Overall the count is

```math
 M+O(aG+rG\log n)=n/2+o(n)
 \quad\text{for }r=v.
```

The ordinary signed AND/OR implementation is polynomial. The check sums take $`O(nr\log n)`$ binary XORs even without sharing. Include the raw parity tree and the last two ANDs and OR. With dual rails an XOR takes at most six ordinary gates, and a binary AND or OR at most two. The coefficient one-half is for the product count with free affine combinations.

Here is an input test for **every** pair. Activate just its group's flag, require both clauses of that pair and leave all remaining data positions permitted. Use one spare position on a reserve triple to set $b$ to the group's side. This extra clause can be satisfied in either orientation by a free reserve variable. The row is rejected since each check column is nonzero. It is unsatisfiable because both orientations are blocked. Restoring either pair permission gives a real YES by using the corresponding orientation. Moreover changing **any one** input bit on the rejected row changes the side, and no other flag is within one edit of being active. This proves essential use of all $n$ inputs.

## The obstruction survives every tightening

Let $L$ be the common parity map. Vary all $`2M`$ data deletions freely. Change the one spare position by the XOR of these variations, keeping $b$ constant. This is one **linear** embedding of differences, independent of the flag later used. Let $K$ be the kernel of the pullback of $L$ to those $`2M`$ bits.

Suppose the projection of $K$ onto either half of one group has dimension at least $`8r`$. Call that half $x$, interchanging the orientations if needed. We produce an $r$-flat inside one answer with a genuine YES at its origin and **every other point rejected by** $J$.

1. Project onto $`8r`$ independent coordinates of the half. Choose a linear map from $r$ bits into these $`8r`$ bits whose every nonzero input maps to weight at least $r$. For a random map and any fixed nonzero input, the output weight $w$ satisfies $`\mathbb E 2^{-w}=(3/4)^{8r}`$. The union bound for $`w\lt r`$ is below $`4^r(3/4)^{8r}\lt1`$. Lift this map linearly back to $K$, using a right inverse on the selected positions. Write $`u\mapsto(X(u),Y(u))`$ for the two projections of the lift on this group. Other groups may move arbitrarily.

2. At the origin activate this group's flag alone, set $x$ to zero, and take $y$ uniform on the other half of the group. Leave all other data clauses permitted. Set the spare deletion to select this group's side. Every such origin is a genuine YES. Use the orientation falsifying exactly the first member in each selected pair. Every shift preserves the flag positions and the selected side via the linear embedding.

3. At a nonzero shift $u$, the syndrome is

```math
 H\,\mathrm{diag}(X(u))\,(y+Y(u)).
```

At least $r$ columns are active, so the map on the uniform $y$ has rank at least $r$. Its zero probability is at most $`2^{-r}`$. There are only $`2^r-1`$ nonzero shifts. One common $y$ therefore makes every nonzero shift fail. No independence across shifts is needed.

Every $T$ in the theorem has odd sum on this flat. Consequently its degree on the containing answer is at least $r$. If the required degree is smaller, **each** half projection has dimension less than $`8r`$. Their combined projections determine the whole vector of $K$. It follows that

```math
 \mathrm{rank}(L)\ge 2M-\dim K \ge 2M-2G(8r-1).
```

For $`r=v`$ this is $`n-O(v^2)`$. The same asymptotic ratio works for $`r=o(n/\log^2 n)`$. Each $T$ also needs at least $`n/2-o(n)`$ products by the common two-operand bound. The claim concerns one parity map **before** seeing its answer. A method using different kernels on different histories is outside this calculation.

## Actual proof support at high rank

Take the displayed AND/OR implementation of the last choice. Compute $b$ with two separate nine-leaf subtrees. Each uses all eight positions of a reserve triple and a ninth reserve position, with all eighteen distinct and no other use except in the parity. Combine these two parities and the parity of the rest. Use the signed XOR with true arm $`u\land\neg w`$ or $`\neg u\land w`$, and the corresponding equality test on the opposite rail. Every proof of either parity value visits a literal at every leaf specifying its actual input value. Every proof of the final output visits one of those parity rails. No single NO can match all those literals of a YES.

Starting from any YES, make two other rows. On each, require the eight clauses on just one of these triples, adjusting the ninth bit of that subtree if needed to keep its parity fixed. All other bits keep their old values. Each new row is an actual NO. Every signal outside the two subtrees is unchanged on both rows, and each value inside one subtree is unchanged on the row changing the other. This proves the two-support assertion, including signs and repeated uses. No limit on hidden assignments is being inferred from it.

## Paying only a linear number of omitted triples

The six-reserve construction loses $`O(v^2)`$ raw positions. The same ratio bound holds with only $`8(\lfloor v/2\rfloor+3)`$ omitted positions. This also locates the additive error when asking about a single signal.

Use assignments on **all** variables in the grouping procedure. Take $`\lfloor v/2\rfloor`$ triples all through one anchor variable, covering the variables in pairs outside the anchor, with a single repeated companion if necessary. Take three other triples away from the anchor for the two parity subtrees and the spare parity adjustment. Omit these and the anchor triples when assigning data pairs. Equivalently group first and drop the omitted positions, then discard empty groups.

For a flag, on each anchor triple require the six deletions compatible with both the assignment and its complement. Only two local assignments remain possible. The anchor fixes their common orientation. Flags from different groups differ on at least one such triple and in at least two required positions in each direction. This suffices for the one-edit check. For the parity adjustment use **one of the six** deletions on the third spare triple compatible with both orientations. Its identity may depend on the group. There are now no free SAT variables.

To keep $b$ constant without depending on which flag will be used, restrict the kernel of $L$ on the $`2M`$ paired positions by **one extra equation** that their total variation is even. The translated-flat proof goes through unchanged with the new flags and any origin adjustment just described. Here $`2M=n-8(\lfloor v/2\rfloor+3)`$. We get

```math
 \mathrm{rank}(L)\ge n-8(\lfloor v/2\rfloor+3)-1-2G(8r-1).
```

Thus even allowing degree strictly below $`r=\lfloor v/\log_2 v\rfloor`$, the rank deficit is only $`O(v)`$. The two parity subtrees each take eight signs of one spare triple and a distinct ninth position on the third. [The anchor test](../experiments/sharing_one_anchor_across_the_sat_signal_flags.py) checks both repairs on 308, 448, 2,676 and 6,104 pairs, including every position outside the omissions. The smaller two runs enumerate all assignments and verify exactly two orientations per flag.

**Additive limit.** This is sharpness of the ratio alone. In both layouts fixing all data and flag positions and the single bit $b$ leaves at least 23 dimensions. Every original gate has degree at most two there. In particular even inside the dual parity trees each AND of two signed parities has degree at most two and each completed parity is affine. The [section lemma](one-satisfiable-input-in-any-fixed-space-of-permission-changes.md) therefore still proves individual support on these layouts for sufficiently large $v$. The first layout even retains order $`v^2`$ dimensions from unused triples. Reaching almost full rank does not show that the final few independent questions are necessary.

## Checks and unresolved step

[The signed experiment](../experiments/paying_for_both_affine_operands_of_one_sat_test.py) uses $`r=3`$ with columns formed by one and the binary address. For 12, 14, 18 and 22 SAT variables it checks 80, 224, 880 and 2,240 data pairs respectively. It tests both explicit YES repairs, all single edits of one rejection per size, two supporting rows on eight actual YESs per size, and signed gates on the chosen shifts. At 12,320 permissions the direct implementation budget is 146,336 gates charging two rails. It costs 2,966 products with the one-product choice. On each small flat every nonzero shift passes on at most 64 of 512 translations, and the original clause solver checks all eight rows of the selected flat.

[OneOrigin.translate](../lean/OneOriginAmongRejectedTranslations.lean) checks the count and the resulting unit sum for **any** tightening with mandatory origin. The other reductions are handwritten. An initial mixed-second-difference test on two inner products required preserving all values of a selector. The independent-column test replaced it because allowing arbitrary removal of false positives is essential to the comparison. No lower bound on the minimum cost of a **supported proof** follows from the rank of $J$. Indeed its own small construction already has support. A way to select supported signals at low cost could use the local accepting arms without linearizing the entire truth table. That remains open for arbitrary shared circuits.
