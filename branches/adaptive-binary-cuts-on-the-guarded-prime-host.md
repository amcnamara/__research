# Adaptive binary cuts on the guarded prime host

A tree may split on **arbitrary affine functions of all numbered bits** and run the [local real and dynamic field tests](one-false-pin-for-local-real-and-dynamic-field-tests.md) at its leaves. Give the entire path of cuts to polynomial calculus over the binary field. The other solvers can learn all local consequences through the same bounded interfaces. On a growing subfamily of the same false switch instances, some path survives to depth $`\Omega(\sqrt n)`$, even with polynomial calculus degree a small positive multiple of $n$. Here $n$ counts inner groups. This is depth $`\Omega(N^{1/6})`$ on $`N=\Theta(n^3)`$ printed bits.

In particular a dense change of binary basis followed by small-depth coordinate tests does not suffice for this combination. The result concerns the **support** of the surviving local tables. No equality of real probabilities on opposite branches is claimed. It gives no hardness of finding the satisfying assignment.

## Which deductions a branch can use

Use exactly the guarded construction of [the common false pin](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-false-pin-on-the-literal-print). The wrong pin is fixed before starting. A node asks for one bit of an affine binary function of the entire print. The next function may depend on the answers. The terminal system receives all the original axioms, and binary polynomial calculus (PC) additionally receives the path equations. It may solve and substitute the path equations before its degree-bounded work. A consistent system of such equations has an affine solution parametrization. Substituting its free variables back into the old coordinates by a linear or affine left inverse preserves the degree bound. On the path the resulting expressions agree with the originals.

Keep the [previous proof rules](one-false-pin-for-local-real-and-dynamic-field-tests.md#the-proof-rules-and-the-common-budget) for extra pins, local communication, real probabilities, supported signed integers, positive semidefinite moments and dynamic PC in any number of fields. Raw names are the interface. The other solvers do not receive new global parity constraints in their own representation. They can use even the exact local projections of the affine equations, since eliminating over the binary field expresses these by affine equations on the interface. Each path may replay deductions from its prefixes. There is no inference importing certificates from a sibling except closing a tree when every leaf refutes.

Grant the ordinary guard argument for PC. A depth-$t$ path costs $t$ additional binary degrees to multiply its lines by its indicator. For pure binary PC, summing the guarded refutations at the leaves recovers a root refutation. For the separate size comparison of tree-like resolution over parities see [the width reduction in TR23-187, page 4](https://eccc.weizmann.ac.il/report/2023/187/download/#page=4). Neither argument directly guards a real support test or a step in another characteristic by a dense binary parity. The [earlier mixed-field branching rule](mixed-field-local-communication-on-functional-pigeonholes.md#branching-on-sites) charges the sites of the guard in the local messages. We bound depth for the mixed leaves here, without inferring a leaf bound exponential in that depth.

## Instance and costs

Choose the [two permutation batches](pinning-linear-sized-records-before-the-first-public-pair.md#hosts-beyond-the-nine-site-comparison) with the same prime 29 and the same NO choice, requiring the stronger expansion

```math
            |V(J)|\gt(31/16)|J|,\qquad 1\le |J|\le h,
            \qquad h=\lfloor n/2^{256}\rfloor .
```

This still holds with probability tending to one. For $q$ rows and $`u=\lfloor31q/16\rfloor`$ their union bound becomes

```math
    \binom{2n}q\binom nu (u/n)^{3q}
      \le [400(q/n)^{1/16}]^q .
```

Use $`q\le u\le2q`$ and the usual binomial upper bound. The summands tend to zero at fixed $q$ and are bounded by a summable geometric sequence. As before require three distinct groups in each row, an event of probability bounded away from zero, and take the first batch diagonal coefficients from $`\{1,2\}`$ and all other coefficients one. The NO estimate uses only the nonzero coefficients. Each group has six occurrences. The graph on groups joining two that occur together in a row has degree at most twelve.

Let $t$ be the maximum depth, $d$ the PC degree, $k$ the local table width, $`w\le k`$ the communication width and $a$ the extra pin budget. Require $`k\ge3`$ and charge both factors of a moment within $k$. One sufficient bound is

```math
\begin{aligned}
 C&=\sum_{i=0}^{8}12^i,\qquad b=a+k,\qquad L=Ct+15b,\\[0pt]
 31tL+15b+2t+2k+2d+10&\le h/64 .
\end{aligned}
```

Thus $`a,k,t`$ may all be small positive multiples of $`\sqrt n`$ and $d$ a small positive multiple of $n$. This test allows arbitrary repeated adaptive local communication. It does not bound the time needed to construct the adversary.

## Three closure costs

For a set $S$ of groups use the inclusion-maximal minimizer of
$`|V(F)\setminus S|-\lambda|F|`$ over at most $h$ rows, and add its groups to $S$. Use costs $`\lambda=15/8,7/4,3/2`$ in decreasing order, called the large, middle and ordinary closures. The [nesting proof](pinning-linear-sized-records-before-the-first-public-pair.md#making-the-pins-consistent) applies for each and also when increasing the cost, because the larger cost only favors adding rows to the union. More explicitly, for $`S\subseteq T`$ and $`\lambda\le\mu`$ apply the set inequality at equal cost, then subtract $`(\mu-\lambda)|F|`$ on the larger query and the corresponding term for the union on the other side.

With at most $`h/64`$ initial groups every minimizer uses at most $`16|S|`$ rows by comparison with the empty set. Thus all required unions fit. A resulting closed set $B$ contains exactly the rows of the minimizer as its internal rows. For any nonempty collection $J$ of at most $`h/2`$ other rows,

```math
                    |V(J)\setminus B|\gt\lambda |J| .
                    \qquad (1)
```

Indeed adjoining it strictly increases cost. Closing again at the same or a lower cost makes no change whenever the size budget holds. These domains are also valid closed sets for the [ordinary vector reduction](one-false-pin-for-local-real-and-dynamic-field-tests.md#a-shared-target-for-all-degrees), which allows generators through $`h/8`$.

A large closure costs at most $`31|S|`$ groups by the row bound and the minimizing inequality. Starting with a large closure $B$, the middle closure of $`B\cup T`$ adds at most $`15|T|`$ groups. The added rows have more than $`15/8`$ fresh groups per row by (1), but at most $`7/4`$ per row plus $`|T|`$ groups by minimization. This gives at most $`8|T|`$ added rows. Both bounds hold also with no added rows.

## A determinant test on a fixed base

Fix any legal assignment on a large or middle base $B$ of the sizes above. The ordinary vector reduction $R$ is now relative to this base. A raw bit on the wrong switch pulls back to a constant or a Boolean function of one group. Thus each parity question has the form

```math
                    c+\sum_i f_i(x_i)\pmod 2 ,
```

where $`x_i`$ is a letter. The residual support is the set of groups outside the base on which the unary term is nonconstant. For a system of $r$ residual parity equations, $`r\le t`$, assume every nonempty sum has residual support greater than $`Ct`$. Then **for every right hand side** its binary indicator product $G$ has $`R(G)\ne0`$.

To see this, write the $r$ unary terms at a site as one vector $`f_i`$. Choose $r$ pivot sites at mutual graph distance greater than eight and adjacent-letter changes at them whose vector differences form a basis. While the chosen vectors span a proper subspace, annihilate them by a nonzero linear functional. More than $`Ct`$ groups still vary under it. The excluded balls contain at most $C$ groups each. At a remaining varying site some consecutive letters modulo 29 have different scalar values.

Write $T$ for the pivots, $U$ for the ordinary closure of $`B\cup T`$. For a term on groups $A$ outside $B$ put $`V=\mathop{\mathrm{cl}}\nolimits(B\cup A)`$ with the ordinary cost. From the common vector read its entries tagged by subsets of $U$ and add their lifts on $U$. On a single term from $V$ this gives exactly the [conditional projection](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels) to $`U\cap V`$ then lift to $U$, by formula (5) of that proof. A zero vector therefore tests zero on $U$. We will sum this readout over a cube of $`2^r`$ assignments differing only in the selected adjacent-letter changes. Terms for which $V$ omits even one pivot automatically give zero.

### Terms whose closure reaches every pivot

Every term of the product uses at most $r$ groups. Suppose $`T\subseteq V`$, so $`U\subseteq V`$. Partition the fresh groups of $V$ into connected components of its new rows, using only shared fresh groups to connect them. Count an isolated fresh group as a component. On one component write $e$ for its new row count, $j$ for its fresh group count, $s$ for its input count from $A$ and $p$ for its pivot count. Then

```math
                  7e\lt4j,\qquad 2j\le 2s+3e.
```

The first is (1), or immediate on an isolated group. For the second, drop this component's rows from the minimizing row set. Only the $`j-s`$ groups outside the input and base disappear. If $`p\ge2`$ then $`e\ge4p`$. From each pivot follow a path of fresh groups towards another pivot using four successive rows. Take shortest paths so these rows are distinct. Two such initial segments cannot share a row, as that would yield a path of length at most seven between their starting pivots.

Consequently $`s\gt e/4`$, and $`s\ge p`$ with strict inequality for $`p\ge2`$ or $`p=0`$. Since $`|A|\le r=|T|`$ equality holds in each component. It has exactly one input and one pivot, and its $`(e,j)`$ is one of $`(0,1),(1,2),(2,4)`$. The possibility of three rows would require an integer strictly above $`21/4`$ and at most $`11/2`$. [SeparatedPrimePivotCounts.allSharp](../lean/SeparatedPrimePivotCounts.lean) verifies these implications for any finite component list.

Apply the same argument first to $`A=T`$. In $U$ an isolated pivot is free. One new row is binary after fixing the base, and one can choose its other fresh group so the row hits its center at the initial pivot letter. With two new rows each has two or three fresh groups by (1). To cover four connected groups they are two full triples sharing two groups or a binary and a triple sharing one. In the latter case the pivot must be private to the triple, since fixing an input in the binary would make choosing just the binary strictly cheaper. In both cases one can hit both centers with any specified initial pivot value. The two coefficient rows remain independent upon deleting the pivot column, since the remaining nonempty supports differ. Increasing that pivot by one changes each incident value by one or two. Thus both choices are legal with everything else unchanged. Combining components realizes the promised cube.

### What averaging can hide

Return to a term for which $`T\subseteq V`$. In each component of $V$ there is one pivot and one input. The conditional average on $U$ factors across components since the base is fixed. If an input is in $U$ but is not the pivot, the corresponding factor is constant on the cube.

An input outside $U$ needs special care. The minimizing choice for the pivots can be made within the rows of $V$ by nesting and hence separately in its components. On an isolated group or one binary row the pivot closure already has the whole component. On two full triples, taking both ties the empty set and neither single row improves it. Maximality takes both. For a binary and a triple, a pivot private to the triple again admits both rows at a tie. The only remaining situation is a pivot in the binary and a term input private to the triple. Then $U$ uses just the binary. The conditional law of the exterior input given the shared letter is its singleton law, by the pair product property of the triple. This holds also for the signed kernel modulo two. The factor is again constant on the cube.

Thus every term except those actually using all $r$ pivot groups gives zero in the cube sum. Expand one factor of $G$ per equation. A surviving term selects one distinct pivot in each factor. Summing over the cube gives the product of the corresponding differences. The sum over bijections is the determinant in characteristic two, equal to one by construction. This proves the nonzero-vector claim. At rank zero the guard of consistent equations is one.

## Answering the cuts online

Keep a set $S$ of paid groups and a legal assignment on its large closure $B$. Start empty. All combinations of answers whose residual supports are empty must be correct on $B$. Every other combination must have residual support larger than $L$. Allow arbitrary constants in these combinations, with their known answers. At a new question, temporarily forget its answer and perform the following operations on the enlarged **space of questions**.

1. If a combination has between one and $L$ groups of residual support, add that entire support to $S$ and take the new large closure.
2. Recompute residual supports and repeat until none has such a size. Do not assign the fresh letters yet.

Support outside a set depends only on the unary functions there. Each addition reduces the dimension of the residual space modulo constants by at least one, since at least one previously nonconstant combination becomes constant and none can do the reverse. Each new question adds at most one to this dimension. Thus over the whole path there are at most $t$ paid additions, and $`|S|\le tL`$. The accumulated closure costs at most $`31tL`$.

Let $`B'`$ be the enlarged base. Consider all combinations of the **old** questions now constant outside $`B'`$. We must satisfy their earlier answers together. Drop those already constant outside $B$ and choose a basis modulo those constants. Every nonempty basis sum varied at more than $L$ sites outside the old base. Apply the determinant test with the old base to that basis. All its terms after restriction to the old base use only sites of $`B'`$. Since $`B'`$ is an ordinary closed set too, read the resulting nonzero vector on $`B'`$ itself. It represents the actual indicator product there. Hence **one** legal extension to $`B'`$ realizes all these old answers. The same conclusion in rank zero uses ordinary extension.

If the new question becomes constant outside $`B'`$ after adding a combination of old questions, choose its answer by that combined value and the old answers. All such choices agree because their differences are old combinations just satisfied. Otherwise **either answer** preserves the invariant. This charges support even when the next question cancels almost every term of a previously dense question. At every node the argument keeps at least one child. It does not say that both children must survive.

## Why the other tests still have a common support

Fix the path reached by this rule, with its final large base $B$. For a set of up to $b$ further groups, take the middle closure after adjoining it to $B$. Use one legal extension on such a closure for any extra pin, as in the [conditional tables](one-false-pin-for-local-real-and-dynamic-field-tests.md#combining-the-tests). Every requested support is the projection of all legal extensions on the corresponding middle closure with those pins. For nested tests keep previous preimages fixed and close the union. Middle closure is idempotent and nested, so the result is the middle closure of $B$ with the union of the requested groups. The table laws come from the same conditional products, with the same moment positivity.

For any of these middle domains $Y$, at most $`15b`$ additional groups have been fixed. Every nonconstant residual combination from the final question space therefore still varies on more than $`Ct`$ groups. The combinations constant on $B$ are correct. For any legal extension on $Y$ the full path indicator $G$ still has nonzero ordinary reduction **relative to that extension**. Indeed take a basis of the residual equations and use the determinant test. The product of all the path indicators equals the basis indicator product on the unrestricted remaining letter cube. Such pointwise equalities give equal vectors. For example expand every unary function in a basis of the constant and the point indicators except for one letter. These tensor products are independent on the full cube, and simplifying products at each site never increases the group support. Each such simplification preserves the vector by local evaluation.

This proves more than nonzero reduction before pinning. To check a local binary consequence $p$ on a raw set, fix any one legal preimage in its middle closure $Y$ with all current pins. Relative to this base, every binary PC line $f$ satisfies

```math
                             R(Gf)=0 .
```

Indeed multiplying by $G$ kills a path equation identically. The original local equations hold on the closures used here. For a previously proved local message, it suffices to extend every assignment on the ordinary closure of the message names over $Y$ to include the old message domain. Take the ordinary closure of the union of the current ordinary domain and the old message's own middle domain. Projection onto either subdomain is onto by the positive extension kernel. The two generating sets, namely $Y$ with the message names and the old message's middle domain, together cost at most $`2(31tL+15b)+w`$ groups, within $`h/8`$. Thus the old message still holds. Apply the same argument at any earlier path prefix, whose base is contained in the new one.

The dynamic multiplication rule of the common reduction applies to the guarded lines at degree at most $`t+d`$ with one more group for the multiplication. Substitutions by affine solutions preserve the guarded identities since on the path the substitution restores each original name. Off the path $G$ vanishes. If $p$ were nonzero on this preimage, $`R(Gp)`$ would be nonzero since $p$ is now a nonzero constant. Thus the local message holds on every retained tuple.

All other fields use the previous unguarded argument with the current pins. For the optional dense transfer of an integer equation with certified zero expected square, use the [same tag cancellations](one-false-pin-for-local-real-and-dynamic-field-tests.md#combining-the-tests) after extending the base to $Y$. In detail, the middle domains embed into the ordinary intersection family. The pair inner products computed from the middle closures are the same ones obtained by ordinary projections, by the tower identity on the enclosing domain. Zero square thus forces the summed entries at each tag to vanish. After integer transfer, restriction to the larger base preserves these cancellations by computing each term on the ordinary closure of its old domain generators and $Y$. A tag shared by two old terms is still shared, now with the fixed values on $Y$. Multiply the resulting zero by the guard. The displayed budget covers these unions since at most two middle domains and one term or interface are required at once.

It follows by induction on deductions that the local supports survive on this path, including repetition of the permitted pin tests. This contradicts refutation at every leaf. Passing a whole new parity circuit to the real solver, requiring real probabilities to coincide with a distribution supported on the dense path equations, or applying a new semantic rule to dense formulas lies outside the proof.

## Controls

[The exact Python test](../experiments/check_separated_pivots_after_binary_cuts.py) fixes one endpoint of the two order-seven triples in the parent. Of 1,225 legal words, splitting on one indicator loses one or eight singleton values on the two children. Splitting on the parity of two indicators on opposite sides loses **no** singleton values on either child. On the equal child, the probability of the first indicator under uniform conditioning changes from $`1/7`$ to $`1/37`$. Each of the four remaining pivots has all 49 ordered changes on its own ordinary closure. This checks the distinction between support and law.

The actual order-29 calculation tests 9,512 cyclic changes across the small configurations for all coefficients one and two, checking the minors needed for arbitrary centers. It verifies 841 pair entries for the exterior singleton projection, and all 4,096 matrix and right-side pairs in dimension three. Two four-dimensional controls test full and deficient rank.

The [two signed switch files](one-false-pin-for-local-real-and-dynamic-field-tests.md#exact-checks-and-their-limits) contribute a separate cancellation test. Under the switch-one substitution choose a dense parity on 19,931 or 25,563 actual numbered names. It reads the three old bits plus one. Depending on its answer, toggle one named coefficient to ask the next parity. Every one of the four transcripts now fixes one old bit and leaves two of the eight unconstrained words. These counts precede the inner clause tests. The small files certify the substitution. They lack the expansion hypothesis. [Lean](../lean/SeparatedPrimePivotCounts.lean) checks the component arithmetic under version 4.19 with `lean --trust=0 -DwarningAsError=true SeparatedPrimePivotCounts.lean`. The printed declarations use `propext`, `Classical.choice` and `Quot.sound`. The graph, determinant and adaptive arguments are separate.

The [direct integer Hall count](how-many-native-field-totals-detect-the-missing-pigeon.md#where-the-information-changes) solves the earlier exposed pigeonhole obstruction without branching. On these guarded instances the [signed quotient](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#recovering-the-source-without-the-naming-tape) plus trying the deactivating polarity still supplies a full satisfying word in polynomial time. Neither is a mixed leaf refutation of the present wrong switch.
