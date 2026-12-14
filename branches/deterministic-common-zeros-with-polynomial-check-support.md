# Deterministic common zeros with polynomial check support

**One public table works on every source of the given length.** For any fixed positive integer $c$ there is a deterministic polynomial-time reduction to two matrices on the same $N$ coordinates over $`\mathbb F_3`$ and $`\mathbb F_5`$. Each kernel has dimension $`N/100`$. Every nonzero linear combination of the checks, meaning a nonzero row in their span, has support size $t$ satisfying

```math
  64t \gt N^{c/(4c+2)} .
```

The existence of two kernel words with no coordinate zero in both is NP-complete even with a polynomially checkable certificate for this support bound. Thus one can take any fixed power strictly below a quarter, allowing a constant factor. The [deterministic logarithmic construction](a-common-zero-after-reindexing-the-two-demand-systems.md) and [random linear construction](certifying-linear-check-support-at-both-demand-primes.md) have different guarantees. The latter still gives a larger minimum support. Its [distance certificate alone permits false covers](false-covers-with-certified-constant-and-distinct-multipliers.md).

## Why the two directions matter

A tempting product fails already at the first doubling. On 24 positions index by one projective direction in each of the two prime planes. At either prime take all linear evaluations on its directions, using $`(1,i)`$ in increasing residue order followed by $`(0,1)`$. Any two words have a common zero. Now on the square allow sums of an arbitrary word in each row and an arbitrary word in each column. At each prime the dimension is $`24\cdot4-4=92`$. Every row and column of a check annihilates the small code. Its minimum nonzero weight is four, attained by multiplying two repeated-column differences. Yet at three the array with rows 1121, 1221, 1112, 1122 indexed only by the ternary direction of each axis is in this sum and never zero. The checker verifies inclusion by rank, also at five for a separate array. Such an inner space can hide every old hole, even on a false complete graph.

Instead we bound the zeros of **combinations of rows**, then the size of a dependency among **columns**, using the same multiplicative character estimate in different fields. We use [Weil's character sum bound](https://doi.org/10.1073/pnas.34.5.204) in the form of [Lidl and Niederreiter, Theorem 5.41](https://doi.org/10.1017/CBO9780511525926.007), also stated as [Theorem 5 here](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35). For a multiplicative character of order $`e\gt1`$ on a field of size $v$, extend its value at zero by zero. For a monic polynomial of positive degree which is not an $e$-th power and has $r$ distinct roots in the splitting field, the absolute complete sum is bounded by $`(r-1)\sqrt v`$.

## Coordinates and generators

Start with $d$ old coordinates, $`d\ge1`$. Let $Q$ be the smallest positive power of $`2^{20}`$ at least $`d^c`$. Work in $`F=\mathbb F_Q`$ with generator $g$ of its multiplicative group. Take

```math
 A=\{a^{32}+a:a\in F\},\qquad B=(Q^2-Q)/2,\qquad N=dB .
```

The additive map has kernel the subfield of order 32, so $`|A|=Q/32`$. Also $`15\mid Q-1`$ and $`100\mid B`$, since $`2^{20}\equiv1\pmod{25}`$. Use the $B$ monic irreducible quadratics $f$ over $F$ as columns. These correspond to conjugate pairs from $`E=\mathbb F_{Q^2}`$ outside $F$. For each $`x\in A`$ define

```math
 G_{x,f}=\log_g f(x)\pmod {15}.
```

All entries exist. Reduce the same table at each prime $q$.

## Extension field counts the holes

Take arbitrary coefficient vectors $a$ and $b$ at three and five. Let $Z$ count columns where both products $`aG,bG`$ vanish in their own fields. Use the order-fifteen character $`\chi(g)=\exp(2\pi i/15)`$ on $F$ and its lift $`\psi=\chi\circ\mathrm{Norm}_{E/F}`$. Surjectivity of the norm gives the same order. For frequencies $`(s,t)\in\mathbb F_3\times\mathbb F_5`$ the summand on a column with root $y$ is

```math
 \psi\left(\prod_{x\in A}(y-x)^{e_x}\right),
 \qquad e_x=(5sa_x+3tb_x)\bmod 15 \in\{0,\ldots,14\}.
```

Indeed the norm of $`y-x`$ is $`f(x)`$. Orthogonality over the fifteen frequencies counts each simultaneous zero fifteen times. Using both roots of each column therefore gives $`30Z`$. All-zero exponents contribute $`Q^2-Q`$, including at the trivial frequency. Otherwise a positive exponent below fifteen prevents a fifteenth power. The sum on $E$ is bounded in magnitude by $`(|A|-1)Q`$. Removing the $Q$ elements of $F$ leaves magnitude at most $`|A|Q`$. Hence

```math
 30Z\ge Q^2-Q-14|A|Q\gt B .
```

In particular $`Z\gt B/30`$, including when one or both vectors are zero. At one prime a nonzero coefficient vector gives nonconstant character terms at all nonzero frequencies. Inserting the unit phases for any specified output, its fraction of occurrences is at most

```math
 \frac{1+(q-1)|A|/(Q-1)}q\lt\frac12 .
```

Consequently the constant one and all rows of $G$ stay independent after removal of a prefix of length at most $`B/100+1`$.

## Base field counts the support

Suppose $`Gw=0`$ at prime $q$ with exactly $t$ nonzero coefficients. Lift these coefficients to integers in $`\{1,\ldots,q-1\}`$. At every $`a\in F`$ the order-$q$ character sending $g$ to $`\exp(2\pi i/q)`$ takes value one on

```math
 P(a)=\prod_{f:w_f\ne0} f(a^{32}+a)^{w_f}.
```

There are no ground-field zeros. Each monic factor before the exponent has 64 distinct roots since the quadratic is separable and the inner derivative is one. Different factors have disjoint roots. The positive multiplicities below $q$ rule out a $q$-th power. The bound now applied on $F$ gives

```math
 Q\le(64t-1)\sqrt Q,\qquad 64t\gt\sqrt Q .
```

## Exact rate and projection

At each prime let $h$ be the nullity of the old matrix. Repeat each entry of an old word on its own block of length $B$. Independently add an arbitrary row combination of $G$ on each block. Put $`W=B/100`$. In the first $h$ blocks permit an additional arbitrary zero-sum correction on the first $`W-|A|`$ coordinates. In the others use the first $`W-|A|+1`$. These lengths are positive. The two primes can use different $h$ and hence different corrections, all within the same first $`W+1`$ positions.

On each tail, pivot the constant and rows of $G$ to recover coefficients including the old scalar. Check every remaining tail entry against its prediction, then check that the sum of discrepancies on the prefix is zero. Apply the old equations to the recovered scalars. These are explicit linear tests. Each new direction is independent of the others by tail recovery and by the independent prefix differences. The nullity is exactly

```math
 h+h(W-1)+(d-h)W=dW=N/100 .
```

Every old covering pair still covers by repetition. Conversely, if the recovered scalars vanish together on a block, more than $`B/30`$ holes precede the corrections there, and $`W+1\lt B/30`$. At least one hole remains. This works simultaneously on every old pair, even for prescribed affine right sides since the local directions are unchanged. The projection needs no source solver.

Every check in the row span annihilates independent row additions on each block. Its restriction on any nonzero block has weight greater than $`\sqrt Q/64`$ by the base-field argument. Since $`N^c=d^cB^c\le Q^{2c+1}`$, this proves the claimed exponent.

## Recognition, hardness and cost

For fixed $c$ we have $`Q\le 2^{20}d^c`$. Find the first primitive binary polynomial of the right degree by cycling through powers, store the entire logarithm table, and enumerate quadratics in order of linear then constant coefficient, keeping those with no root. All these steps and writing the two matrices take polynomial time in $d$ and the old input size. The constants preclude treating this as a practical large printer.

For the sufficient public test, try the possible field sizes at this length, requiring integral $`d=N/B`$ and the prescribed choice of $Q$ for that $d$. Reconstruct $G$, require rank $`99N/100`$ and test that every supplied row annihilates $G$ separately in every block. This is polynomial for the explicit coordinate input. It certifies the support bound even if the matrix came from a different producer. It does not recognize all matrices satisfying the distance inequality.

Use the [graph reduction](a-common-zero-after-reindexing-the-two-demand-systems.md) from three-colorability. Join the input to a twelve-clique, then use edge differences of vertex labels at each prime as old words. A spanning tree and its fundamental cycles give the old checks. A pair without a common zero is exactly a proper coloring by fifteen colors, since the two residues together name one of fifteen labels. The clique consumes twelve distinct colors and the original graph must avoid them. Conversely any three-coloring extends. This proves hardness on the accepted inputs. A proposed pair and the public tests can be checked in polynomial time. The complementary universal common-zero question is coNP-hard there.

For the [opposite marker in the signed base printer](a-common-zero-after-reindexing-the-two-demand-systems.md#extension-and-tied-pools), take the actual ordered groups and a covering pair $`(u,v)`$. Put $`z_i=((10u_i+6v_i)\bmod15)-1`$. This lies between zero and thirteen. Select $`60+z_i`$ true sites among 133. Assign sixty distinct tokens on each side, evaluate the prefix gates and solve the balanced charge equations along spanning trees. The [signed clause extension](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials) has polynomial cost in the printed rows. This proves existence and constructive extension given a covering pair. The ability to find such a pair or to answer a protected query remains an extra computational requirement.

## Reproducible comparisons

Run the [checker](../experiments/check_symmetric_norm_demand_blocks.py) against the [construction](../experiments/deterministic_common_zeros_from_irreducible_quadratics.py).

```sh
python3 -B experiments/check_symmetric_norm_demand_blocks.py
lean --trust=0 lean/QuadraticNormDemand.lean
```

The scaled test uses $`Q=256`$, binary polynomial 285 and the first fifteen field points in place of $A$. Here the same estimate gives $`Z\ge384`$. Drop forty final columns and move to the front the 185 zero or repeated projective exceptions found at either prime. The reserve length is 311 or 312. Even the larger reserve together with the forty deletions cannot remove all holes. Tail pivots exist by elimination. A check is constant on the reserve by the available differences. Any check of weight at most two therefore vanishes there and is impossible on the tail by the projective test. Weight three occurs with coefficients $`(1,1,-2)`$ on positions $`(312,1406,22054)`$ at three and $`(315,1407,2225)`$ at five, with positions counted from zero. They annihilate the constant, all rows and all reserve directions.

All four one-block matrix tests passed. Changing a pivot coefficient in a nonpivot check preserves its independent leading coordinate and rank but fails local annihilation. On the complete graphs of orders fifteen and sixteen the lengths were 3,423,000 and 3,912,000, with nullities 34,230 and 39,120 per arm. The test decoded all coordinates after adding row and reserve terms, obtaining zero and 2,389 holes respectively. The second count concerns one assignment. Pigeonhole and projection exclude every assignment on the larger graph.

These tests use factored matrices and the group excesses. The production-size test built the actual set of 32,768 addresses for $`Q=2^{20}`$ and checked size arithmetic. It did not print the huge production matrices or full SAT clauses. The seven [Lean lemmas](../lean/QuadraticNormDemand.lean) check arithmetic, preservation of a hole, projection and rate at trust zero, using only propositional extensionality and quotient soundness. The character sum estimates, reduction and linear algebra above remain mathematical arguments.
