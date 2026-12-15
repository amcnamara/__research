# When the three-copy bound is attained on eight names

December 15, 2026. Family 885. Independent check of [the two triangles and the transposition](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#two-triangles-and-a-transposition) at `298cb7abf`.

Consider the two equally likely maximally entangled questions on eight names, the identity and a permutation with cycle lengths $`3,3,2`$, asking for opposite products of the players' signs. Let $`L_D`$ denote the largest bias with a pure prior of Schmidt rank at most $D$ and arbitrary local work. Use the notation

```math
 b=\sqrt3/2,\quad L=(7b+1/b)/8,\quad p(k)=\lceil k/3\rceil,\quad\space
 (Ru)_k=u_{p(k)},\quad B=(I-bR)^{-1},\quad\space
 a_D=\frac1{8b\|B\|_{2\to2}^2}.
```

The check gives an equality criterion for every positive integer $D$.

```math
 L-L_D\ge a_D,\qquad\space
 L-L_D=a_D\quad\Longleftrightarrow\quad D=3^r\space
 \ \text{for some integer }r\ge0. \qquad (1)
```

At every rank the **directed assignment** upper bound itself reaches $`L-a_D`$. It can always be implemented with Schmidt rank $`2D`$. The difference in (1) concerns physical Hermitian sign measurements with the original rank budget.

[Regev and Vidick, Claim 5.6](https://arxiv.org/pdf/1207.4939#page=27) already give an unbounded dimension requirement for a different family near perfect bias. Here $`L=25\sqrt3/48\lt1`$. [Leung and Wang v2, pp. 2–3](https://arxiv.org/pdf/1311.6842v2#page=2) order Schmidt coefficients for state exchange. For these signs we must also test the same local operator on incoming and outgoing coordinates. The [earlier joint assignment](rank-exchange-as-two-referee-rays-merge.md#the-assignment-with-an-arbitrary-discarded-pair) and the [biased swap](two-maximally-entangled-questions-on-a-reversible-clock.md#a-weighted-bound) distinguish the joint index from the question alone.

## Capacities and equality in the ordered bound

Compress each measurement to the question space times its local Schmidt support, padding by zeros to size $`8D`$. This gives Hermitian contractions $`A,C`$ even if a measurement sends amplitude outside the support. Conversely each such contraction defines a binary measurement with effects $`(I\pm A)/2`$ or $`(I\pm C)/2`$. The compact optimization on these matrices and the nonnegative unit vector $u$ of ordered Schmidt amplitudes attains its maximum. Extra local work cannot avoid this reduction.

Use the permutation eigenbasis and its conjugate on the two sides. Denote the eigenvalues by $`\lambda_i`$, with three positive labels at $1$, one negative at $`-1`$ and two of each nonreal cube root. Put $`c_{ij}=|1-\bar\lambda_i\lambda_j|/2`$. Then eight times the bias is bounded above by

```math
 \sum_{i,k,j,l}c_{ij}u_k u_l W_{ik,jl},\qquad\space
 W_{ik,jl}\ge (|A_{ik,jl}|^2+|C_{ik,jl}|^2)/2 .
```

Indeed the signed summand uses the real part of $`(1-\bar\lambda_i\lambda_j)A_{ik,jl}C_{ik,jl}/2`$. Choose $W$ doubly stochastic by filling the row and column deficits of the right side with their normalized outer product, if needed. Use a convex combination of permutations of the full labels. For example, Hall's condition on the positive support follows from the row and column sums, and subtracting the smallest mass on a perfect matching permits iteration. A stochastic bound on the compressed question rows would already fail using just the swap of the two real eigenvalue labels with a biased prior qubit.

Use price $`1/b`$ at the negative type and $b$ at every other type. On an edge from amplitude $x$ with price $s$ to amplitude $y$ with price $t$, use loss $`(sx^2+ty^2)/2-c_{ij}xy`$. All these losses are nonnegative. They sum, with weights $W$, to the gap below $`8L`$.

For a negative row of amplitude $x$ landing at a positive column of amplitude $y$, charge the row $`(x-by)^2/(2b)`$, the entire loss. Otherwise charge it $`(1-b)x^2/(2b)`$. The latter inequality is strict at $`x\gt0`$ for a nonreal destination, since multiplying the available loss by $`2b`$ gives

```math
 x^2+b^2 y^2-bxy=(by-x/2)^2+3x^2/4.
```

Charge negative columns in reverse as well. On a negative-to-negative edge the two charges together cost $`(1-b)(x^2+y^2)/(2b)`$ against available $`(x^2+y^2)/(2b)`$. This explicitly handles the only shared edge type. Between two of the other labels with positive amplitudes, zero loss requires different types and equal amplitudes.

Here is a discrete alternative to the layer integration in the parent’s (5). After multiplying the row charges by $`2b`$, weaken the positive-target cost to $`f_y(x)=(x-by)_+^2`$. Give each miss a dummy target with cost $`m(x)=(1-b)x^2`$. There are three real target slots for each $`u_l`$, ordered by decreasing amplitude. For each permutation, consider only the injection of its negative rows. Rearrange this injection greedily, giving row $k$ the largest remaining target $`v=u_{p(k)}`$. We have $`v\ge u_k`$.

* If row $k$ currently has real target $`w\le v`$, the improvement from changing to $v$ is $`f_w(x)-f_v(x)`$, nonnegative and nondecreasing in $x$. One may take $v$ if free, or exchange targets with a later row at no cost increase.
* For a dummy the improvement $`m(x)-f_v(x)`$ is nonnegative and nondecreasing on $`[0,v]`$. Below $`bv`$ this is immediate. Above $`bv`$ its derivative is $`2b(v-x)`$. Thus this exchange also works.

This prices both directions separately, even if some amplitudes vanish or coincide. With $`e=(I-bR)u`$ and positive part $`e_+`$, the total loss in bias is at least $`\|e_+\|^2/(8b)`$. Since $`B=\sum_{i\ge0}b^i R^i`$ is nonnegative, $`0\le u\le B e_+`$, proving the lower bound in (1).

## Why equality fixes the shape

At equality in the bound, $`u=B e_+`$ by equality of norms, so $`e=e_+`$. Also $u$ is a top left singular vector of $B$. The matrix $`BB^\mathsf{T}`$ is strictly positive since every row of $B$ has a positive first entry. Its nonnegative top vector is strictly positive and unique up to scale, by Perron–Frobenius. For $`\lambda=\|B\|_{2\to2}^{-2}`$ we have

```math
 e=\lambda B^\mathsf{T}u\gt0,\qquad\space
 u=bRu+e,\qquad e=bR^\mathsf{T}e+\lambda u. \qquad (2)
```

Both $R$ and $`R^\mathsf{T}`$ preserve decreasing nonnegative vectors by repetition and consecutive sums of up to three terms. Thus $e$ is decreasing in the weak sense too. Conversely the positive top left vector is decreasing by power iteration from ones, and (2) holds for it.

1. Every negative row and column must use a positive slot. Missing would leave strict slack since $u$ is positive. In an optimal injection row $k$ must receive a slot of amplitude exactly $`u_{p(k)}`$. In the greedy steps above, taking a strictly larger available $v$ instead of $w$ is a strict gain at $`x=u_k`$ since $`u_k\gt bv`$. If $v$ was occupied by a smaller row, the gain is strictly larger than that row's loss. This follows because $`f_w-f_v`$ is strictly increasing above $`bw`$ when $`w\lt v`$. Thus equal-cost changes of target amplitude can only exchange tied rows.
2. Tied amplitudes have tied parent amplitudes by the first recurrence in (2), since both summands are decreasing. Therefore exchanging tied rows cannot affect the required parent amplitude. This proves the slot condition on every permutation occurring with positive weight in $W$.
3. Tied indices also have equal numbers of children, counting the root as its own child. By the other recurrence in (2) the sums of their children's $e$ entries agree. Earlier indices have at least as many children and all earlier entries are at least as large, with strict positivity. Thus counts agree and corresponding entries agree. Their children have equal amplitudes by the first recurrence. In particular two tied parents with three children each have all six children tied, since the child entries are ordered.

For $`D\gt1`$ the root cannot tie with vertex two. A tie would give equal child counts and would tie every child of the root with its self-child. Iterating the child rule would tie the root with a leaf, which has no children. For $`D\ge3`$, a tie of vertices two and three would make their whole level equal. Each subsequent layer must then be absent or full. Indeed children are filled left to right, with at most one partially filled parent, whereas the tied parents have identical counts and the level has at least two parents. The child rule propagates equality to the next level. With the root included, a complete tree has size a power of three.

## The odd closed block

Suppose $D$ is not a power of three. Let $S$ contain vertex two and all its descendants. This set is a union of amplitude classes. Otherwise two equal amplitudes, one inside and one outside, could be followed to their parents preserving equality. When the inside path first reaches two the other is at the root or at an index at least three. The root has larger amplitude and every index at least three has smaller amplitude. For $`D=2`$ there is just the root outside.

Use all seven slots for cube roots of unity at indices of $S$ and also the negative slots at indices $k$ with $`p(k)\in S`$. There are exactly

```math
 7|S|+(|S|-1)=8|S|-1
```

such coordinates. No edge of $W$ crosses this set. Edges incident to a negative label obey the parent amplitude rule. The other edges preserve amplitude. Every allowed edge joins distinct types, so the diagonal is empty.

All positive entries of $W$ now have strictly positive reward, since all amplitudes are positive and the types differ. The completion to $W$ therefore added no mass at equality. The average squared row norm of the two contractions is one in every row. Both row norms are at most one, so each equals one. In particular $`I-A^2`$ is positive semidefinite with zero diagonal and hence is zero. Further, $A$ is supported within the allowed positions of $W$. Its restriction to the indicated odd block is an involution with trace zero. This is impossible since its eigenvalues are $`1,-1`$ with equal multiplicities. This step excludes even contractions obtained by compressing signs on much larger local systems. Compactness gives strict inequality for the maximum at the specified rank.

## The directed optimum and the shared flag

Take the decreasing positive top left singular vector. Pair each negative slot at $k$ with a different positive slot at its parent, in both directions. These edges achieve the charges exactly. At each index the remaining classes have sizes $`2,2,r`$ for $`0\le r\le3`$. Put each class contiguously in circular order and shift by the floor of half the total size. Every class has size at most this shift, so the resulting directed permutation uses different types and equal amplitudes. Thus the assignment value is exactly $`L-a_D`$ for **every** $D$.

Assign unitary monomial matrices $`U,V`$ to this permutation with entry products cancelling the phase of $`1-\bar\lambda_i\lambda_j`$. Add one shared Bell pair and use the Hermitian signs

```math
 \begin{pmatrix}0&U\\[0pt] U^*&0\end{pmatrix},\space
 \qquad\space
 \begin{pmatrix}0&V\\[0pt] V^*&0\end{pmatrix}.
```

The forward and reversed scores are conjugates with the same real value. This realizes the assignment at rank $`2D`$. The extra flag consumes a shared resource. At $`D=3^r`$ all indices on a level have equal amplitudes by the invariance of level-constant vectors under $R$ and its transpose. Pair the residual slots across each whole level. Internal vertices have no positive slots left and the leaf level has even cardinality for $`r\ge1`$. At $`D=1`$ the root has two positive slots left. Thus each level's residual list has even size and each type occupies at most half. Shifting by half gives an involution. The phases are conjugate on reversed positions, so the signs already act at rank $D$. This finishes (1).

## Size and tests

For an independent check of the rate put $`l=\lceil\log_3 D\rceil`$. The first column has entries $`b^{\lceil\log_3 i\rceil}/(1-b)`$, giving $`\|B\|^2\ge D b^{2l}/(1-b)^2`$. For any $x$ and each row $i$, stop the ancestor expansion at depth $l$, putting the geometric remainder on its last term. Weighted Cauchy gives

```math
 |(Bx)_i|^2\le \frac{\sum_{k=0}^l 2^k}{(1-b)^2}\space
 \sum_{k=0}^l (b^2/2)^k |x_{p^k(i)}|^2.
```

Summing over rows costs at most $`3^k`$ at depth $k$. Since $`3b^2/2=9/8\gt1`$ this gives $`\|B\|^2=O((9/4)^l)`$. Thus $`a_D=\Theta(D^{-\log_3(9/4)})`$. The parent’s intervening-rank construction loses at most another $`3b/(8D)`$ by pairing ordered leftovers, which is lower order. The strictness proved here is consistent with its relative asymptotic. An exact formula for the physical optimum between powers remains open in this check.

* [Exact joint dual prices](../experiments/joint_dual_prices_for_two_triangles_and_a_transposition.py) use integer pairs for $`\mathbb Z[\sqrt3]`$. Each Hungarian assignment comes with row and column potentials checked against every edge and for equality on the permutation. All 203 ordered nonzero lists with integer amplitudes from zero to three and lengths one through six pass, including ties and padding. With unnormalized amplitudes $`(5,5,4,2)`$ the objective for twice the half-chords is $`296+411\sqrt3`$, giving an upper bias about $`0.8998865`$ after division by 16 times the squared norm.
* [Actual signs and inputs](../experiments/when_the_directed_assignment_needs_an_extra_schmidt_bit.py) use a permuted physical order, both original question matrices and the same prior throughout. The partial swap gives a compressed absolute row sum $`6/5`$ at bias $`0.1`$. Thirty complex contractions with independent padding pass the joint bound. The directed constructions agree with the formula through 14 tested sizes from one to 27. At $`D=2`$ the seven-dimensional obstruction is present. The directed value $`0.9006358881`$ to ten decimal places is attained at rank four. No claim of optimality at rank four is needed.
* [Lean 4.19](../lean/OddBlockInTheThreeCopyAssignment.lean) checks the last trace step by passing to the range of $`(I+A)/2`$. Run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OddBlockInTheThreeCopyAssignment.lean` in the pinned math workspace. The declarations `idempotent`, `parity` and `subtree` print only `propext`, `Classical.choice` and `Quot.sound`. The equality structure and the spectral calculations are by hand.

This is a finite-rank result for explicit quantum questions. It does not supply a succinct implementation or a complexity-class conclusion.
