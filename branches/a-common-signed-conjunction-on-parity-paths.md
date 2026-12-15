# A common signed conjunction on parity paths

December 15, 2026. Family 947. **One binary solve suffices on both signed outcomes of the growing path test.** The public reader uses a vertex cover of classes of signed pairs modulo the actual equations. It also solves the [bisection examples](bisection-at-one-lost-dimension-of-the-parity-products.md) with arbitrary pins. A single circuit with two hidden deletions can require unbounded cover size, so the general search at cut rank one remains open.

## The public test

Use the [mixed system](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and the [ordered recovery](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). Give [the reader](../experiments/choosing_signed_conjunctions_to_cover_the_measured_parities.py) the measured dimension, the equations and a cap $h$. At each of at most six old readings take **all** cubic corner indicators in the recovered span. Require the [paired form](one-remote-payment-for-each-missing-parity-product.md#public-decision) on the reading used. The two forbidden corners agree only at their selector. Their sum is a product over $`\mathbb F_2`$,

```math
 s(u+v+e),\qquad s=[i=b].
```

Here $i,u,v$ are old bits and $b,e$ are fixed bits. Write $Q$ for the span of these products with their full coefficients. We use no hidden generating sublist, deletion sites, order partition or rank decomposition.

For either choice $`c\in\{0,1\}`$, vanishing of the product is equivalent to the equality of two signed conjunctions

```math
 s[u=c]=s[v=c+e] .
```

Their sum is precisely the product, so both give the same class modulo $Q$. Compute its key by reducing the polynomial of either conjunction against a fixed echelon basis of $Q$. Store both conjunctions under that key. All stored conjunctions of one key take a common Boolean value on every solution, even if the equalities implied by the original gates were supplied in an unrelated basis.

Preassign zero to the zero key and to any class requiring opposite values of a bit for its conjunctions all to be true. Mark all gates with either choice already assigned. For every other gate put an edge between its two keys, retaining loops. Find any vertex cover of size at most $h$ by branching on either endpoint of an uncovered edge, stopping after $h$ choices. This costs $`2^h`$ times a polynomial. If no cover is found, skip this reading. Otherwise enumerate just the settings of that **one** cover. For each assigned key, including the preassigned ones, impose the indicated value on all its conjunctions.

* Zero forbids the joint setting of two literals. Add one binary clause.
* One requires each literal. Add both units.

Add any requested old pins on this reading. A binary model satisfies every product, because at least one equality has been enforced for each. Conversely a solution gives consistent key values and hence a model on one branch. This proves equality of the union of the branch solution sets with the original solution set, including under pins. With no pins, any completed reading settles the physical instance. Lift a witness and evaluate the original equations. Return OPEN if no reading completed. The total work is $`2^h`$ times a polynomial, since cover search and assignment search are consecutive. [Lean](../lean/OneSignedPairInsteadOfATriple.lean) checks the local equivalence and the two directions for an arbitrary cover given constancy within a key on solutions. In `branches` take the assignments of the preassigned keys from any actual solution for the completeness direction. The preassignment argument itself is above.

I checked algebraic cryptanalysis by linearization, ANF to CNF propagation, equivalence classes of monomials, vertex cover and binary backdoors. Grant the linearization in Choo, Soos, Chai and Meel, [Bosphorus, DATE 2019, page 2, subsection B](https://www.cs.toronto.edu/~meel/Papers/date-cscm19.pdf#page=2), the elementary edge branching, and [Aspvall, Plass and Tarjan, Theorem 1](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf#page=2) on the binary step. The added observation is the pair of interchangeable class keys per measured gate. The [old algebraic comparisons](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data) for coordinate recovery still apply. Grant [Jeong, Kim and Oum, v3, Theorem 1.1](https://arxiv.org/pdf/1711.01381v3#page=2) on finding a tree of bounded intersection dimension. It supplies no setting of the old variables. I found no direct transfer giving the same class test and leave priority open.

## The earlier shared paths

Each [three-item segment](bisection-at-one-lost-dimension-of-the-parity-products.md#making-a-path-indivisible) already equates four signed conjunctions. With $t$ the segment variable and $x$ the common variable, they are

```math
 (x+\sigma_a)a,\quad at,\quad tb,\quad (x+\sigma_b)b .
```

They continue through whole paths and meet at their ends. Hence one key covers the whole instance. A port where the two shifts differ requires opposite values of $x$ if that key is true. Preassignment suffices. This also explains the cheaper affine test on the shared port itself. Two prefixes ending there add to the port bit.

On the four-cycle comparison complement that first shared port and put its variable at the exposed marker of the [sparse mixed printer](../experiments/reading_triangle_components_before_a_physical_pin.py). With seed $1802$, physical bit $1717$ set to zero gives NO. At one the recovered word is $8$ and its lift passes all $13743$ equations. Ordinary unit propagation alone does not reject the zero mark. Both signs of a single extra public site, index $2$ in the recovered order starting at zero, suffice by the earlier binary test. The [selector reader](charging-the-selectors-of-a-large-parity-summand.md) also settles both without a recursive split. The new cost here is an explicit binary description for all pins.

## A family where two public controls miss

For a sequence of literals, take the conjunction of every consecutive pair and equate consecutive conjunctions. At each internal position the middle literal is the trigger, requiring equality of its neighboring literals. For a cyclic sequence also include the wraparound tests. Each printed gate is represented by its two forbidden corners.

Take twelve variables $`A_j,B_j`$ indexed modulo six. Form the cycle

```math
 (A_j,B_{j+1})_{j=0}^{5},\qquad
 (\neg A_j,\neg B_{j+3})_{j=0}^{5} .
```

The positive sibling changes only the second occurrence of $`A_0`$, from negative to positive. The common conjunction value must be zero in either system since both signs of $`B_0`$ occur. In the original cycle exactly twelve literals are true for every setting. Avoiding neighboring truths forces alternation, impossible because the two occurrences of $`A_0`$ in positions of the same parity are opposite. After the change, set all $`A_j`$ to zero and all $`B_j`$ to one. The first half alternates with true second entries and the second half has true first entries except at $`j=0`$. This assignment works across both joins as well.

For every one of $m$ groups introduce fresh $x,u,p,q$. Add the two noncyclic sequences

```math
 B_1,A_0,u,\neg x,B_3,A_2
 \qquad\text{and}\qquad
 B_1,A_0,p,x,q,A_2,B_3 .
```

All paths start on the same conjunction $`A_0 B_1`$ and end on $`A_2 B_3`$. On the positive sibling use $`x=1,u=p=q=0`$. The newly added conjunctions are zero. Thus a **single preassigned key** still covers every gate. These are full unpinned systems.

### Rank and hidden price

There are $`2m+2`$ paths including the two ways around the cycle. Their internal quadratic labels are all distinct. On the cycle, the offsets between consecutive $A$ and $B$ indices are $`0,1,2,3`$, each used once per $A$ index. Each label has a unique literal choice wherever used as a path conjunction. The corresponding conjunctions are independent because their quadratic monomials differ. Consequently the gate dependencies are exactly the even unions of paths. The affine rank is zero and the items form one direct summand with $`12+4m`$ selectors. A decomposition grouping whole paths has intersection dimension one on each cut, including inside a path. The [split-path count](bisection-at-one-lost-dimension-of-the-parity-products.md#making-a-path-indivisible) gives loss $`s+j-1`$ for $s$ split paths and $j$ parts containing a whole path. Since every path has a private label, order $d$ requires $`s+dj\ge 2m+2`$. No fixed order and total loss suffice.

Keep both corners of every gate except for omitting $`(x,u,B_3)=(0,0,1)`$ at the negative occurrence of $x$ in each group. The sum along a full path depends only on its end conjunctions. The positive-occurrence path therefore restores the missing gate on its companion path, and the remaining corner there restores the omitted one. No new corner appears. All scopes are distinct, and all quadratic monomials join the side containing $A,x$ to the side containing $B,u,p,q$. The [cubic cancellation and even-weight argument](bisection-at-one-lost-dimension-of-the-parity-products.md#realizing-the-list-with-one-hidden-deletion) applies.

Delete the twelve cycle sites and take low word zero. Every retained corner has at most one agreement elsewhere. At the negative occurrence of $x$ the retained corner has $u=1$, and the positive occurrence demands $p=q$ with trigger one. Every other fresh trigger is positive and has a cycle neighbor. This verifies the hidden budget of twelve. The full list requires at least $m$ explicit deletions. If a whole private group were undeleted, whichever sign of $x$ were low, one of its two forbidden corners would agree at that selector and an undeleted target. The distinction between the hidden and explicit tests grows.

### Physical comparison

[The checker](../experiments/check_signed_controls_on_rank_one_parity_paths.py) adds two idle initial bits, emits just the retained corners, reads the numbered coefficients, reconstructs the maximal list and compares both signed cases. On these files the older [selector algorithm](charging-the-selectors-of-a-large-parity-summand.md) starts with an internal conflict. At budget twelve its actual visits, in recovered order, were as follows.

| Groups | Measured bits | Equations | Visits on NO and YES | Binary solves on NO and YES |
|---|---:|---:|---:|---:|
| 4 | 37008 | 41502 | 231 and 14 | 1 and 1 |
| 13 | 414054 | 461958 | 191 and 10 | 1 and 1 |

All returned lifts passed full evaluation. The comparison concerns visits, with ordinary polynomial work per visit. On both negative files, for **each** choice of at most two old sites some setting survives unit propagation followed by all residual binary clauses. The [earlier control](what-a-negative-midpoint-search-proves-on-the-measured-bits.md) on three sites still succeeds. In the original indexing take $`A_0,A_1,B_0`$ and transport them through the printer. Their eight settings all fail. Enumeration of triples is polynomial. The comparison gives no general lower bound on search. At twenty groups we tested the recovered product computation on the old list only. A separate $49$-bit general affine print at each of two signs tested the universal entrance and a nonempty cover, alongside all $162$ old pin comparisons on the two four-site kernels.

## A single circuit need not have a small cover

Take even $`m\ge6`$, ports $`u_0,\ldots,u_{m-1}`$ and two poles $a,b$. For the first half write, for each successive even $j$, the four positions

```math
 a,\ u_j,\ t_j,\ u_{j+1}
```

and append $`a,r_1,r_2,r_3`$. Repeat for the second half with pole $b$, the **same** ports and fresh middle and tail variables. Read the whole list cyclically. At each position the variable at one triggers equality of its two neighbors except that every port triggers **inequality**. Thus each such twisted product touches a pole. Delete the two poles and take all lows zero. Every corner passes the agreement test. The positions alternate between poles or middle variables and the ports, with the same bipartition continued through the tails. Consecutive quadratic names are distinct around the cycle and all scopes are distinct, so the paired list is maximal.

The quadratic projection has just the all-ones dependence, since each gate joins consecutive quadratic names on a simple cycle. Its full sum is zero because each twisted port contributes its linear term twice. Hence the original columns are one circuit, of intersection dimension one on every nontrivial cut. The zero word works. All ports set to one also work with either common pole setting $z$, using $`1-z`$ on the middle variables and $z$ on all tail variables. Therefore **both** choices at every twisted gate can have true conjunctions on solutions. Neither can be preassigned zero.

Consider a single key used at two twisted gates. Choose one incident quadratic name at each gate. The difference of their signed representatives belongs to $Q$. Projecting onto quadratic terms shows that the difference is the sum of the products along the arc between these two names, or its complementary arc. This includes the empty arc for identical names. The two sums are equal. Their linear support consists of exactly the ports occurring oddly on the arc. The representatives use at most two ports together. The twisted positions around the cycle visit all $m$ ports in the same order twice. Thus for an arc containing $s$ twisted positions the number of odd ports is $`\min(s,2m-s)`$, which must be at most two. Each endpoint gate is immediately incident to its chosen name. In the cyclic list of twisted gates the two indices then differ by at most three in cyclic distance, since a name just before or after position $i$ has twist count $`i-1`$ or $i$ modulo $`2m`$. Relative to any one twisted gate using a key, at most seven twisted gates use that key. Hence

```math
 h\ \ge\ \left\lceil\frac{2m}{7}\right\rceil
```

for this cover test. The checker uses $`m=6,8,10,18,24,40`$, ending with $168$ gates. No preassigned class helped on these lists. Their simple word and small explicit deletion cost make this a boundary of the method. They give no obstruction to other width-one searches or to either class objective.
