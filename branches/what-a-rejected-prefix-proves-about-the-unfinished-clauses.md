# What a rejected prefix proves about the unfinished clauses

December 16, 2026 · FIND · family 947 · r1870

**The two linear passes can miss the only word over every field at once.** On a connected family of proper triples with a unique solution, even their full saturation and polynomially many trials of the ordered basis can lose that solution. The consequence is an unsafe third command on the signed path. An alternative [using the printed clauses directly](which-partial-assignments-can-be-merged-on-the-signed-path.md) recovers the word on this family. FIND remains open.

## Which rejection is being measured

Use the [products of unfinished clause indicators](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#what-the-linear-calculation-keeps) of degrees through $d$, with $`d\ge 1`$. The raw clauses have width at most $W$ and are nonempty. Fix the order, and consider a proposed prefix of arbitrary length. Count a rejection if the membership test fails at any step of the prefix, or at its final cut in the backward space. Discarding a dependent vector from a list is a different operation.

**Degree bound.** Every such rejection gives a polynomial calculus derivation of one after substituting the proposed prefix into the formula. The degree is at most

```math
Wd+1.
```

This works for any field and any finite number of saturation rounds, including the number for stabilization. It also works for no saturation. The degree is measured on raw primary variables. There is no bound claimed here on the degree of reasoning with all auxiliary variables of the much larger physical inventory.

I use [Mikša and Nordström, JACM 2024, section 2.2](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8), with multilinearization at each step. Work in the function algebra on assignments to the remaining variables. Products of at most $j$ literals span exactly the functions with multilinear degree at most $j$. Constants are allowed as factors. Expand literals for one inclusion and take monomials for the other, using uniqueness by evaluation on subsets. Each clause axiom is the product of its false literal indicators. Complementing the convention for true and false preserves the bound. In particular multiplication by a complemented variable is one variable multiplication and subtraction.

## The simulation

Let $E$ be the subspace of lines obtainable through the displayed degree, $L$ the space of all functions through degree $Wd$, and $M$ the space through $`W(d-1)+1`$. Let $`p_i(A)`$ be the product for index set $A$ at cut $i$, now a function of the remaining bits under the fixed substitution. Even a wrong prefix uses the **original** positions, closure checks and diagonal maps. In particular $`p_0(A)=1`$. Write $`\ell_b`$ for the indicator of the next choice $b$.

For any linear functional $f$ killing $E$, put $`f(p_i)=(f(p_i(A)))_A`$. The induction says these vectors belong to the forward space and the backward space at the cut. At a split the corresponding member on branch $b$ is

```math
f(\ell_b p_i).
```

The important point is that multiplication by a literal need only preserve derivability on **smaller** lines. For a multiplier $c$ and subspace $T$ such that $`c(E\cap T)\subseteq E`$, the functional $`x\mapsto f(cx)`$ vanishes on $`E\cap T`$. The annihilator of an intersection of two subspaces is the sum of their annihilators. Thus there is a $g$ killing $E$ with $`g(x)=f(cx)`$ on all of $T$. This is a local extension and can change with the multiplier.

* Use $`c=\ell_b`$ and $`T=L`$. This puts the proposed branch vector in the forward space at the parent, by the induction hypothesis. The next vector under the diagonal update is $`f(\ell_b p_{i+1})`$, by the literal test. It belongs to the next backward space if that space is required, by the same extension on $L$.
* In a coordinate selected by the expiration test, a clause ends and its last literal is false on choice $b$. Its current factor times $`\ell_b`$ is exactly its full violation indicator. Starting from that axiom we may multiply by the other at most $`W(d-1)`$ elementary factors. Thus the branch vector vanishes on this coordinate. This holds even if another clause in the product would be paid on that same step.
* For saturation take $c$ to be the current unpaid indicator of clause $j$, a product of at most $W$ literals. Now take $`T=M`$, since multiplying lines of that degree by those literals one at a time stays within the cap. The contracted branch vector, on indices of size below $d$, is the projection of $`g(\ell_b p_i)`$. Indeed each $`\ell_b p_i(A)`$ there belongs to $M$, and adjoining an existing index has no effect by idempotence. Induct on the rounds simultaneously for every $f$ killing $E$. This gives membership even after the last round.

For the forward direction omit the next backward test and sum the two updated vectors. For the backward direction start at the last forward space and sum the two branch vectors before updating. Both sums use $`\ell_0+\ell_1=1`$. Initially the vectors are constant. If $`1\notin E`$, choose $f$ killing $E$ with $`f(1)=1`$. On the prescribed prefix the chosen indicator is one, and these are the actual evaluation vectors. Hence the prefix passes.

[`Unfinished.Ceiling.ceiling`](../lean/PricingAnUnfinishedClauseSplit.lean) checks both passes, the local extensions, all saturation rounds and this last implication. [`Unfinished.Ceiling.price`](../lean/BoundingTheDegreeOfAnUnfinishedSplit.lean) supplies the degree filtration and individual inference steps. Its excess index $r$ is $`d-1`$. The remaining handwritten interpretation of `ListProducts` is exactly the coordinate facts above. Each product uses at most $Wd$ literals, each low product at most $`W(d-1)`$, each contraction inserts one unpaid factor, and each expiration factors through one full axiom. Lean does not assume a rejecting prefix already has a refutation. The polynomial calculus lower bound and the following construction are separate.


## A live source hiding an impossible branch

Take $N$ holes and $`N+1`$ pigeons. On the first $N$ pigeons use the identity and two other matchings, all disjoint in edges. Give the extra pigeon neighbours $`0,1,2`$. Use one bit per edge. The graph formula $P$ requires one incident choice at each pigeon, and forbids each pair of choices at a pigeon or a hole. It is impossible. Taking every identity and sending the extra pigeon to zero violates just the collision $C$ in hole zero between the identity and the extra edge. Write $e$ for this assignment.

Use graphs where every $`j\le s=\lfloor\gamma N\rfloor`$ pigeons have at least $`19j/10`$ neighbours, for a small absolute $`\gamma\gt0`$. This can be done at all sufficiently large sizes. Before relabelling, take three independent uniform matchings and a uniform independent ordered triple of distinct neighbours for the extra pigeon. With $`a=\lfloor19j/10\rfloor`$, a union bound for too few neighbours costs at most

```math
\binom{N+1}j\binom Na(a/N)^{3j}
\le \left(C_0(j/N)^{1/10}\right)^j
```

for an absolute $`C_0`$, using the usual binomial bound. The sum is $`o(1)`$ by splitting at $`\sqrt N`$ and choosing $\gamma$ small. Avoiding repeated matching edges costs only a constant in probability. Given $`b=1,2`$ disjoint earlier matchings, the sum of probabilities for $l$ specified forbidden coincidences in the next matching tends to $`b^l/l!`$ at each fixed $l$. There are $`(bN)^l+O_l(N^{l-1})`$ ordered choices in distinct rows and columns, each realized with probability $`1/(N)_l`$ for the falling factorial. Inclusion-exclusion truncated at a sufficiently large fixed odd order gives a positive lower bound. Relabel to get the stated form.

At least $`4j/5`$ of the neighbours are unique, by counting the $3j$ edges. I grant the graph functional pigeonhole lower bound of [Mikša and Nordström, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38), also [v1, Theorem 4.9](https://arxiv.org/pdf/1505.01358v1#page=20). The clauses are (3.7a)–(3.7c) in the journal version. Left degree three gives required degree strictly greater than $`2s/15`$ over each field. It was important to keep the functionality axioms in this comparison. The same source treats different axioms for requiring every hole occupied.

Make a **uniquely satisfiable** input as follows. Take $`2r`$ marked variables $`x_i`$, another $`2r`$ variables $`y_i`$, and hidden independent sign bits $`a_i,b_i`$. Here $r$ can be $N$. Give each mark and each graph variable its own activation variable, all on one directed cycle with implications $`z_i\Rightarrow z_{i+1}`$. Use $P$ with $C$ replaced by $`C\lor z_0`$. At the activation for a mark require, conditionally on activation,

```math
y_i=b_i,\qquad x_i\oplus y_i=a_i.
```

Use the gated unit and both gated forbidden pairs. At the activation for a graph variable require its value in $e$, again conditionally. Some activation must be on by impossibility of $P$, so every activation is on. All bits are now uniquely determined.

Turn each binary row into a triple by adjoining a positive private bit from a fresh group of four. Require even parity on each of the four triples in that group, printing the four forbidden assignments for each. The four equations force all zeros by subtraction and then any one equation. This gives connected, bounded occurrence, proper triples with each sign present at each variable. The activation cycle connects the entire construction, including potentially disconnected parts of the original graph. The private padding prevents direct shortening of a binary by resolving two opposite paddings. The two gated parity rows per mark differ on both sites. In fact no two clauses differ by flipping just one literal.

After **any** assignment confined to the marks and their $y$ variables, set the activations and padding to zero and fill the other unassigned marks and $y$ variables arbitrarily. Exactly $P$ remains. A refutation after the proposed prefix restricts to one for $P$ within the same degree, since each variable becomes a constant or a variable. By the simulation every prefix of this kind passes if

```math
3d+1\le 2s/15.
```

This holds simultaneously for all fields and for both directions of the passes. In particular one can be far from the unique solution without causing a single rejection.


## Losing every join

Order the variables with $r$ marks first and $r$ last. At each end use a fixed lexical preference per site. On the first block every evaluation coordinate has degree at most $d$ in the assigned bits, since no clause meets two marks. Conversely the coordinates span all such functions. Each mark has an individual unpaid indicator depending on just that bit, and products of different such indicators occur. Complementing to count deviations from the preferred word preserves this span.

The ordered basis therefore retains exactly the prefixes with at most $d$ deviations. Indeed a product on the deviating sites detects the given prefix against every earlier prefix, since none contains the entire deviation set. For a larger set, vary $`d+1`$ deviating sites. The alternating sum over this cube vanishes in every coordinate, expressing the vector by earlier ones over **any** field. This remains true under incremental generation. Every assignment passes within the block. If an earlier parent was lost, express it by retained earlier parents and apply the same linear child map. The resulting children are earlier still, and those dropped on insertion lie in the span of previous retained children. Thus the full lexical argument applies at each level.

Sign the marks to differ from the preferences more than $d$ times on each end. At every join one of the two sides has already processed a whole end block. It has lost the necessary prefix, hence the reader finds no word. The rule taking just the first passing choice also misses. The same loss holds for a polynomial menu of orders with those end blocks, each of linear size, chosen independently of the signs, even if the blocks differ between orders. The cap can be a sufficiently small positive linear function of $N$. This is a lower bound on this method of retaining actual words, including all cross joins between retained opposite lists for the same cuts.

Here is the precise allowance for choosing preferences. Permit at most one fixed initial signed packet bit per preferred value, with any unary function, including constants. The choice of positions may use the entire sign-independent template and all incidences. Keep supports and tuple order fixed in the printer. In the parity rows list the first bit in order and take the uniquely forbidden mate at that bit. Thus each raw literal position depends on at most one switch, with fixed identity. The [initial packet argument](reading-unknown-wires-in-a-minimum-number-of-prohibitions.md) applies exactly. Each packed membership bit, matrix row and its signed evaluation uses at most one switch. In the serialized clause body the two force quartets trading charges have fixed total length, so even an absolute bit address sees only one switch.

For any $l$ selected marks the parity of their correct bits uses $2l$ independent switches. The preferences for those marks can cancel at most $l$. Thus every nonempty parity of the deviation vector is balanced. The vector is uniform by binary row rank, including when several preferences use the same address. The probability of at most $d$ deviations on a block of $b$ marks is

```math
2^{-b}\sum_{j=0}^d\binom bj .
```

For $`d\le b/4`$ this decays exponentially, by weighting the binomial sum at $`1/3`$. A union bound suffices. Requiring the first two **named** variables to be marks of true values $`1,0`$ costs a factor of four. With those values, defaulting to zero labels after the failure makes the third prohibition the first unsafe one on the [actual path](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#from-a-signed-packet-to-the-next-reply). The two initial commands leave solutions. They force the buffer at $`D+1`$ to be one, so banning $`(0,1)`$ on $`(1,D+1)`$ kills all of them. The reader may try the whole menu before defaulting. This comparison limits its preferences and order choice, even though each trial uses the full list of decoded clauses for its linear tests.

## Removing the end block condition for preset orders

There is a second trade. Allow all preset orders, even a polynomial list of unrelated permutations. Fix the exponent of the list size and a constant cap. The width in this version is a constant chosen **after** the exponent, and orders must now be independent of the variable roles as well as of the signs.

Replace every graph bit and each activation by the parity of a private block of $h$ bits, $`h\ge2`$. Expand each falsifying pattern to its full list of forbidden tuples, keeping the marks and $y$ sites single. Omit the padding. On an active block also force all extra bits of the next activation block to zero. At a graph control use conditional units for the individual graph shares with the old value in the first and zeros in the others. This implements the same active graph requirement. Each clause has width at most $3h$, and the solution remains unique. For each gated unit indexed by a sign, keep the triggering share patterns in fixed order. The same unary packet argument applies.

If a proposed prefix contains no whole activation or graph block, **every** assignment to it still passes at $`3hd+1\le 2s/15`$. Set the activation parities to zero. In every graph block keep one unassigned share, with a possible complement, for the original graph bit. Set the other remaining shares to zero. The complement absorbs the already assigned parity. For each original graph row exactly one lifted clause survives, with its original graph literals under this substitution. The changed collision similarly survives at the now fixed zero activation pattern. All conditional requirements are paid. A proof under the partial assignment would again give a proof of $P$ in the same degree. In the multiplication rule a complemented variable costs one multiplication and subtraction.

Take $`r=N`$ and write $n$ for the resulting number of variables, linear in $N$ for fixed $h$. Give the first two names to marks. Permute all the other names uniformly, before choosing the signs. On the first or last $`q=\lceil\log^2 n\rceil`$ sites of any preset order, the probability of completing any protected block is at most

```math
O\!\left(n(q/(n-2))^h\right).
```

If the list has size at most $`n^c`$, take $`h\gt c+2`$. With probability tending to one every tested block at either end also contains $`\Omega_h(q)`$ marks. Indeed even conditional on all earlier draws in that block, each draw outside the two reserved names has probability bounded below by a positive constant of being a mark. Dominate a binomial from below using independent uniforms at the draws. The lower tail below half its mean is exponentially small in $q$, by applying Markov to $`2^{-X}`$ for the count $X$. These estimates survive the union bound over the list.

On each such end block, each coordinate has degree at most $3hd$ in the assigned bits. The alternating cube and linear child argument now exclude every prefix with **more** than $3hd$ deviations. No converse spanning statement is needed. Even if the first two marked values are prescribed as above, the correct prefix differs at more than $3hd$ marks on both ends in every order for some choice of signs, by the same uniformity and tail estimate. Again all joins fail, in all fields.

The two bounds leave open orders selected adaptively from signed data, general use of the subspaces to guide insertion, and other ways of combining partial words. The change from [the odd field argument](what-an-odd-field-can-see-before-choosing-a-parity-prefix.md) is the simultaneous obstruction including characteristic two. This proof places a stronger restriction on basis choice.


## Verification

The [generator and restriction check](../experiments/testing_the_active_choice_against_a_hidden_pigeon_collision.py) compare clause multisets, preserving multiplicities. On each of five graphs they test 80 assignments fixing all marks and $y$ variables and all but one share per protected block. They also check the active assignment, incidence connectivity, widths, and in the proper triple case the absence of duplicates and single-literal flips. Asymptotic expansion is a separate existence argument. The [earlier 45-clause loss](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#a-loss-in-the-signed-history) ran the actual two passes in both fields. The growing comparison here uses the proof, without allocating those large arrays.

Run `python3 -B experiments/testing_the_active_choice_against_a_hidden_pigeon_collision.py`. With the pinned Mathlib path in `LEAN_PATH` and a fresh directory `LIB`, use Lean 4.19 in the following order from the sibling math checkout.

```sh
export LEAN_PATH="$LIB:$LEAN_PATH"
for f in PricingAnUnfinishedClauseSplit BoundingTheDegreeOfAnUnfinishedSplit
do
  lean -t 0 -DwarningAsError=true --root="$REPO/lean" -o "$LIB/$f.olean" "$REPO/lean/$f.lean"
done
```

All six printed declarations use `propext`, `Classical.choice` and `Quot.sound`. The scope is the simulation under the stated coordinate interpretation. The procedure still needs a reader preserving a word in the signed history for arbitrary live inputs.
