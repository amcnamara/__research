# When all quadratic consequences miss the wrong address

December 17, 2026. BIAS, family 947, r1876. Working proof.

A [rank test](recovering-a-power-address-from-mixed-quadratic-equations.md) can see an obstruction which ordinary low-degree polynomial calculus misses. The earlier [pigeonhole controls](what-the-old-clauses-still-allow-at-every-measured-address.md) show the need to take this possibility seriously. Here we can change the old clauses, keep the unique old solution and the genuine pair, and oppose **all semantic reasoning on the quadratic equations obtained so far**. The semantic steps can be repeated in alternation with polynomial calculus. The degree threshold grows linearly in the number of variables of one free block.

This first result uses the existing printed letters. Adding a bit for every pair product would let the semantic test read the entire ternary formula. The result also distinguishes refutation and projection from other uses of the equations, for example a heuristic that guesses a word and tests it on the print.

## Why change the old block?

In the [two signed graph checks](../experiments/checking_the_old_clauses_under_every_proposed_power_address.py) there is one old activation. At a wrong proposal, with marker and outer guard zero, binary polynomial calculus at degree three gives zero activation. Indeed multiplication by the activation clamps every graph bit and filler to its known value. The three payload bits are fixed by the seven clauses on them, by summing the forbidden patterns for each wrong bit. The affine chain equations follow from the complete XOR and copy clauses. Multiply by the activation and propagate. A wrong aggregate gives zero activation. Thus the full eight-hole graph remains, including the released collision.

Write one column per pigeon, with its three edge bits in their hole rows and zeros elsewhere. All inner products between distinct columns vanish, since every shared entry product is a collision. Each squared norm is one by functionality and the positive pigeon triple, using Boolean squares. These derivations work in degree three. The Gram matrix is forced to be the identity of order nine, impossible for eight rows. No knowledge of the old word was used beyond values fixed by explicit small sets of clauses. This check assumes the incidence description is supplied. It illustrates what a new inference could extract. It need not be the matrix of polar columns of the given equations.

## A ternary contradiction with no quadratic lines

For all sufficiently large multiples $N$ of three there are unsatisfiable proper ternaries $P$ on $N$ positions with the following three properties.

1. Each variable occurs at most 21 times.
2. In the bipartite incidence graph there is no cycle of length at most 336.
3. Every set of $j$ clauses, $`1\le j\le\gamma N`$, has at least $`j/2`$ variables occurring exactly once in that set, for an absolute $`\gamma\gt 0`$.

Here is an existence proof. Draw 21 independent uniform partitions into triples using permutations, keeping the triple slots labelled. Put $`t=\lfloor 7j/4\rfloor`$. The chance some $j$ triples use at most $t$ vertices is at most

```math
 \binom{7N}{j}\binom Nt(t/N)^{3j}
 \ \le\ \big(C(j/N)^{1/4}\big)^j
```

for an absolute $C$. Within one round sampling without replacement only lowers the upper bound. Use the elementary binomial estimate and $`3j-t\ge5j/4`$. Choose $`\gamma`$ small so the geometric base is at most one half throughout. The sum tends to zero by first fixing a large finite prefix and bounding the remaining geometric tail. If the neighbourhood has size $v$, at least $`2v-3j`$ vertices are unique neighbours. This proves the boundary condition with probability tending to one.

For each fixed $`2\le l\le168`$, the expected number of incidence cycles of length $`2l`$ is bounded independently of $N$. There are at most $`(7N)^l N^l`$ choices of distinct slots and vertices in order. In each slot two specified vertices must occur. Exposing the slots in each partition costs at most $`6/(N-3l)^2`$ per slot, or gives probability zero. Thus one may delete a clause from each short cycle and still have at least $`6N`$ clauses. Boundary expansion for the surviving subsets is unchanged. Independent fair signs give expected satisfying count at most $`2^N(7/8)^{6N}\lt 1`$. Fix any unsatisfiable signing. This is an adversarial family, with no efficient sampling or hardness of recognition asserted.


### Freeing two coordinates

Choose any one or two distinct positions. Satisfy every clause incident with them **without assigning those positions**. For each incident clause choose one of its other variables and set it to satisfy that clause. If the two chosen positions have distance at most six in the incidence graph, take the unique short path between them and at incident clauses on it use the third variable, off the path. This includes a shared clause. At other incident clauses choose any variable outside the chosen positions.

These choices are distinct and no remaining clause contains two of them. Indeed a repeated choice would give a walk through two distinct incident clauses of length four between the chosen positions, or a short cycle back to the same one. Two choices in a remaining clause would likewise give a walk of length six. With distinct choices these walks in the second case are simple paths or cycles. A second short path creates a cycle of length at most twelve. The unique short path cannot be used since its first incident clause chooses off the path. In the case of just one chosen position only the short cycle is possible.

Thus all remaining clauses have length at least two. Of the unique neighbours of any remaining set, at most 42 have been assigned. For $`j\ge168`$ in the expansion range there are still at least $`j/4`$ unique neighbours. For smaller sets the remaining incidence graph is a forest whose clause degrees are at least two. Each nonempty component has at least two leaves, all on the variable side. This gives boundary expansion at least $`1/84`$ up to $`u=\lfloor\gamma N\rfloor`$ in all cases.

Apply [Mikša and Nordström, Definition 3.17 and Theorem 3.18](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=18) with single clauses, single variables, no exceptional clauses and overlap one. For their polynomial calculus edge game, Satisfier sets the distinguished occurrence to satisfy its clause before the adversary acts. This works even for the residual binary clauses. It gives no refutation over any field through

```math
                       3\le d\le u/168 .                         \qquad (1)
```

This holds for $P$ itself and for the common residual after **any** of the four settings of the freed pair. In fact the residual is the same on all four. Dropping variables unused by it has no effect, since they can be set arbitrarily in a proof.

Now take any line of multilinear degree at most two derived from $P$ at cap $d$. Its alternating sum on the four restrictions gives its mixed coefficient on the chosen pair. The derivations restrict by constants without increasing the cap. A nonzero coefficient would therefore refute the common residual. All mixed coefficients vanish. The same argument with one freed position removes the linear part. The remaining constant is zero by (1). Thus **every such line is identically zero on the entire Boolean cube**. This is stronger than nonrefutation. It also applies to formal conclusions of degree at most two in a sufficiently small proof using [signed cubes](what-a-sparse-clause-proof-can-learn-about-an-odd-power-address.md#distinct-products). Four literal restrictions and a sum cost at most four copies of its support. Complementary letters in the final quadratic can be expanded by the linear axioms at polynomial cost. The size bound on every residual is exponential in $N$ by (1) and [Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8).

## The signed old instance

Use the [interleaving and span event](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance) with

```math
 n=\lfloor m/k^3\rfloor,\quad m=2^k,\quad W=26k(s+2)+k^2,\quad
 B=N=3\left\lfloor(n/(128W))^{1/3}/3\right\rfloor.
```

In each block replace the graph by a copy of $P$. Let $a$ denote activation. For each old disjunction $`l_1\lor l_2\lor l_3`$ in this copy add a separate bit $z$ and use

```math
              (a\lor l_1\lor z),\qquad
              (\neg z\lor l_2\lor l_3).
```

Require all other block variables, including these split bits and the fillers, to be zero when activated. Use both paddings on a separate ordinary site within the block for binary clauses. There are at most $`8N+1`$ ordinary sites per block including activation. As before include an arbitrary proper unique payload on at most $`BN`$ positions, a slot for each ordinary or payload position with a following run of $W$ fillers per block, and a final set of runs. This fits for all large sizes. The remaining space can extend a filler run. Every block is uniquely forced to the activated point since activation zero implies $P$.

On the span event the whole print with zero guard at any proposed address has the same [literal substitution](what-a-sparse-clause-proof-can-learn-about-an-odd-power-address.md#the-price-on-the-actual-print) through one untouched block. Set its activation to zero and $`z=\neg l_1`$ in each split. This leaves exactly $P$. All split bits, filler bits, gate names and array letters then pull back to constants or literals in the free block or retained part. The probability of any span failure is at most $`m2^{-k^2}`$. The input has two genuine words at its actual address, with the standard late conditions. The wrong addresses have no true words.


### Stronger ordinary degree range from existing work

The support reduction in [Mikša and Nordström, Definitions 4.22 and 4.26](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=27) already gives the absence of quadratic lines for these original unshortened blocks, with a better constant. This use of their proof was pointed out in r1875 after the four-corner check. Use each clause and variable separately, no exceptional equations, and overlap one. Every set through $u$ is satisfiable by peeling a unique occurrence, and the ordinary boundary is respectful since setting its variable can satisfy the unique clause. The boundary has at least three variables even at small sizes. This follows from expansion for six clauses or more and from the forest count with degrees three below six. Therefore no nonempty set of at most $u$ clauses has boundary inside the positions of a quadratic monomial. Its support in their definition is empty, and their reduction operator fixes it.

The construction for [Theorem 4.11](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=23) with expansion one half applies through $`d\le u/4`$ once $`u\ge12`$. By the [induction in Lemma 4.20](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=26), that same operator sends every ordinary derivable line to zero. Hence all quadratic lines vanish in this larger range. The rest of the semantic projection below uses just this conclusion and nonrefutation. The four-corner argument gives the separately checked statements on actual restrictions and sparse proofs at (1). Neither version requires a new underlying degree lower bound.


## Repeated quadratic reasoning

Use multilinear polynomial calculus at (1), or in the larger unshortened range just described. Additionally allow this rule, even with no time limit. From any set of available lines each of multilinear degree at most two, add any line that vanishes at all Boolean zeros of these premises. One may allow even higher degrees than $d$ for these conclusions and for linear combinations, keeping the usual room requirement on every multiplication. For example the rule can extract the entire Boolean truth set of the current quadratics before drawing a conclusion.

First take the old payload and all remaining blocks at their true values. Inductively the pullback of every available line is an ordinary line at cap $d$ on $P$. The given axioms, linear and multiplicative steps use the literal substitution. Every premise of the extra rule pulls back to a quadratic or less. By the four restrictions it vanishes at every Boolean assignment of the free block. Thus the conclusion also pulls back to the zero function, which is zero as a multilinear polynomial. This proves the induction. No refutation at a false proposal is possible this way.

In particular if a matrix of affine forms $J$ has $`J^\top L J`$ forced constant by such equations, the same identity holds at **every** point of this cube. No linear combination of these forced constant matrices, or the sum of their column and row spaces, can exceed the available image of $`J^\top`$ there. Reasoning with that rank and feeding the resulting equations back does not remove the cube. This argument only uses the soundness of the deduction from the quadratic equations.

### Keeping arbitrary old trials

The stronger statement is projection of **every** line on retained variables, under the same old pin and trial convention as [equation (3) of the sparse proof](what-a-sparse-clause-proof-can-learn-about-an-odd-power-address.md#the-price-on-the-actual-print). Keep the ordinary sites outside one untouched block and the payload as the second set of variables. Its system consists of the corresponding old equations, after substituting the pins and setting all still free fillers of those other blocks to zero. This last substitution merely discards their conditional pins, so all its remaining initial lines occur among the old trial equations. Give this system the same semantic rule. Its trials might already refute it.

Let $U$ be the ordinary line space of $P$ at cap $d$, and $V$ the enlarged line space on the retained side. For every joint proof line after substitution, written $`f(x,y)`$, maintain

```math
 (p\otimes q) f = 0\qquad
          \text{whenever } p(U)=q(V)=0 .                      \qquad (2)
```

Here the variables $x$ range over Boolean assignments to the free block, $y$ over assignments on the retained side, and $`p,q`$ are field-linear functionals on the respective function spaces. The [mixed proof argument](what-the-old-clauses-still-allow-at-every-measured-address.md#removing-a-factor-from-a-mixed-proof) gives (2) on the initial lines and preserves it through ordinary operations. To see this directly for a multiplication on the free block, contract the parent against $q$. This is a member of $U$ by duality, with degree at most $`d-1`$ by the multiplication budget. Its product is in $U$ and hence killed by every $p$. The retained case is symmetric.

For a quadratic premise $f$, the same contraction against $q$ is in $U$ and has degree at most two in $x$. Therefore **it vanishes everywhere**. Equivalently, for every fixed $x$ the function $`f(x,\cdot)`$ lies in $V$ and has degree at most two there. Take the semantic step for this fixed $x$ on the retained system. The resulting conclusion on that slice lies in $V$ as well. This works independently on every slice and proves (2). Finally $`1\notin U`$. A functional killing $U$ can detect the constant one. Thus every retained-only line is already in $V$. The converse from the old trial is immediate by using those clauses in the print.

As a consequence an adaptive score of magnitude at most one using the proposal only for these projection queries has [absolute signed gap](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) at most $`2m2^{-k^2}`$. Couple the coins and use (2) on the same good event for all proposals and trials. Even unbounded reasoning on the extracted equations leaves this comparison unchanged. If the score uses the proposed address directly elsewhere, only the contribution from adding the measurement constraints to these queries is controlled. The theorem neither equates the full matrices of inhomogeneous rows nor excludes unrestricted public computation on the clauses.


## Verification and boundary

[QuadraticFreeRestriction.lean](../lean/QuadraticFreeRestriction.lean) at `4e555fbfa` proves `quadraticZero` from the unrefuted corner spaces, including singletons, and `persist`, `noRefutation` and `vanishes` for the one-factor semantic rule. [TwoFactorQuadraticInference.lean](../lean/TwoFactorQuadraticInference.lean) at `1ac1957d6` proves `each`, `joint` and `remove` for the mixed rule. Compile [OldAddressProjection.lean](../lean/OldAddressProjection.lean) and the corner module into the import path first. Lean 4.19 with `-t0 -DwarningAsError=true` reported only `propext`, `Classical.choice` and `Quot.sound`. These checks are conditional on the supplied spaces, degree conditions and substitutions. The graph construction and application of the expansion theorem are the mathematical arguments above.

[The signed check](../experiments/testing_all_quadratic_consequences_at_the_wrong_power_address.py) at `123b4d283` first checks the original graph test. All 81 Gram entries are forced at the unrefuted cubic cap on the eight-hole residual. The replacement at small size uses the [six-bit contradiction](../experiments/testing_unequal_private_dimensions_on_two_signed_words.py) with one forbidden pattern per triple. Its twenty distinct cubic leading terms give no nonzero quadratic consequence at cap three. The binary graded quotient has dimensions $`(1,6,15,0)`$. A quartic test refutes. Thus the degree qualification matters even at six bits.

With `--full` the substitution was checked on both actual words and the two endpoints at each of 32 proposals. Each print has 1,236,892 names and 5,118,582 proper signed clauses. Seeds 37 and 38 give outer guards −440882 and −23740 and true addresses 0 and 12. Every proposed pair left exactly the twenty inner ternaries at both signs. The reduced run columns were paired deliberately. The existence and probability estimates for larger independent runs are separate.

One can add a fresh bit for each product of two original sites. Then a false triple with bit indicators $`u,v,w`$ gives $`z=uv`$ and $`zw=0`$, both quadratic in the enlarged names. Full semantic inference from quadratics in **that** representation could decide the original problem directly. In particular the result does not settle whether a more specific rank inference in those coordinates could give the required score.
