# Consistent laws on three visible demand blocks

**Three whole blocks suffice for the wrong switched pigeonhole pin with up to six incidences per hole.** This includes growing cases with linear polynomial calculus degree. Two blocks always pass. The proof uses genuine marginal distributions, with no common candidate supplied. It only needs the public signed activation input.

For arbitrary inputs, the number of blocks touched across one observation matters. With a budget of $m$ blocks, the corresponding hierarchy lies between levels $`3m-6`$ and $`3m`$ of ordinary Boolean local consistency for $`m\ge6`$. This comparison explains both a strength and a failure. The LP can test a constant level in polynomial time. Some false extensions with an honest opposite bit pass through a linear number of touched blocks in the number of original variables.

## Exactly what the LP receives

Use the [signed coordinates](reading-one-forced-bit-through-private-demand-blocks.md#public-data-clock-and-comparison) with a query trial and possibly earlier pins. Fix the [parsimonious affine layout](one-affine-cover-or-four-homogeneous-covers.md) with its production private support guarantee. Here one old entry $w$ is the combined residue modulo fifteen. The public formulas for all the domain entries, all eight signs of every triple, and all control entries are known. The signed source assignment is unknown.

A physical view touches at most $m$ distinct blocks. It sees up to $k$ whole blocks and up to $t$ arbitrary positions in **each** other touched block, where $`1\le k\le m`$ and $`1\le t\le\lfloor\sqrt Q/64\rfloor`$. Take a normalized nonnegative distribution on each view. Every atom of positive weight must be nonvanishing at every reported position, and must be the projection of a solution of the two affine systems. Unseen positions in the solution may vanish. Require equality of the marginals on every overlap. There is no assumption of a single distribution on global solutions.

Use a smaller equivalent program $`D_{k,m}`$. Put a normalized nonnegative law on old nonzero residues on each set of at most $m$ blocks. Require consistency under removing one block. Every positive tuple restricted to any at most $k$ of its blocks must extend to an old affine word, again allowing holes elsewhere. This last condition uses only two ordinary linear solves per restriction. Equivalently impose it on all tables of size at most $k$. Nonnegativity and overlap carry it to the rest.

**Equivalence.** In each block choose one public data-sector position. On a nonvanishing complete local solution the private messages and reserve digits vanish and both anchors are one. That position therefore gives the old pair literally. Use those positions on any at most $m$ blocks to get the old laws. On any at most $k$ the same positions are jointly visible in the whole-block law. The marginal equalities give precisely the claimed extension condition. Conversely draw a local old tuple, replace each entry by its canonical nonvanishing local word and restrict to the requested view. These deterministic replacements commute with marginalization. A solution extending the whole blocks can fit the remaining probes independently by the [private support argument](reading-one-forced-bit-through-private-demand-blocks.md#what-a-local-projection-can-demand). Thus every support requirement holds. In particular a view with no whole blocks can still transmit information by agreement with views that include them.

For fixed $m$ use at most

```math
 \sum_{j=0}^{m}14^j\binom dj
```

probabilities, with a set of deletion equalities polynomial in their number, constant-sized coefficients and the input charged separately. Exact rational LP feasibility is polynomial in this description. This is a way of **finding** laws when they exist. It needs no initial distribution. Sparse row generation or reading and checking the supplied canonical matrix pair costs extra as in the [first-bit test](reading-one-forced-bit-through-private-demand-blocks.md). For $`m=d`$ the pure readout view already contains the entire old assignment table. With $`k=3`$ feasibility then means SAT by the previous moving test. Its explicit table is exponentially large. For $`k\le2`$ even $`m=d`$ admits the earlier deterministic pair candidate on every trial.

### Comparisons

The [level-nine result](one-real-relaxation-on-the-fixed-prime-clauses.md) is for Boolean names in the fixed prime printer. Grant it in full. The present variables are whole-block readings of an ordered affine pair. The [moving charge](a-moving-charge-survives-every-numbered-cubic-layout.md) already supplies the idea of moving a defect outside a set of probed variables.

Search terms included Sherali–Adams interpretations, tuple encodings, local distributions, Tseitin on expanding graphs and Lasserre gaps for XOR. [Thapper and Živný, SIAM Journal on Computing preprint, Definition 3.2 and Theorem 5.5](https://www.cs.ox.ac.uk/standa.zivny/publications/tz17sicomp-preprint.pdf#page=20) preserve bounded valued relational width under interpretations. They do not give these explicit two level indices. [Schoenebeck, Theorem 12](https://schoeneb.people.si.umich.edu/papers/LasserreNew.pdf#page=8) gives high-level feasibility for random instances of XOR-implied predicates. It does not control the signed data readout or both trials of one switched circuit. We therefore check the latter on a constructed family. Later proof-lifting comparisons found no exact matching observation model. Priority remains open.

## Three directions already give a real inequality

Use $`D_{3,3}`$. From the pair tests, each variable pivot determines a Boolean bit. Indeed the thirteen domain coordinates are shifts of that pivot, each required nonzero. Every forbidden pivot value has probability zero. Similarly each pin fixes its pivot. We may use any signed or translated version of these labels. Opposite signed clauses differ by negation and a known shift. Replacing a label by one of its aliases gives the same marginal with any other single label by joint observation of the three.

For any three literal values $`x,y,z`$ on different variables, subtract the known affine offsets in the corresponding direction labels so that the ideal forms would be

```math
 A=x+y+z,\quad B=x-y-z,\quad C=-x+y-z,\quad D=-x-y+z.
```

The following argument does not assume a joint law on these seven labels. In the joint law on $`A,B,C`$, form the three quantities

```math
 \hat x=(A+B)/2,\qquad
 \hat y=(A+C)/2,\qquad
 \hat z=-(B+C)/2 \pmod {15}.
```

Each is Boolean with the correct unary distribution by the corresponding two-label marginal and the triple containing the actual variable. The reconstructed triple has exactly the observed three forms, since two is a unit. The same argument applies to any three of the four directions. If the literal clause is active then $A$ cannot be zero. Taking ordinary expectations of the reconstructed sum gives

```math
 \Pr[x=1]+\Pr[y=1]+\Pr[z=1]\ge1.
```

Direct support deletion on the pivot triple can still permit all eight assignments. The proof needs the **probability equalities** on overlaps.

### Pads and pairs

Normalize a pad triple so only $`000`$ is allowed. Each pair of opposite Boolean assignments is distinguished by the extreme values of one of the four forms. In the law of $`B,C,D`$, the six nonconstant assignments fail one of these three forms. Hence these three labels agree, all zero or all minus one. In the latter case the pair $`C,D`$ forces $`x=1`$. In the triple $`A,B,C`$, if $`B=C=-1`$, we have $`\hat z=1`$ and $`\hat x=\hat y`$. The all-one choice fails $A$, so $`\hat x=0`$. This gives opposite deterministic readings of $x$ at the same event. Indeed the $`C,x`$ law comes from $`C,D,x`$, the $`B,x`$ law from $`A,B,x`$, and $`B,C,x`$ identifies the two. The minus-one event has zero probability. The pad bits are all zero.

A padded exclusion of $`x=y=1`$ with third bit zero gives the same pair conflict on the actual two pivots. Use the directions $`A=x+y-z,\ B=x-y+z,\ C=-x+y+z`$ with the pad $`z=0`$. The active opposite of $A$ forbids $`A=2`$. Reconstruction gives only $`00,01,10`$ and $`B=-C`$. The label $B$ identifies both bits, with value $`1,-1,0`$ respectively indicating the first bit, the second bit or neither. The law of $`A,B,x`$ transfers the first reading. The laws of $`A,C,y`$ and $`B,C,y`$ transfer the second. These deterministic readings force the pair conflict by the triple $`B,x,y`$.

Group the incidences at any hole in pairs with at most one singleton. Represent each pair by its difference label and any singleton by itself. Two such labels cannot simultaneously indicate occupancy. For any two underlying bits, first use the triple consisting of their pivots and one reader to transfer their incompatibility to that reader event versus the other bit. Then use the triple of both readers and the other bit. For at most six incidences there are at most three readers. Their joint table therefore gives total expected occupancy at most one. This step does not require a six-way law of pivots.

### Both trials on a hard family

Use [the switched source](reading-one-forced-bit-through-private-demand-blocks.md#one-direct-signed-decision), with common signed example `0593c8b11`. At $`s=1`$, the two clause inequalities for a pigeon give

```math
 \mathbb E[a+y]\ge1,\qquad
 \mathbb E[b+c]\ge\mathbb E[y].
```

Summing gives at least $`h+1`$ units, whereas all hole tables together give at most $h$. At $`s=0`$ a genuine word supplies a point mass at every scope. The padded implications force every helper and edge to zero by the same real inequalities. Each bit, including after signed reorientation, can be read from the unary laws. Thus two uniform polynomial LP trials suffice for the first bit and on this family a single surviving LP gives the entire source word, which can be checked directly. The twelve edge control needs exactly three fully inspected blocks per test. On arbitrary inputs an infeasible trial is safe to discard. Two feasible trials give no forced-bit guarantee.

For growing examples take three independent uniform perfect matchings on two sets of size $h$ and one extra pigeon with three uniformly distinct neighbors. With probability bounded below the first three matchings are edge disjoint. To see this, avoiding an already used regular board of degree one or two has probability tending to the exponential of minus its degree. For fixed $j$ the number of ordered nonattacking $j$-tuples of forbidden cells on a board of degree $a$ is $`(ah)^j+O_j(h^{j-1})`$ by excluding collisions. Divide by the falling factorial of $h$ and by $`j!`$, then take arbitrarily long fixed Bonferroni bounds.

A set of $s$ pigeons landing inside $u$ holes has probability at most $`(u/h)^{3s}`$. With $`u=\lfloor7s/4\rfloor`$ the union bound is

```math
 \binom {h+1}s\binom hu (u/h)^{3s}
 \le \left(C(s/h)^{1/4}\right)^s.
```

Summing up to a sufficiently small constant times $h$ gives a vanishing probability by geometric domination. Hence some simple examples have left degree three, right degree at most four, and more than $`s/2`$ unique neighbors for every such set by counting its $`3s`$ incidences. This meets the earlier linear-degree hypothesis on the wrong source. The LP proof uses free access to real marginal equalities in a different system.

## Three Boolean events per block, with two spare blocks

Let $`L_r`$ mean consistent normalized local distributions on every set of at most $r$ unpinned Boolean variables. Substitute the public pins first. Forbid positive mass on each violated active clause within the table. Interpret levels above the dimension as the entire set. On any trial with at least one pin, for $`m\ge6`$ and $`3\le k\le m`$ the following are implications of feasibility.

```math
 L_{3m}\quad\Longrightarrow\quad D_{k,m}
       \quad\Longrightarrow\quad L_{3m-6}.
```

For the first map, every old label uses at most three variables. Take the joint law on the union of the inputs to at most $m$ labels and evaluate them. Each tuple is nonvanishing and extends affinely on that subset by assigning the unexamined variables arbitrarily. The maps commute with restriction.

For the other map, first note that in a law containing a signed clause label and its three pivot variables, the label has the exact affine value. Indeed start with a positive atom on these four labels. It extends to one further label by consistency. Take a single sign flip. The three-label affine comparison with the flipped variable fixes the new error equal to the old one. Forget the previous label and repeat with the same three pivot values. To compare with the starting label after reaching its opposite, keep the starting label throughout as well. At most six labels have been used at once. The opposite pair negates the error, so it vanishes. Each support statement on fewer labels is obtained by marginalization.

For each assignment to a nonempty set of at most three unpinned variables choose **one event on one old label**.

* For a singleton use its pivot.
* For a pair include the query variable at its known value to form a triple.
* On a triple choose the signs making every literal false at the designated assignment. The event is the old coordinate equal to its known activation offset, zero if active and ten otherwise. The active zero event is empty. This is correct because the indicated Boolean assignment is then disallowed.

Each event entails the stated pivot values separately and agrees with their conjunction in the joint law with the pivots. If two events specify an assignment on the union of their sets, they imply any third event recording a restriction of that assignment. This implication holds on the three labels themselves. To prove it, add the at most three pivots needed for the third event. The first two events determine these values and the third must read them correctly. Six labels suffice. Contradictory readings have zero joint mass by adding the shared pivot. The same argument with one event handles unary implications. A label repeated in such a test is only observed once.

Partition any at most $`3(m-2)`$ unpinned variables into at most $`m-2`$ groups of size at most three. Assign to each specified bit pattern the joint probability of the chosen events for the groups. To compare two partitions differing in one or two groups, use the joint law on the unchanged labels and both versions of the changed labels. There are at most $m$ in total. By the just-proved implications the two conjunctions agree there. Every partition can be reached from every other by such replacements. Pad by empty groups to $`m-2`$ positions, transfer single elements to reach the requested group sizes, and swap pairs of elements to reach the requested membership. Empty groups impose no condition.

Deleting a bit truncates at most one chosen group. On the shortened event and its two children the latter are disjoint and exhaust the former. To see exhaustion one can adjoin the one bit, then use the forced-value implications. Equivalently adjoin all pivots of the original group to the three event labels, again at most six. In the context of the other groups compare just the three labels by marginalizing that implication. This uses at most $`(m-3)+3=m`$ slots. It proves the deletion identity including deletion of a singleton. Normalization follows down to the empty conjunction. For a forbidden assignment on a substituted active clause, group the remaining names of the clause together. A supported event fixing them extends to those pivots and the pinned ones, and the active label would vanish. The same contradiction uses the active label directly if no names remain. This proves all required support zeros. Both maps take polynomial work in the explicit tables at fixed level, without guessing a global assignment.

## A growing wrong trial survives

Use a connected cubic graph with a giant component after deletion of any sufficiently small linear number of edges. Split one edge by a new vertex. Each old and new edge of the resulting graph has its own Boolean variable. At each ordinary vertex require even parity. At the new vertex require that its two edges together with the query bit have parity equal to a chosen sign. These are proper three-variable constraints using four signed clauses each. Summing modulo two forces the query bit to equal the sign. All edge bits zero give the honest trial.

For completeness, graphs of this kind exist by a short counting argument. Take the union of three independent perfect matchings between shores of size $h$. Failure of a component larger than $h$ after removing at most $`\eta h`$ edges produces a cut of size at most $`\eta h`$ enclosing between $`h/2`$ and $h$ vertices. Take a component of that size or accumulate smaller ones. For $`a,b`$ enclosed vertices on the two shores the image of the $a$ vertices under each matching must differ from the chosen $b$-set in at most $`\eta h`$ places. Thus $`|a-b|\le \eta h`$. The union bound for fixed sizes is

```math
 \binom ha\binom hb
 \left(\frac{\sum_{j\le\eta h}\binom hj}{\binom ha}\right)^3.
```

At $`\eta=1/1024`$, the base-two exponent per $h$ is at most $`1-2H_2(0.24)+3H_2(\eta)+o(1)\lt0`$ by the binary entropy estimate and $`0.24\le a/h\le0.51`$. There are polynomially many sizes. Choose a simple instance as above and retain its original largest component. The larger-than-$h$ guarantee persists in it. Splitting an edge preserves the strict majority after the same deletions, counting either cut half against its old edge. The resulting graph has at most $`2h+1`$ vertices and retains a component with at least $`h+1`$ vertices.

On the wrong trial and each set of at most $`\eta h`$ edge variables, remove those edges. Choose a vertex in the remaining giant as a defect. Correct its parity and take the uniform solution of the resulting consistent binary edge system, restricted to the observed edges. Existence follows by tree elimination. Changing the defect within the giant toggles a path of unobserved edges, a bijection preserving the readings. Under further observations the new giant lies inside the old one by strict majority. This gives genuine deletion-consistent distributions. Whenever a whole parity constraint is tested its vertex is isolated after deleting the observed edges, so its equation is respected. This constructs $`L_{\lfloor\eta h\rfloor}`$ on the wrong pin. Hence every $`D_{k,m}`$ with $`3m\le\eta h`$ is feasible too. Both signs work. Gaussian elimination still reads the parity of the example, so this is an obstruction only to the specified LP.

## Checks and scope

[Program](../experiments/public_block_marginals_without_a_candidate.py) and [replay](../experiments/check_public_block_marginals_without_a_candidate.py) at `d99fb0292` and `9ab24f310`. The test uses Z3 4.15.4 in rational linear arithmetic for the three-variable run. Quotienting proportional labels is exact: normalize signs and offsets on one representative in each class. Deletion gives the required support on each representative, since any other class member is a deterministic alias by the pair law. Conversely reconstruct every requested list by copying its representatives. Every triple of different directions is independent at both primes except a pivot and two directions adding to twice that pivot up to sign. This follows by taking the three by three determinants, with nonzero magnitudes one, two or four. Thus the seven-label LP needs only the 35 triple distributions, with equal pair marginals, mass one and the displayed support conditions. After removing forced zeros it has 292 probability cells. All 512 trials agreed with exhaustive search, 480 feasible and 32 infeasible.

The larger graph check verifies the short deduction on each of ten signed pins, including the three-pad and pair tables, **without** claiming a full enumeration of its LP. Two scaled private layouts each gave 21,700 data positions. All 3,375 direction triples gave exactly the eight reconstructed Boolean possibilities before activation. The regrouping test checked 59,392 raw readings and connectivity through twelve variables, including all 15,400 full partitions at that size. On the small split graph, 587 of 600 requested scopes had a giant, with 12,719 positive cells, 1,761 exact deletions and 587 successful defect changes. The thirteen skipped scopes make no finite all-scopes claim. The growth proof uses the separate cut hypothesis just proved.

[Lean](../lean/ThreeDirectionMarginals.lean) verifies modular reconstruction, the request sum after clearing denominators, and the difference reading. The transfer and probability arguments remain mathematical.

```sh
python3 -B experiments/check_public_block_marginals_without_a_candidate.py
lean --trust=0 -DwarningAsError=true lean/ThreeDirectionMarginals.lean
```

The main proof still lacks an unrestricted first choice. A separate question is what happens to signed integer tables supported on these real marginals.
