# What an extra prohibition can do for independent parities

December 16, 2026 · FIND · family 947 · r1870

Use the [one-bit dependence model and real signed caller](reading-unknown-wires-in-a-minimum-number-of-prohibitions.md#costs-and-scope). Fixed endpoints, addresses and unary response tables can depend on width and turn. Allow a stop dictated by the caller. Count as $d$ the number of changing reads beyond the initial bits, constants and copies of earlier responses. Cap one and peeling threshold zero apply. Let $H$ be the padded width. In this comparison we need a verified assignment to the clauses.

Use $K$ independent XORs. Each has two private variables fixed by units, one result variable, four truth clauses as [in the gate test](reading-unknown-wires-in-a-minimum-number-of-prohibitions.md#actual-test), and a repeat of its first unit. Thus $`t=25K+3`$, $`H=512t^2`$. Each setting of the $`2K`$ switches has exactly one primary assignment. The dead control reverses just the very first repeat.

* At $`H-1`$ bans the optimal $d$ is zero for one gate, one for two gates and $`K-2`$ for $`K\ge3`$.
* At most $H$ bans with $`d=0`$ suffice exactly through **two** gates. The obstruction at three allows arbitrary attached trees, every activation of the last ban and early stops. One more edge really can replace a changing bit at two.
* Allowing $r$ excess bans above $`H-1`$, a program with no changing read needs $`r\ge\lfloor K/2\rfloor`$ for all inputs. There is such a program with $`r=K`$ at $`K\ge2`$. There is a more general tail bound below.

These costs distinguish two resources of one restricted reader. A program with ordinary access evaluates the XORs directly.

## The minimum length

Call the output sites marks. Each forced bit there is the parity of its two private switches. Add a unary initial observation, or a constant, at each of any chosen marks. The corrected bits are jointly onto. Indeed their linear parts over $`\mathbb F_2`$ are independent. The sum over $m$ marks uses $`2m`$ distinct variables before corrections and can lose at most $m$. Each static initial observation uses just one switch at most, by [the physical row argument](reading-unknown-wires-in-a-minimum-number-of-prohibitions.md#why-the-changes-are-necessary). All copies of the same input unit give the same switch.

At minimum length the final relaxation is a path of thresholds. Choose one incident edge per mark as the source of its label. The $d$ reads can affect at most $d$ disjoint groups of marks by simultaneous flips, after following any copies. Project away the groups by keeping the other coordinates and taking differences to one representative within each group. This leaves $`q\ge K-d`$ independent rows. They hit all $`2^q`$ values by the previous argument. But the threshold can only give $`2q+1`$ values because at most $`2q`$ coordinates participate. Thus $`q\le2`$. At two marks and no changing reads, all four pairs would have to occur on the two unprojected positions, which give only three.

A direct construction at $`d=K-1`$ stores the two input switches of each of the first $`K-1`$ marks on private adjacent pairs and uses [`bankParity`](../lean/ComparingTwoEarlierSites.lean) once per mark. Complete the path by the same zero buffers as for named gates. Leave the last mark at the end with label zero. The packed flags for the triple clauses need only the input switches, so the threshold can supply the last value.

At $`K\ge3`$ spend just $`K-3`$ such reads. For the last three marks let their inputs be $`(a,b),(c,s),(x,y)`$. Put labels $`f,c,f`$ at the end, with

```math
f=\begin{cases}
a\oplus b & s=0,\\[2pt]
1\oplus x\oplus y & s=1 .
\end{cases}
```

The corrected middle bit is $s$. In the first case the first corrected bit is zero. In the second case the last corrected bit is one. Thus the final three marks can again be set by a threshold.

**Computing the five-input bit.** Work on the actual chronological prefix. Earlier parity queries have left only disjoint private pairs, with untouched final sites. After the earlier controls write 32 constant pairs in the order of the table for $f$, indexed by $j$ using the switches $`a,b,s,x,y`$ in order of increasing significance. Put $`n=3K`$. At row $j$ use

```math
i=n+2+j,\qquad v=n+15K+35-j,\qquad
(i,v)\text{ forbidden at }(1,f_j).
```

These are spare positions in the flag ranges of the first two units. Each serialized block of the chronological prefix has the same size $`L=i+v+5=21K+42`$. Balance the old variable charges with fresh opposite pairs of the same gaps. Then use $`(L/3)2^h`$ fresh pairs on switch $h$, forbidding 11 if it is one and 00 otherwise. Each 11 adds exactly three to the location cost relative to 00. The total length therefore increases by $`Lj`$. Read from the right at the offset of the final bit of the first constant block in the baseline packet. It now gives precisely $`f_j`$. Copy the bit and close the path. All table sites, mirrors and shifting pairs carry the required labels *before* the final three marks. There is room since the flags use $`7K(15K+1)`$ sites, the additional pairs cost at most $`8K+62L/3+2`$ fresh sites and the zero buffers at most double the sites and add one. All position counts include the full list, locations and earlier words as in [`wire`](../experiments/selecting_an_earlier_reply_by_its_printed_location.py).

[`sameGap`, `selectOld` and `multiplex`](../lean/MeasuringTheSignedHistory.lean) check the local shift, addressed history access and Boolean choice. [`movingRead`](../lean/FollowingAMovingBitInTheFirstBank.lean) gives another form of shifted address at the bare bank, unused in these counts.


## Closing a cycle

A path label $u$ puts forbidden bit $u$ on the incoming edge and $`1-u`$ on the outgoing edge. Now allow distinct incoming and outgoing **labels**, maintaining that convention. A vertex with equal forbidden bits on the two edges is a defect. It protects both edges by taking the other bit.

For $`K\ge2`$ spend $`K-2`$ moving reads on the first targets and make this cycle in directed order,

```math
P,\ D_1,\ \text{regular path including buffers and padding},\ U,\ Q,\ D_2.
```

Here $`P,Q`$ are the last two result sites and $U$ is unused. Give all three label zero. The regular path carries all the other computed labels including every packed flag. Its ends are zero-labelled. If $P$ is required to be $`a\oplus b`$, give $`D_1`$ incoming and outgoing labels $`a,b`$ and $`D_2`$ incoming and outgoing labels $`a,1-b`$. Each edge depends on at most one signal. The sole defect is $`D_1`$ when the required value is one, and $`D_2`$ otherwise.

Insert the last edge from the end of the padding to $U$. Before this the graph was a forest at every step. The two ends are a full pair just before closure, since protecting the defect frees both sides of the path. After closure the defect is forced protective. Otherwise the edge to its successor forces logical one there, which propagates around to a predecessor required to have logical zero. Removing the forced site leaves one threshold path, so the caller stops. Use logical zeros along the regular path and at $U$. Leave $Q$ arbitrary. With $`D_1`$ defective take logical one at $`D_2,P`$. With $`D_2`$ defective take logical zero at $`P,D_1`$. Both choices are thresholds in the order following the defect, and one of the values of $Q$ gives the required projection.

## Why a third mark is impossible at zero changing reads

Assume a single successful schedule with $`K\ge3`$, at most $H$ calls and no changing read. Every edge sign is affine in the switches, involving at most one switch. This remains true of a last command that is used only sometimes. Extend its sign formula to the other settings by following earlier copies. All live settings last at least $`H-1`$ calls. If all stop there the path argument suffices. Otherwise the graph $G$ of the $H$ scheduled edges is connected with one simple cycle $C$. If some stop early, the common first $`H-1`$ edges form a path $T$ and the last edge $e$ closes $C$.

Delete the cycle edges and call each component an arm, rooted at its cycle vertex. This permits arbitrary branching. For $`u\in C`$ let $`E_u`$ be the event that its two forbidden cycle bits agree. This is an affine equation in the switches, possibly constant.

**Every possible defect has a mark in its arm.** Suppose $`E_u`$ is nonempty. On any setting reaching the full graph with this defect, set $u$ protective. This is always feasible. What remains outside the arm of $u$ is a tree $B$ on the other cycle sites and their arms, separated from the descendants of $u$. Arbitrary choices in $B$ satisfying its tree edges extend, since the descendants in the arm can be assigned outward. Every vertex of $B$ is flexible. Any full pair in $B$ would remain full, so $B$ must be a path with opposite forbidden bits at each interior site. Every descendant of $u$ must be fixed under this protection, since otherwise it would form a full pair with a site of $B$. Hence each edge going outward in this arm forces its child. In particular that child takes the opposite of its forbidden bit on the edge to its parent. This conclusion on descendants is conditional on protecting $u$.

On an early stop in $`E_u`$, the missing edge $e$ must touch $u$, since $T$ could not contain a defect. Now $B$ is a subpath of $T$ with the same signs. Consequently on the **whole** event $`E_u`$ every surviving word restricts to a threshold on the same ordered $B$, even if some surviving words do not protect $u$. If all marks were there, take three of them and correct their parities by a path label at each. These three bits jointly take all eight values on unrestricted switch settings. An affine equation removes at most one dimension, leaving an affine image of dimension at least two. Yet the four possible triples $`000,001,011,111`$ contain no affine plane. [`breakThreshold`](../lean/LosingThreeParitiesOnOneCycle.lean) checks this argument using only joint surjectivity and closure of the augmented map under sums of three. This proves the assertion.

**Two facts about the arms.** If the full graph has no defects on a setting, all cycle values coincide after correcting by their cycle labels, by monotonicity around the cycle. Contracting these equal values to one variable gives a tree. Any full pair there lifts to a full pair before contraction, so this tree is a path. Also no two marks can lie on one root-to-leaf chain of an arm on a successful schedule. Indeed every internal vertex strictly below the root on such a chain always has opposite forbidden bits along it. This follows on early stops from $T$, and without defects from contraction. For a defect elsewhere use the path $B$. For a defect at the root itself use the outward forcing just proved. If two marks lay on that chain, simultaneously prescribe their parity targets to equal their inward forbidden bits on the path joining them. These demands are possible by independence. Such a path cannot be satisfied because the end demands force a logical one followed by a logical zero.

**One simultaneous challenge.** At each mark off the cycle prescribe equality to the forbidden bit on its edge toward its root. At cycle marks prescribe equality to an incident cycle forbidden bit. If there are at least two cycle marks, use the inward ends of one arc joining two of them, avoiding $e$ when early stops are possible. All prescriptions hold together at some switch setting by independence.

This setting cannot stop early or have no defect after closure. Two cycle marks already contradict their connecting arc in either case. Otherwise at least two marks are off the cycle. They are incomparable along root-to-leaf chains. Their prescribed edges point inward along the path connecting them in $T$ or the contracted tree, also impossible.

Thus there is a defect. Every actual defect has a marked arm. A mark at its root forbids protection by the prescription. A mark strictly below it also precludes protection, by the outward forcing condition and the prescribed bit toward its parent. Hence **every defect must be unprotected**. Following the cycle from one defect to the next forces a violation. With no intervening vertex the common edge is already violated. With regular vertices the forced logical one cannot reach the required logical zero. This also applies with just one defect on the whole cycle, completing the contradiction.


## Allowing more bans

For $`0\le d\lt K-1`$ the following gives $`r=K-d`$. Compute the first $d$ marks directly from trials. Leave the last mark free on the path. At each intermediate parity $`z=a\oplus b`$ use two fresh sites $`w_0,w_1`$ and one shared control $q$. For $`j=0,1`$ in order use separate bans

```math
q=0\ \Rightarrow\ w_j=b\oplus j,\qquad z=j\ \Rightarrow\ w_j=a .
```

Each call is full. When $`q=1`$ the sites on the first kind of edge are free of that implication, allowing every pair on the second kind before its insertion. The control always has both extensions, and each new first edge touches a fresh site. Two more edges to fresh $s$ and $v$ require $`q=1`$ to imply $`s=1`$, $`v=0`$. Then impose $`s\le v`$, full because $`q=0`$ frees both. This forces $`q=0`$, all the helper values and all the intermediate parities. Join $s$ and $v$ to the end of the main path after the free mark and append the padding. All positions outside the path are now forced, and the last mark can still take either value. There is one surplus edge per intermediate parity and one for the triangle. [`commonControl` and `closing`](../lean/ComparingTwoEarlierSites.lean) check both forced values and the triangle.

**A general restriction.** At $`H-1+r`$ or fewer bans one needs

```math
1\le 2^d\Pr\!\left[\mathrm{Bin}\left(\left\lfloor K/2\right\rfloor,1/4\right)\le r\right].
```

To see this, retain a spanning tree by taking each edge that joins two components. Since the endpoint stream is fixed and every successful terminal graph is connected, this is the same tree for all settings. Pair off $`\lfloor K/2\rfloor`$ disjoint pairs of marks along edge-disjoint tree paths. Work up from the leaves, returning at most one unpaired mark per subtree, with its unused path to the parent. Pair the returned marks and the local mark if present in arbitrary order.

Consider one successful assignment. Protect each nontree edge at one of its endpoints by pinning it to the value of this assignment. Use at most $r$ pinned roots. On the tree propagate every forced bit from these roots. A newly forced vertex protects the edge to the forcing parent, and can be charged to one such parent. The remaining sites are independent of these bits, since edges to a free site are already protected. They induce at most one component by terminality, and if present it is a threshold path. Root it so that each nonroot protects the edge to its parent. For logical zeros followed by ones take the last zero, or the first site when all are ones. Thus deleting at most $r$ tree edges leaves rooted pieces in which every nonroot protects its parent edge.

Freeze the at most $d$ changing answers in advance, allowing all possible guesses. Unused late responses can take arbitrary fixed guesses. Compare each paired mark's parity with its inward forbidden bit under the guess. All equality indicators are independent fair bits for uniform independent switches. If both ends match on one of the paired paths, the path crosses a deleted edge. In a single rooted piece at least one of those two endpoints would have to protect its inward edge. Thus at most $r$ paths can have both ends match. Counting guesses gives the bound, also when not all guessed executions are legal.

## Reproduction and correction

Run these scripts from the repository root, using Python with NetworkX for the atlas.

```sh
python3 -B experiments/reading_one_bit_from_the_current_signed_pair_bank.py
python3 -B experiments/closing_one_cycle_on_the_live_pair_bank.py
python3 -B experiments/selecting_an_earlier_reply_by_its_printed_location.py
python3 -B experiments/testing_branch_attachments_in_the_parity_bound.py
```

* [The first script](../experiments/reading_one_bit_from_the_current_signed_pair_bank.py) checks all switches through four gates at zero, intermediate and maximal ordinary feedback counts and replays the dead controls. **Correction at `077f61911`.** The earlier extra-edge program wrote the two activations in the opposite direction, permitting the control to stay on. Its local enumeration independently generated the intended signs, while its path extractor simply assumed the control off. I withdraw the earlier extra-edge terminal check. The program now uses the signs displayed here and the 340 exhaustive local blocks read the actual emitted commands. The separate one-read repair at two marks and the eight first losses on replacing that read, all at call nine, use no such control. Neither do the cycle, named gates or fixed rectangular construction.
* [The cycle](../experiments/closing_one_cycle_on_the_live_pair_bank.py) checks all four six-cycle settings and the 336 assignments at two to four marks, including both values for the remaining free coordinate. It contracts a run of increasing padding to one vertex for the last edge check. Each allowed endpoint pair extends through every positive length of such a run.
* [The addressed read](../experiments/selecting_an_earlier_reply_by_its_printed_location.py) tests all 64 inputs at three gates and 32 each at four and nine, every address and the dead alternatives. At three gates its sole changing read is at zero-based turn 1,117.
* [The graph test](../experiments/testing_branch_attachments_in_the_parity_bound.py) enumerates all 54 connected unicyclic graphs of orders three through seven in the NetworkX atlas and all 5,256 signings up to vertex flips. It checks 231 terminal signings, 246 protective restrictions, 208 cases of terminality before a final cycle edge, and 22,235 inward challenges under the stated structural conditions. It permits signs even if a one-bit program cannot produce them.

The Lean checks use version 4.19, trust zero and at most the standard three axioms, on the [same library path](reading-unknown-wires-in-a-minimum-number-of-prohibitions.md#checks-and-consequence-for-find). The global graph proofs, programs and counting bounds are written arguments. No result here excludes an ordinary reader using the full packet. FIND remains open.
