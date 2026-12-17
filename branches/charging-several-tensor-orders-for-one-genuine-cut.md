# Charging several tensor orders for one genuine cut

December 17, 2026. BIAS, family 947, r1880.

**On some genuine inputs, even a sum of tensor networks using logarithmically many different trees fails to certify a sufficient advantage.** The clause multipliers can have arbitrary real coefficients. The price persists with arbitrary sums of low-degree squares, also without coefficient bounds, and with error in counting norm. It applies separately to constructing the [Walsh score](approximating-the-real-pair-with-quadratic-signs.md#from-the-walsh-equations-to-an-address-score) and to certifying any bounded public score's signed difference on the actual old word. The obstruction concerns particular implementations. **The comparison for unrestricted readers remains open.**

## The step toward search

On an old unique instance with word $`x`$ consider

```math
                 f(y)=1-\sum_i V_i(y) h_i(y)
```

where $`V_i`$ is the indicator of violating a printed clause. Then $`f(x)=1`$. If $`\|f\|_2^2=\sum_y f(y)^2`$ has a known polynomial bound, the unnormalized Walsh transform of $`f`$, clipped and scaled, gives an inverse-polynomial signed difference on one genuine measurement. Indeed its mean product with the true sign is one and its second moment equals this counting norm squared. A threshold four times the bound loses at most a quarter of that correlation before scaling. A fresh independent proposed bit gives zero. This is the [direct address test](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), with no true bit supplied.

One way to evaluate that transform is to use tensor networks on trees for the $`h_i`$. At each physical bit the incident tensor depends just on its value. Internal tensors are fixed and edge indices are summed. The **width** bounds the dimension of each such index. Use trees of maximum degree three, with the bits as their leaves. Constant tensors and ignored leaves are allowed. A tensor train, equivalently a read-once oblivious algebraic branching program on the Boolean cube, uses a path with leaf inputs. A clause times a Walsh character is a product of unary factors. Summing a network against this product just contracts the tree from its leaves. With polynomially many explicitly given networks of polynomial size, width and rational bit cost, this takes polynomial time. Bit lengths suffice since one can clear denominators at each tensor and a product term uses each tensor once. A uniform implementation would also have to construct these networks within its clock.

Here is the obstruction. Fix $`0\lt\xi\lt1`$ and a correction cap $`h`$. Use $`c=1`$ and take $`n`$ to be the **whole arity for the particular assertion**, counting both copies and inequality wiring when present. For some $`\gamma\gt0`$ there are arbitrarily large genuine prints with the following properties. In every identity below the $`h_i`$ may be sums of arbitrary real networks, using at most $`\gamma\log_2 n`$ distinct trees across the whole list. Choose the trees after seeing the formula. The total number of summands and the individual widths may each reach $`2^{n^{1-\xi}}`$. There is no charge for the size of a real coefficient. All identities are of functions on the Boolean cube. Set

```math
       p-\beta=\sum_i V_i h_i+\sum_j F_j^2+R,\qquad
       \deg F_j\le n^{1-\xi},\qquad
       \|R\|_2\le 2^{n^{1-\xi}} .                             \qquad (1)
```

Use any finite list of real squares. Degree is that of the multilinear function. Logarithms in the proof have base two.

* With $`p=0`$, (1) is impossible for $`\beta=1`$ on the old formula, the full print or two copies with inequality. In particular the above $`f`$ cannot have small counting norm. Take $`h_i`$ in (1) to be the negatives of its multipliers and $`R=-f`$.
* On the old formula, let $`p`$ be the signed difference for **any** bounded public address score, as a function of the potential old word, or its negative or square. The precise convention is below. Then (1) is impossible with any inverse-polynomial positive $`\beta`$ for sufficiently large sizes.
* On the two copies with inequality, let $`p`$ be the mean separation indicator of **any** distribution on the allowed parity cuts with at most $`h`$ correction sites, selected for that physical print. Then
```math
                \beta\le \tfrac12+C_h\sqrt k/m+n^{-2} .              \qquad (2)
```
Here $`m=2^k`$ is the source size and $`C_h`$ is independent of the formula size and of the cut distribution. The [sufficient larger constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) can be increased past this bound. The claim prices a proof of the gain. A reader has no obligation to give such a proof.

For comparison grant [Hakoniemi, Limaye and Tzameret, ECCC TR26-070, May 2026](https://eccc.weizmann.ac.il/report/2026/070/download/#page=5) on exact CNF refutations in linear IPS by read-once oblivious algebraic branching programs for any fixed order, and the [FSTTCS 2025 sum bound](https://drops.dagstuhl.de/storage/00lipics/lipics-vol360-fsttcs2025/LIPIcs.FSTTCS.2025.22/LIPIcs.FSTTCS.2025.22.pdf#page=5) on its variant of subset sum. The [Pitassi–Robere lifting argument](https://www.ias.edu/sites/default/files/math/csdm/2017-2018/PitassiRo.pdf#page=3) supplies the central idea of measuring ranks after entrywise multiplication by a witness built from a logical obstruction. Here we need the same placement to work across the chosen trees on the actual names. We also need stability with a signed target, unrestricted cancellation, squares and a counting error. The argument below derives the estimates directly. No priority claim is needed.

## Two private circuits and binary tests

Work with a large even $`N`$. Use a connected graph of degree $`130`$ on $`N`$ vertices with $`E=65N`$ edges, allowing parallel edges with separate labels. Require that every vertex set of size between $`N/5`$ and $`N/2`$ has at least $`N/2`$ crossing edges. One construction takes two perfect matchings forming a cycle on two equal parts and adds $`128`$ independent uniform matchings between them. For a fixed set take its larger side. Across the random matchings it sends $`a\ge128N/10`$ edges to the opposite part where at most half the targets belong to the set. Having fewer than $`N/2`$ exits requires all but at most $`a/16`$ specified sources to hit this half for some choice of the exceptions. Sampling without replacement bounds the probability of any specified hits by two to the negative number of hits. The binary entropy bound gives probability at most $`2^{-a/2}`$. A union bound proves existence.

Put a charge $`b_v`$ at each vertex with odd total. Require the sum modulo two of the incident edge bits to equal that charge. Summing gives a contradiction. Lift each edge separately. At the left put a symbol $`(a,s)`$, at the right $`(b,t)`$, with $`a,b`$ binary vectors of length $`16`$ and $`s,t`$ bits. The edge bit and its sign are

```math
          z_e=a\cdot b+s+t,\qquad H_e=(-1)^{z_e},\qquad D=2^{16}.
```

Write $`X,Y`$ for the two lists of symbols. On each side compute flags testing equality with every possible local tuple at each vertex. All these are bounded-size circuits per vertex, with very large absolute constants. Use ordinary ternary clauses for complete gates. Add a binary clause forbidding each pair of flags whose two tuples together violate the vertex equation. There are $`O(N)`$ clauses. There is no gate joining the two sides. In particular every side flag or helper depends on symbols at at most $`130`$ edges of one side.

## A proper ternary implementation with movable slots

Fix $`\eta=\xi/20`$. We will use $`O(N^{1+4\eta})`$ old positions. A **role** is a clause of a one-side circuit. Give it three slots for literal values. Repeat a literal in a short clause and add tautological roles as needed to include every symbol bit. The physical slots will always be distinct. Wire equality or complement by binary clauses between slots as dictated by the literals, using a chain for each symbol or gate output. Use binary links also for the forbidden pairs. The two flags of any such pair lie in different roles. We have $`O(N)`$ roles and links, each link a binary clause.

Create $`P=\lceil N^{1+\eta}\rceil`$ shared blocks of three physical slots each, plus a private fallback block for every role. Require the OR of each block. Give every role a list of at most $`\lceil N^{2\eta}\rceil`$ shared candidates and its fallback. Choose the lists so that for any $`\lceil N^{1-\eta/2}\rceil`$ roles and any $`\lceil N^{1+4\eta/5}\rceil`$ shared blocks, some listed pair joins the two sets. Indeed independent sampling with replacement misses fixed sets with probability at most

```math
           \exp\big(-\Omega(N^{1-\eta/2+2\eta+4\eta/5-\eta})\big).
```

The power is $`1+13\eta/10`$, larger than $`1+\eta`$. A union bound and deletion of duplicates suffice. These are existence choices for an adverse instance.

Introduce an activation bit $`g`$. Give each candidate of a role, fallback included, its own selector. Use complete OR gates to require the OR on each list to equal $`g`$. Impose at most one choice within each list and at most one role at each shared block by binary clauses. For each link and pair of compatible candidate choices compute their joint selector by an AND, then guard the binary clause by its negation. For a link internal to one role the single selector suffices. Guarding a binary test needs no helper that depends on the data. Force every slot to one at $`g=0`$. Pad every short clause to proper width three by all sign choices on other distinct existing names. All gates used have distinct inputs or are simplified first.

At $`g=1`$ a satisfying assignment would realize the impossible lifted graph. At $`g=0`$ every selector is zero, all controls have unique values and all slots are fixed. This is a uniquely satisfiable old formula. Even the joint selectors use only $`O(N^{1+4\eta})`$ positions, and the number of clauses is polynomial. We may add fillers pinned to zero only when $`g=0`$, and unconditional padding pins. We may also conjoin a separate unique payload and keep it at its true word in the proof.

For a chosen injection of roles into candidate blocks, take $`g=1`$, the corresponding control values and the true one-side computations at **any** $`X,Y`$. Fill unused slots with ones. This is an injective map of the symbol pairs into assignments. The only possible violations are the forbidden pairs, each on a rectangle in $`X,Y`$ where a specified vertex equation is false. No claim of satisfaction is made on this sector.

## Put the same two circuits across all chosen trees

Take $`m=2^k`$ so the [old length](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) $`\lfloor m/k^3\rfloor`$ accommodates the construction, padding it to order $`N^{1+4\eta}`$. Choose the remaining parameters at $`c=1`$. The full print and its double have $`N^{1+4\eta+o(1)}`$ bits. Thus

```math
                  n^{1-\xi}\le N^{1-2\eta}
```

for large $`N`$. On both copies use the same assignment to the old slots. Pick the measurements supported on fillers alone, as detailed below. At a fixed proposed address all further bits except the old bits and their direct aliases can be held constant. The [single alias](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#inputs-and-decisions) at each such position therefore leaves at most twelve marked leaves per shared block, including the second word. The inequality test uses the corresponding XORs followed by an OR, whose values are constant on these assignments.

Consider any collection of at most $`\gamma\log n`$ trees as above. We want a large common red pool and a large common blue pool of blocks. On each tree mark the leaves of the $`P`$ shared blocks, including all their occurrences just counted. Cut $`O(N^\eta)`$ tree edges so every component has $`O(P/N^\eta)`$ marks. To see this, root by subdividing an edge and remove bottommost remaining subtrees that reach the threshold $`\lceil P/N^\eta\rceil`$. Each removed component has at most twice the threshold and uses disjoint marks. Suppress a subdivision again if necessary.

Color every component of every tree independently red or blue, fairly. A block has probability at least $`2^{-12\gamma\log n}\ge N^{-\eta/40}`$ of being entirely red on every tree, for sufficiently small $`\gamma`$ depending only on $`\eta`$. The same holds for blue. Each block shares a component with at most $`O(P\log N/N^\eta)`$ other blocks. The variance of each count is at most $`O(P^2\log N/N^\eta)`$ by independence on disjoint component sets. Consequently both counts can simultaneously exceed $`N^{1+9\eta/10}`$.

In the common red pool greedily match left roles to their candidates. Fewer than $`\lceil N^{1-\eta/2}\rceil`$ roles fail, since the unassigned blocks still exceed $`N^{1+4\eta/5}`$ in number. Match right roles in the common blue pool and use private fallbacks for failures. All these choices are now fixed, including when comparing different addresses. The two circuits can thus be active in their entirety with $`o(N)`$ roles in the wrong place.

For any summand in a clause multiplier, fix its cut-edge indices and the values of the fallback slots used. The remaining factors on red components depend only on $`X`$, those on blue components only on $`Y`$. All inputs other than the active slots and aliases are fixed at a given address. The indicators checking the guessed fallback values are themselves products of separate functions of $`X`$ and $`Y`$. Even counting the two copies, the number of guesses for these values is $`2^{o(N)}`$. The index guesses cost

```math
                     (2^{N^{1-2\eta}})^{O(N^\eta)}=2^{o(N)} .
```

It follows that on the displayed matrix of assignments each summand has real rank $`2^{o(N)}`$ or less. We have used a **single injection** for all the trees, even though individual edge cuts and colorings differ.

## A matrix that charges only the middle vertex sets

Let $`\chi_e=H_e`$, $`H=\prod_e\chi_e`$ as a function on symbol pairs, and let $`\chi_A`$ be the product for any subset of edges $`A`$. Write $`\partial S`$ for the edge boundary of a vertex set. Put

```math
       \rho_S=(-1)^{\sum_{v\in S} b_v}\chi_{\partial S},\qquad
       W= H\sum_{|S|\lt N/2}\rho_S .
```

The operation $`\circ`$ below is entrywise multiplication. Each edge factor is the Walsh matrix of order $`D`$ tensored with the two-by-two sign matrix with rows $`(1,-1),(-1,1)`$. Thus

```math
   \mathrm{rank}(H)=D^E,\qquad
   \|H\|_{\rm op}=(2\sqrt D)^E,\qquad
   \|H\|_F=(2D)^E.
```

A term $`H\rho_S`$ has all-ones factors on $`\partial S`$, hence rank $`D^{E-|\partial S|}`$. On a rectangle where one equation $`v`$ fails we have $`\rho_{\{v\}}=-1`$. Pair subsets by toggling $`v`$. The terms where both partners are present cancel exactly. Unpaired sets have size $`N/2-1`$, so their boundaries have size at least $`N/2`$. A restriction to a rectangle is just row and column masking. Therefore on our chosen sector

```math
             \mathrm{rank}(W\circ V_i)\le 2^N D^{E-N/2}.
```

This includes the zero violations. Ranks multiply as upper bounds under entrywise products by expanding into rank-one terms. Summing over all multipliers and clauses and any polynomial number of address evaluations gives rank at most $`D^E 2^{-7N+o(N)}`$.

We will also use the following form of the same cancellation. For any $`|T|\lt N/5`$, pairing by symmetric difference with $`T`$ gives

```math
       \mathrm{rank}\big(W\circ(1-\rho_T)\big)\le 2^{N+1}D^{E-N/2}.
                                                               \qquad (3)
```

Only indices on opposite sides of the truncation can remain. Their sizes are between $`N/2-|T|`$ and $`N/2+|T|`$, so the graph condition applies, including by complementation.

## Retain complete positivity on small edge sets

Use the normalized functional

```math
                   L(F)=\mathbb E_{X,Y}\,W H F .
```

On each edge the change of variables from its two symbols to $`z_e`$ and the remaining bits $`r_e=(a,b,s)`$ is bijective. Under the uniform average these bits are all independent and uniform. Use their Walsh characters. In particular $`L(1)=1`$ by connectivity. A character has nonzero mean only with no $`r`$ part and edge set $`\partial T`$ of a vertex set $`T`$ of size less than $`N/2`$. Its mean in this case is the sign of the charge on $`T`$. The set $`T`$ is unique since only complementary sets give the same boundary.

On any fixed $`o(N)`$ edges, characters with nonzero mean form a group, and the mean on them is multiplicative. Indeed their small representatives $`T`$ have size below $`N/5`$ by expansion. A symmetric difference of two such sets has size below $`N/2`$. This yields the claimed multiplication law. It also gives a genuine probability law on those edges. The nonzero means are compatible parity equations in the new bits. No combination forces the wrong sign at the constant character. Solve by linear elimination and take the uniform law on the affine solution set, which has precisely those moments. All these laws agree on overlaps by their character means. None asserts existence of a global satisfying word.

### Arbitrarily large sums and coefficients

At a fixed address every physical literal becomes constant or depends on at most $`130`$ edges. Consequently every $`F_j`$ in (1) is a linear combination of characters supported on at most $`r=130\lceil N^{1-2\eta}\rceil`$ edges. Write $`\phi_i`$ for this entire character list. For large $`N`$ it has size

```math
                    \sum_{s\le r}{E\choose s} (4D^2-1)^s=2^{o(N)}.
```

Declare $`i,j`$ equivalent when $`L(\phi_i\phi_j)\ne0`$. Transitivity and consistency of signs follow from the law on the union of three supports. Pick a representative in each class. With $`i'`$ the representative of $`i`$, set $`s_i=L(\phi_i\phi_{i'})`$. Replace every $`\phi_i`$ by $`s_i\phi_{i'}`$ and add coefficients in each class.

For a square of one function this preserves its $`L`$-value, which is exactly the sum of squares of the grouped coefficients. In particular for a sum of squares of mean $`A`$, the sum of absolute coefficients of the expanded grouped squares is at most $`2^{o(N)}A`$ by Cauchy–Schwarz. This bound is independent of the number of original squares and their coefficients.

The matrix cost of that replacement is small even before any bound on the mean. A changed product differs by

```math
                \phi_i\phi_j-s_i s_j\phi_{i'}\phi_{j'}
                     =\phi_i\phi_j(1-\rho_T)
```

for a vertex set of size below $`N/5`$. Indeed take the symmetric difference of the two individual small representatives of the cuts in the character ratios. Its boundary has size at most $`4r=o(N)`$, so it too is small. Each product $`\phi_i\phi_j`$ has matrix rank at most $`(2D)^{2r}`$. Use (3) and **collect by the original pair of characters across the entire sum of squares**. There are only $`2^{o(N)}`$ pairs. Thus the change after multiplication by $`W`$ has rank at most $`D^E 2^{-7N+o(N)}`$, even if all the coefficients removed were huge. These calculations apply separately per address. A uniform mixture over polynomially many addresses preserves the rank budget and uses the corresponding average $`A`$.

[Lean](../lean/ReplacingEverySquareBeforeCountingRank.lean) checks the scalar replacement in `replaceBoth`, the exact moment in `folded`, the summed absolute price in `price` and the involution step in `boundary`. The graph, placement and matrix estimates are written arguments.

## The scores on the actual input

### Old measurements

For the old-word assertion let a proposed-address score $`g(Q,D',z)`$ of absolute value at most one be fixed on the generated input data. Here $`Q`$ comprises the $`26k`$ aggregate affine rows including constants, and $`D'`$ denotes all remaining data including score randomness. As in the [direct test](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), the rows are independent uniform and there is no conditioning on a promise or an answer. Let

```math
       \Delta(y)=\mathbb E_{Q,D',Z}\big[g(Q,D',Q(1,y))-g(Q,D',Z)\big]
```

for uniform independent $`Z`$. In (1) allow $`p=\Delta,-\Delta`$ or $`\Delta^2`$. These are functions of the proposed **old** word with the input to the score held at the same formula under substitution. For each nonzero address character the corresponding linear mask on $`y`$ is uniform. The score's Fourier coefficient is bounded by one even if chosen from that very mask. Hence each normalized Walsh coefficient of $`\Delta`$ has magnitude at most $`2^{26k-n}`$ when $`n`$ is the old length. Parseval gives $`\|\Delta\|_2\le 2^{26k}`$ and $`\|\Delta^2\|_2\le2^{26k+1}`$. Move this target to the error. No implementation hypothesis about the score is used, only about a certificate. The old-word test averages the full random measurements. The next test concerns a single fixed legal choice of them.

### Actual clauses, copies and inequality gates

Use the [public measurements allowed by the grammar](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Give each raw old measurement one separate filler as its only nonzero coefficient and constant zero. The fillers are forced to zero at the actual old word. Keep the outer guard, the private core and the markers zero. At a proposed $`26k`$-bit address on the sector $`g=1`$, use the first share for each measured bit and zero for the others. Set all unused fillers to zero. All prefixes have values fixed at that address. The later raw chains have zero coefficients at these old sites and slots. Evaluate all powers, checks and output gates as printed. Use all aliases and restore physical signs. This specialization of the measurements is important. Arbitrary prefixes mixing the movable slots could defeat the tree placement argument.

As in the [simultaneous estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate), use the uniform proposed addresses with distinct hits and nonzero endpoints, taking both endpoints for the inequality test, just the first for one word. Include every inequality gate, using the XOR of each corresponding pair of bits and an OR over these results. At every fixed address those XORs are constant on the matrix sector. All extra violations are zero. The number of addresses is polynomial, and the map into assignments is injective for each fixed address by the slot values.

Choose the late data to satisfy the actual promises, including the [group and weight checks](one-public-parity-law-with-equal-gain-at-every-legal-address.md), and the simultaneous upper bound for the proposed pairs. The precise uniformity needed here is finite. For the correction support of any one cut, its old readings which depend on slots are **constant across addresses** at any fixed $`X,Y`$. Allow every prescribed binary string at these at most $`h`$ positions. All other early readings used by the correction are fixed functions of the proposed address before the late draw, or constants. For old control bits and other constant choices made by the placement also allow both readings. Thus there are at most $`2^h`$ extra cases per support in the [ordinary-group calculation](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences). The low-label and profile bounds absorb this factor in their support count. Equivalently absorb those constants directly into the correction table. Ordinary parity cancels at every common bit. No union over trees or role placements is involved. The distinct-hit mass stays bounded below and removal of zero endpoints costs a negligible proportion by the cited simultaneous estimate. The public tests hold with high probability and the genuine all-zero measured address is usable with probability bounded below. These choices therefore coexist.

For a single cut at a fixed address the separation indicator depends on at most $`130h`$ edges since the ordinary change is fixed and only the correction can use variable old readings. Average first over the proposed pairs with fixed values of these edge symbols. The bound is $`1/2+C_h\sqrt{k}/m`$ for every such valuation. Apply the **same local probability law** on these edges across all addresses, then average over the cut distribution. If $`\bar p`$ is the resulting function of the edge symbols before applying $`L`$, this proves

```math
                   L(\bar p)\le 1/2+C_h\sqrt{k}/m .
```

The expansion of $`\bar p`$ in edge characters has bounded absolute coefficient sum depending only on $`h`$ and the constant alphabet. Each cut and address has that property separately, and averaging preserves it. We did not assume that the cut works well on the proposed assignments.

## Stability of the rank price

We finish all three comparisons at once. In the first case or after moving an old score to the error take $`\bar p=0`$. In the separation case suppose (2) fails. Then

```math
            \beta-L(\bar p)\ge \delta
```

with $`\delta`$ inverse polynomial, including $`\delta=n^{-2}`$ for separation. Keep the dependence on $`\beta`$ explicit since a counting error can cover the two true entries cheaply.

Average (1) over the indicated addresses on the embedded sector, where relevant. Write $`G`$ for the average of the grouped squares and $`A=L(G)\ge0`$. Define

```math
                     F=\beta-\bar p+G .
```

Let $`P,Q`$ now be the orthogonal projections onto the column and row spaces of $`H`$. Put $`B=P(W\circ F)Q`$. Two facts make the argument robust.

1. The Frobenius inner product satisfies
```math
             \langle H,B\rangle=(2D)^{2E}\big(\beta-L(\bar p)+A\big).
```
Both projections preserve $`H`$ on their respective sides. This uses the signed mean and requires no pointwise bound on the target.
2. We have
```math
             \|B\|_{\rm op}
               \le (2\sqrt D)^E\,2^{o(N)}(1+|\beta|+A).
```
Indeed the absolute coefficient sum of $`F`$ in edge characters is at most $`2^{o(N)}(1+|\beta|+A)`$ and each character is supported on $`o(N)`$ edges. For each such character a term $`H\rho_S`$ times the character is killed by projection if any boundary edge is outside the support. On that edge it is the all-ones matrix, orthogonal to both factor spaces because the two sign rows cancel. Connectedness bounds the number of surviving vertex sets by twice the number of subsets of the character support. Each untouched edge contributes $`2\sqrt D`$ to the operator norm, and even an arbitrary sign matrix on each touched edge costs at most $`2D`$. Edge characters factor by edges. This proves the bound.

Move the signed error from (1) to the side of $`F`$ that makes the other side a sum of the charged low-rank terms. Since $`p-\beta`$ was the original left side, this means adding the original $`R`$ to $`F`$, also subtracting the old score if it was removed. The average error matrix has Frobenius norm at most $`2^{N+o(N)}`$ by injectivity on each sector and the counting bounds. Entrywise multiplication by $`W`$ and both projections increase this to at most $`2^{2N+o(N)}`$. Let $`B'`$ denote $`B`$ with this projected error added. Its rank satisfies

```math
                        \mathrm{rank}(B')\le D^E 2^{-7N+o(N)}
```

by (1), (3) and the replacement calculation. All terms have been collected before this step.

The error changes the displayed trace pairing by at most $`\|H\|_F 2^{2N+o(N)}`$, negligible compared to $`\delta (2D)^{2E}`$. It adds at most the same error norm $`2^{2N+o(N)}`$ to the operator norm, which is absorbed there as well. Since $`0\le L(\bar p)\le1`$ and $`\beta\ge L(\bar p)+\delta`$, we have

```math
        \beta-L(\bar p)+A \ge
              \tfrac{\delta}{3}(1+|\beta|+A)
```

for $`0\lt\delta\le1`$. By singular value decomposition,

```math
     |\langle H,B'\rangle|
       \le \mathrm{rank}(B')\,\|H\|_{\rm op}\,\|B'\|_{\rm op}.
```

It follows that $`\mathrm{rank}(B')\ge D^E 2^{-o(N)}`$, a contradiction.

## What is still unpriced

The placement controls logarithmically many distinct trees with exponentially many summands. It does not handle independent arbitrary orders at every term, general shared arithmetic circuits or arbitrary semantically valid inequality proofs. On this family a reader knowing the old generator can set the inactive controls, slots and fillers directly, hence also read the old measurements. Even without that information the usual unrestricted SAT search if available would bypass the proposed proof form. No conversion of all successful samplers into (1) has been shown.
