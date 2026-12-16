# How many bits must read a different site to repair a lost solution?

Consider a [safe pair prohibition](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md). Each threatened solution has the two values that would be forbidden. A way to establish safety is to map it to a solution avoiding that pattern. How much access to other bits of the threatened solution do these repairs need?

## Result

There is a polynomial transformation from any proper 3-CNF $G$ with $m$ clauses, at least one clause and no unused variables to a legal call on the signed program. The call is live exactly when $G$ is satisfiable. On **every** live member, **every** eligible pair has all four patterns among genuine solutions. The algorithm is free to choose any eligible pair and pattern. The following costs are measured on the Boolean target coordinates including the entire history.

* **A public safe move.** Recovering a signed permutation of coordinates from the clauses gives a safe answer in polynomial time. It uses $`O(m)`$ output positions reading another position. All others copy or negate their own bit. Even the threatened pattern is genuine.
* **A bound for covering all threats.** Allow a list of $M$ repairs. Per repair, let at most $b$ fixed output positions depend arbitrarily on the whole input word. Elsewhere each position applies a unary Boolean function to its own bit, with at most $c$ of these functions constant. The list can depend on the entire printed input. It can choose which repair to use **after seeing the threatened solution**. Even with unlimited preparation, covering every threatened solution requires

```math
          4M(n+k)2^{b+c}\ \ge\ 2^{\max(0,m-4)}.
```

Here $`n=O(m)`$ and $`k=O(\log m)`$ are specified below. In particular, for polynomial lists of signed permutations the minimum number of positions allowed to read a different site is of order $m$ in the worst repair. The printed size is a larger polynomial than $m$.

* **A search consequence with unlimited constants.** Suppose a polynomial procedure gives a polynomial list of such repairs with $`b=O(\log m)`$ on this family, with no bound on $c$. Merely having one member take **one** genuine solution to a different genuine solution on each live input would suffice for deterministic SAT search. There is no need to exhibit the two solutions, identify the successful member or certify the list. This also covers polynomially many arbitrary partial overwrites. A common string of logarithmically many bits computed on the threatened solution, broadcast to all unary updates, can be enumerated as part of the list.

These are statements about the update maps. The requested [FIND rule](../OBLIGATIONS.md) only has to name the pattern. In this example the pattern is easy to choose despite the difficulty of exhibiting a repair in the restricted format. There is no lower bound here for the bare rule, arbitrary substitutions, or a procedure working directly on all the private coordinates of a printed extension.

## Comparisons that determine the test

[The first overwrite example](when-every-pair-repair-has-to-give-a-whole-sat-witness.md) charged one propagation-redundancy inference. [The one-way copy](choosing-a-prohibition-that-really-removes-a-solution.md) could already remove true patterns. Here we allow any semantic justification of the listed repairs, with no restriction on proof degree, prior inferences or how a member is chosen. We keep the ability to use a literal from a different position, as in the substitution model of [Buss and Thapen, LMCS 2021, v6, Definition 1.13](https://arxiv.org/pdf/1909.00520v6#page=8), for the positive test.

Two related searches changed the construction.

* Under supersymmetry and robust satisfiability, [Gottlob, Symmetry Lemma 3.1](https://www.cs.ox.ac.uk/files/4802/GottlobMinimalAIJ.pdf#page=8) transforms a 3-SAT instance to an equisatisfiable formula admitting arbitrary bounded assignments in the live case. [Ham and Jackson, v3, Theorem 17](https://arxiv.org/pdf/1611.00886v3#page=10) treat local predicates for 3-SAT. We give the two-position reduction explicitly because the positions in the added ternary chains must themselves extend and supply independent variations after a trial. The [earlier public release](when-one-more-request-restores-an-arbitrary-formula.md) alone gives freedom before closing the final release.
* Under bitwise tampering, [Cheraghchi and Guruswami, v2, Definition 2.3 and Theorem 1.1](https://arxiv.org/pdf/1309.1151v2) compare decoded **distributions** of randomized encodings with a simulator. Here even a single successful change on a rare valid word matters, including a change that preserves the decoded message. The proof uses an exact recovery identity at each observed position. We make no independent priority claim.

## Primary variables that can realize any pair

Use binary arithmetic. Replace each variable of $G$ by three independent sites, with their XOR interpreted as its value. For each original clause, each of the three groups of shares has four assignments falsifying the associated literal. Exclude all 64 combinations by clauses of length nine, keeping the three groups consecutive. For literals $`L_1,\ldots,L_9`$ replace their disjunction by

```math
\begin{aligned}
 &L_1\lor L_2\lor z_1,\\[0pt]
 &\neg z_{i-1}\lor L_{i+1}\lor z_i && (2\le i\le6),\\[0pt]
 &\neg z_6\lor L_8\lor L_9 .
\end{aligned}
```

The six new positions are private. Let $n$ count all these primary sites, shares and chain positions. With $v$ original variables,

```math
             n=3v+384m,\qquad v\le3m.
```

Each chain has incoming value one and outgoing value zero. A drop requires one true literal in its interval. A rise is always allowed. The construction thus projects exactly to $G$.

Fix any solution of $G$. Any two primary positions can be prescribed in any way.

* A share prescription sets one share. A single chain prescription needs one true literal from a prefix or suffix of length at least two.
* For two chains needing such literals, choose different share positions, possible even on overlapping sets. A single external share prescription likewise leaves a different position available.
* Two prescriptions in one chain need either one drop in a nonempty interval or two drops in disjoint intervals. The share positions are all distinct within that chain.

This fixes at most two shares in total. Complete the required parities, then put the drops at the chosen true positions. All unprescribed chains can also be completed since every long clause is true.

Distinguish a subset $J$ of the primary positions. Include every share. For each source clause, mark four of its 64 chains, one for each possible combination of first and last entries of the excluded nine-bit tuple. Include the **first chain variable** of each marked chain in $J$. Thus $`|J|=3v+4m`$. Once the actual shares are fixed, one of these four chains has first and last literals both true. Its six private bits can independently of other chains be set to all zeros or all ones. Consequently one bit per source clause can be varied inside $J$ with fixed shares.

## Make one changed bit reveal the protected positions

Use $k$ free bits $R$, called masks. For each nonzero index $u$ of $k$ bits, include exactly one position $`L_u= u\cdot R`$. The standard basis positions are the free bits themselves. Obtain each remaining form by XOR of the lowest set bit's form and the complementary nonempty part. An XOR equation on three sites is its four proper clauses.

The set of **triggers** consists of the $n$ primary bits and the $k$ free mask bits. For every trigger $i$, protected primary $`j\in J`$ at a different position, and $`d\in\{0,1\}`$, include a position of the form

```math
       Z_{ijd}= (X_i+d)X_j + L_{u(i,j)} .
```

Here $X$ denotes the bits of the whole block. The offset is a public linear form of the masks. These positions can be realized using only proper ternary clauses, with all intermediate values uniquely determined.

1. Give each unordered pair of different primary sites meeting $J$ its own nonzero $u$. Choose $k$ as the bit length of the number of these pairs, so $`2^k=O(n^2)`$. Include the two primary bits each XORed with $`L_u`$. Take the majority of those two masked bits and $`L_u`$, negating the first masked bit if $d=1$ for its direction. This computes $`Z_{ijd}`$ by the identity

```math
         \mathrm{maj}(p+r,q+r,r)=pq+r .
```

When both directions are needed, share the product for $d=0$. The group therefore has two or three outputs. A majority relation is six clauses, one for each pair of inputs and common value, forcing the output to that value when they agree.

2. For a mask trigger $`R_t`$ use $`R_s`$ as offset, with $s$ cyclically next after $t$. Now the first majority input before its optional negation is the already present form $`R_t+R_s`$. The second is $`X_j+R_s`$, and the third is $`R_s`$. Include both outputs. A repeated masked primary always uses the same position.

There are $`O(n^2)`$ positions and clauses. A primary word and mask word determine the entire block. The [construction and extraction](../experiments/recovering_a_source_word_from_one_unary_change.py) retain indices for this proof and for the reduction from SAT. The [safe-choice procedure](../experiments/choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations.py) receives none of these indices.

## No escape through an auxiliary pair

After fixing the primary word, each remaining position is balanced on uniform $R$. Two such positions realize all four patterns if their XOR is nonconstant over valid primary and mask choices. Indeed for each fixed primary word their two marginal counts are equal, so the counts of the two equal patterns match, and the counts of the two unequal patterns match. It suffices to see each parity somewhere.

* Positions with fixed mask coefficient have the form $`L_u+f(X)`$. Different coefficients give both parities immediately. At one coefficient the possible added functions are zero, individual primary bits, and two or three signed products on **one** unordered pair. The signed products differ by an input bit or the XOR of the two inputs. Each product is nonconstant. It differs nonconstantly from either factor by the four-pattern property. For any third primary bit, set the first factor to zero while varying that third bit.
* A mask-trigger product has coefficient $`e_s+X_j e_t`$ on the masks. It differs from any fixed coefficient on some primary word. For two different triggers, take both protected bits zero. The successor indices differ. For the same trigger and two different protected sites take unequal bits. With the same trigger and site the two polarities differ by $`X_j`$.
* A primary and a masked position realize all four patterns by conditional balance. Primary pairs were checked above.

These arguments hold over extensions of **any fixed true assignment** of $G$.

Use two independent copies of the whole block. For each copy take one primary share as its key. As in the [legal history](when-every-pair-repair-has-to-give-a-whole-sat-witness.md), choose the least twice-square target size covering the active count and the source rows. Give each dummy two implications, one to each key, then forbid both keys being one. All dummies end at zero. The full graph is again the active clique minus the key edge. Every appended pair is eligible at its step for every fixed logarithmic peeling schedule at large enough size. There are still exponentially many earlier Boolean completions per full pair pattern before the last release, sufficient for any fixed polynomial bank. The source need not be true for the earlier completions.

For a live source, if both selected sites are in one copy set the other key zero. For a cross pair there is at least one unrequested key, which can be set zero together with the requested bit in that copy. Thus **every eligible trial is genuine**, even if we prescribe the underlying source solution separately in each copy.

## Extract without seeing a solution

Consider a list entry giving unary tables $`f_\ell`$ on the coordinates. Suppose this entry maps some genuine input $X$ to another genuine word $Y$ with at least one change. The dummies are fixed. In at least one block a trigger $i$ changes, since the other positions are determined. Guess the block, $i$, its old bit $d$, and the old and new masks $R,S$. For $`j\in J`$ with $`j\ne i`$ the old product bit was exactly $`L_u(R)`$. The new factor is one. Therefore

```math
                  Y_j=f_{Z_{ijd}}\big(L_u(R)\big)+L_u(S).
```

If $j=i$ take $`Y_j=1-d`$. The right sides contain no unknown solution bits. Decode the original variables from the protected shares. Check each candidate against $G$. There are at most $`4(n+k)2^{2k}`$ guesses per list entry. With $b$ exceptional output positions one can guess their new values, replacing them by constants at cost $`2^b`$. It also suffices to guess a polynomial-size list of possible exception sets if the rule supplies such a list. Signed renaming conjugates unary tables to unary tables.

Thus a polynomial list as in the search consequence, usable on every live constructed call, gives a deterministic polynomial SAT witness algorithm. On a dead input stop at the live polynomial clock and reject if no word verifies. This argument only uses one successful nonidentity change. It applies in particular to a procedure claiming that its list can repair every threatened solution, since a real one is always threatened. It does not apply to an implicit list with no polynomial enumeration bound.

## Count the repairs on a single input

Fix a live source, a proposed eligible pair and a pattern. Take any solution with that pattern, and keep its shares and masks fixed. Each requested bit involves at most two primary variables in the formula for its **value**, regardless of the number of gates used. Discard the at most four source clauses whose private chains include one of those primary variables. In each block retain a set of $`h=\max(0,m-4)`$ other clauses. For each retained clause independently vary its marked chain with both end literals true. Recompute the derived coordinates. This gives a Cartesian product of two $h$-bit strings of threatened solutions. The protected primary coordinates in a block determine its string.

Choose a successful repair for every member of this product. Record the following data.

* Keep the entry index, a changed side, a changed trigger there and its old bit.
* On that side, for exceptional protected coordinates record **old** values. For the other exceptional positions record **new** values. For constant unary outputs on protected coordinates also record old values. Use a fixed order per entry and side. This takes at most $`b+c`$ bits.
* Keep the whole string on the other side.

The old masks are fixed throughout. The records give the new masks and the new product bits required by the extraction identity. Indeed every required product is outside $J$ and its old value is known. Thus we get the new protected bits, even when the trigger was a mask. At ordinary nonconstant unary positions we invert the update. All other old protected bits were recorded. We now know both strings. The encoding is injective and

```math
                 2^{2h} \le 4M(n+k)2^{b+c}2^h .
```

This proves the bound. The list can be chosen specifically for the pattern and need not work on any other threatened cell. Exceptions must be designated per entry. Choosing arbitrary exceptional positions separately for every solution would cost additional information. An unlimited number of constants can defeat the counting argument, for instance by storing an actual solution. The preceding search consequence still applies to such lists.

## Public signed permutations attain the linear order

Flipping one free mask complements certain ordinary mask forms and masked bits. Products on two primary sites just acquire the offset change. For the products triggered by that mask, swap the two output polarities at each protected site. This uses exactly $`|J|`$ transpositions and leaves the keys fixed. Its action on every affected majority gate is a renaming of its signed six-clause definition. A mask form whose sign changes can be used in an eligible pair. On any threatened solution that coordinate changes, so the pair is repaired.

The [reader](../experiments/choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations.py) finds such a move without a name map. It receives the decoded clauses with their history, and the eligible graph or a lookup returning any neighbour of a nonisolated vertex. There is also an `as_given` adapter to the signed program. Computing the eligibility lookup from the full graph costs polynomial time.

1. Look for six-occurrence leaves describing total functions of three other sites. Group leaves with the same three inputs and distinct truth tables modulo negation. On these instances exactly the majority outputs qualify. Each primary occurs in more than six clauses of the masked sums alone. Other internal sum variables have counts divisible by four, and the keys, history and dummy sites introduce no extra leaves.
2. On each remaining scope require sign changes that stabilize its set of excluded tuples. At a group of leaves require the input changes to permute its truth tables up to negation. These are translation stabilizers, hence binary subspaces, found by enumerating at most eight translations per scope. Intersect by binary elimination. For any proposed shift, the signed action on the grouped outputs is now determined. The procedure checks the entire clause set under the candidate permutation and requires a direct sign change at one of the two selected sites. On unrelated formulas the search may decline.
3. In the construction all primary sign changes are zero, since each primary occurs on a private chain scope with just one excluded tuple. All dummies are fixed by the history. The XOR gates determine every other nonleaf shift from the $`2k`$ mask shifts. All such shifts work. Among the two-output groups a swap is a linear functional of this vector, since swapping two elements has order two. The groups for a primary product never swap under a mask shift. The distinct nonzero functionals are exactly the $`2k`$ individual mask changes. For each of these there are $`|J|`$ groups. The reader evaluates the functionals on a recovered basis, joins equal ones, and solves to turn on just one. Leaf groups of size three on these instances only change signs. Therefore exactly $`2|J|`$ output sites read another position. On an arbitrary input the routine bounds this optimization by a logarithmic number of basis vectors and can still try individual basis elements.

This procedure uses polynomially many finite truth-table comparisons, bit operations and whole-clause checks. A malformed or uncertified candidate never becomes an exclusion. The explicit family could of course also be handled by its particular generating labels if given. The public test avoids that assumption.

## Checks and unresolved step

[Replay](../experiments/checking_the_scope_of_one_coordinate_at_a_time.py) from the root with

```sh
python3 -B experiments/checking_the_scope_of_one_coordinate_at_a_time.py
```

The [first code](https://github.com/amcnamara/__research/commit/b6c038938) took an arbitrary recovered basis element. This made 65 and 117 swaps in the two large tests. [Choosing one swap class](https://github.com/amcnamara/__research/commit/ffcfd1611) reduced both to 13. The archive replay at [604faf99a](https://github.com/amcnamara/__research/commit/604faf99a) gave the following results.

* Use four primary bits with one proper ternary clause, all four protected. The 71 positions of one copy had 112 words. Each pattern on each of 2,485 pairs occurred at least eight times. There were 5,922 distinct nonzero XOR changes, with at most eight starting words per change. Both reversible unary updates and constant tables passed the recovery identity at all 43,520 changing triggers of ordered pairs of distinct words. With two copies both signed shuffles used four transpositions.
* For the full share construction on one source clause there were 393 primary positions, 448 primary clauses, 13 protected positions and 13 free mask bits in each copy. All seven source assignments passed the marked-chain test. There were 256 further sampled two-position extensions. Each block had 29,224 active sites. At 273,800 targets the reader received 273,248 source rows and 430,705 history clauses. On signed shuffles 37 and 38 it chose to forbid zeros at positions $`(2,31)`$ and $`(3,66)`$, with 14,202 and 14,009 direct sign flips. Every chosen pair had all four patterns demonstrated by actual full words. All source rows and chronological bans were checked both before and after each change.
* In the small case the eligible edge list was explicit. In the large case the lookup used the variables present in the source rows and the one edge excluded by the final ban. The transformed source and history were tested at the decoded Boolean interface. These runs did not expand the much larger signed strip with private auxiliaries. They do not benchmark its acquisition cost.

[UnaryRepair.lean](../lean/UnaryRepair.lean) checked `majorityBit`, `reconstruct` and `determined` without axioms. The finite counting theorem `price` used `propext`, `Classical.choice` and `Quot.sound`. Replay used Lean 4.19.0 with trust zero and warnings as errors, with Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The formal counting argument assumes the gated identities on valid words, the fixed masks, the protected readout and the record for each input. The construction of those records, their bit lengths, the robust transformation and the recovery algorithm are argued above.

The signed permutation supplies a witness for a restricted positive case. It leaves the decisive problem open. Given clauses without this structure, choose a prohibition that keeps a solution whenever one exists, even if the solution set has no accessible change. No class implication follows from these checks.
