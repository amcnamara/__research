# Choosing a prohibition that really removes a solution

A deterministic rule using the clauses can safely drop an **attainable** pair pattern, even when all four patterns on its chosen pair are genuine. The test below works at a [promised call](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) containing an arbitrary SAT instance. On that family it survives three challenges at once.

* Every trial on every eligible pair survives repeated affine consequences, even combining two more ordinary clauses per block in each inference.
* A single [propagation overwrite](when-every-pair-repair-has-to-give-a-whole-sat-witness.md) on **any** eligible pair would already give a SAT witness by four completion tests.
* The procedure receives the signed rows and history with no labels for the embedded problem, the blocks or the solution. It has a polynomial clock even on an empty instance.

The result applies to one call. Copying one part onto another need not remain possible after more prohibitions. A single extra clause below already makes the procedure decline. The deterministic search requirement in [FIND](../OBLIGATIONS.md) is still open.

## Public procedure

Use the Boolean clauses $F$ and the binary history $A$ recovered as in the [first test](when-every-pair-repair-has-to-give-a-whole-sat-witness.md). Set $`\Gamma=F\land A`$. A signed copy $\theta$ assigns each position a constant, an input coordinate or its complement. The following certificate is sufficient.

1. Substitute simultaneously in every clause of $\Gamma$. Each image is true by a constant or a complementary pair, or reduces to a clause of $\Gamma$.
2. The chosen prohibition maps to true.

Then applying the same copy to **any** solution gives a solution obeying the ban. One can check the certificate by literal lookup. The answer returned to [the caller](../experiments/keeping_one_solution_by_deleting_a_single_pair_pattern.py) consists of just the pair and the two values.

This uses the substitution idea of [Buss and Thapen, LMCS 2021, v6, Definition 1.13 and Example 1.14](https://arxiv.org/pdf/1909.00520v6#page=8). For the usual substitution-redundancy check, further specialize the input to the offending pair values. The surviving image clauses are then already in the restricted antecedent. A full automorphism is unnecessary. [Ivrii and Strichman, FMCAD 2021, long version v2, Proposition 1](https://arxiv.org/pdf/2103.10267v2#page=4) transport an **implied** conflict clause by an isomorphic copy of its antecedents. Such clauses preserve every solution. The test below maps a weaker block into a stronger one and certifies preservation of existence even when a solution is lost. These are comparisons of applicability. Priority of the construction and the particular search is open.

[The implementation](../experiments/choosing_a_safe_pair_by_copying_part_of_the_actual_clauses.py) searches as follows.

1. Group clauses of $F$ by scope. Recognize a parity triple by the four excluded assignments of one parity. For the two endpoints of the last prohibition, take their components through parity triples, stopping at sites incident to at least four such triples. Check that the interiors are disjoint, of equal size and have the same boundary.
2. Give the roots the same distinguished colour, each common boundary vertex a separate colour, and the other interior positions a common initial colour. Repeatedly refine by the old colour and the multiset of incident triples of colours. Try the correspondence of equal colours only if each interior has exactly one vertex per final colour and the two colour sets agree. Try both directions.
3. Solve for flips in the copy by binary elimination. A triple requires a parity of flips. A singleton prohibited tuple specifies the individual signs. The last history clause must become tautological. Set pure history-only positions to satisfy their history literals. Check both certificate conditions from scratch, including earlier history, on an eligible matched pair. Failure is inconclusive.

The partition refines strictly until it stops, so the number of rounds is at most the number of positions plus one. Sorting multisets, elimination, membership in the supplied core and direct validation are polynomial. There is no search over permutations when colours tie. `decoded` takes the source history. `as_given` uses the previous signed recovery and unary request table. The rule does not consult the earlier completions, though they can be supplied.

## The test family and the one-way copy

Use the previous construction of the two keys $`a,b`$, four hubs, master blocks and two triples per occurrence with private senders $`y,z`$ and constants $`p,q`$. Here **all** blocks use the [same 128 positions and 112 XOR triples](../experiments/testing_a_pair_copy_when_every_affine_trial_remains.py). The first four positions are the shared hubs and the fifth is the port. A mask is one ordinary clause on three private positions. The source file displays a list of 48 masks. Use the following counts of initial masks.

| Block | Mask count |
|---|---:|
| First and second keys | 28 and 27 |
| Master, intermediate and occurrence | 0 |
| Private constants on occurrence triples | 48 |

The parity equations initially have zero right sides. The five distinguished positions may be specified freely. All 48 masks together leave only the zero word. Thus $`p=q=0`$ at every occurrence and

```math
                   x+y+p=y+z+q=0 \pmod 2
```

gives $`z=x`$ for each master $x$. Every solution projects to the original $G$. Every satisfying assignment of $G$ extends with all hubs and both initial keys zero. Complement $b$, optionally complement all active bits, and impose the previous history, ending in $`\neg a\lor\neg b`$. An arbitrary further signed permutation is allowed if made on all occurrences including history. No other full-pair or list premise changes. In particular every live prefix through the indicated call still has at least $`2^{N-4}`$ earlier targets per pattern of every full pair, with $N$ active sites.

There is an evident copy before the changes of names. Replace the second key block by the first with the relative flip at $b$. Set the dummies zero. The key clause becomes tautological. Every image of a copied scope is an old scope carrying the required clause, since 27 initial masks are included in 28. No other row outside history uses the interior of either key block. Reversing these two roles would require a missing mask.

The solver actually recovers a correspondence on every such presentation. In the parity part, each block has degrees two or three before gluing. Each shared hub has degree at least four, even with just two blocks. Deleting the hubs leaves each key block connected. With the hubs individually distinguished and the port marked, the number of colours in one copy under the indicated refinement is 16, 76, 128 after one, two and three rounds. The correspondence is unchanged by relabeling or arbitrary flips. The intended polarity is one solution of the resulting linear system and **every** solution of that system passes the clause test in the indicated direction. Among matching interior pairs only the two keys are ineligible.

After fixing all five distinguished positions to zero before signing, the first block has 13 possible words and the second has 21. Both sets contain zero and span all eleven private dimensions of the parity code. Every nondistinguished position varies on both sides. The two private choices are independent, even after choosing any genuine extension of the rest with these hubs and keys. Consequently every matched eligible pair has all four genuine patterns on **every live source** in this family. The selected prohibition removes some of them. The copy leaves only the two patterns of one parity on that pair.

## Why every pair trial survives an affine test

Give the competing test all parity equations, the two trial bits, any previously derived affine constraints and arbitrary access to the occurrence clauses of $G$, the two extra parity checks per occurrence and the history. In each round let it also pick **any two masks in each block**. It may infer any binary-field affine constraints valid on the resulting set of words, retaining affine consequences from preceding rounds. The two masks can change every time. We show that it cannot infer a contradiction. This even grants the partition into blocks. The argument imposes no efficient way of computing all such consequences on arbitrary inputs.

Construct a nonempty affine space $W$ depending on the pins. Every step of this process leaves $W$ in the affine relaxation. To construct it, first undo the known sign changes for the analysis. Use the five distinguished positions as the boundary of each block. Within a block, with the boundary fixed, each private coordinate is an affine form on eleven free bits. Write its linear part as $`v_i`$. These vectors are all nonzero. With the boundary free all 128 coordinate forms are distinct and nonzero.

**Choosing the boundary.** Two private pins on different blocks give no conditions on the boundary. Two in the same block can impose one condition only if their private forms coincide. In that case their sum is a nonzero linear form on the five boundary positions, so its required value is attainable. A private pin together with a boundary pin leaves only the latter to impose. It remains to handle two boundary pins.

Take the hubs and initial keys freely, the masters $x$ freely, and all $`y,z`$ independently, defining $`p=x+y`$ and $`q=y+z`$ in the binary field. These are distinct nonzero forms for every distinct boundary site, counting a shared hub once. Two pins on them are consistent. At most two occurrence sites $z$ even enter the equations being pinned. Each source clause has three private occurrence sites. Give one untouched site in each clause the value making that clause true. The remaining unpinned key can meet the history whenever one key is prescribed, since pinning both keys is ineligible. Set dummies zero. For the single nonzero boundary equation arising from two private pins, the same argument applies since it uses hubs and at most one other boundary site. This step is only constructing an affine space for an inference test. In particular the constants $`p,q`$ need not have their genuine values.

**Private spaces.** In each block a mask has three independent private linear parts. Let $L$ be their three-dimensional span. Two mask spans meet in dimension at most one. Let $T$ be the span of the linear parts of the private pins in the block. If some mask has $`\dim(L\cap T)=2`$, then $T$ has dimension two, lies in $L$ and this mask is unique. Its remaining rank is one. Choose the remaining bit to satisfy the mask and enlarge $T$ to $L$. All other masks now have rank at least two modulo $T$. If there was no such mask, each already had rank at least two. The private affine space has dimension at least eight. Taking the product of these spaces at the fixed boundary gives $W$.

One more finite property of the template is important. For every choice of at most two private pinned positions and the above possible enlargement, the remaining masks of rank two have **distinct** linear spans in the quotient. The file checks this even with the full list of masks. If some masks are omitted, the only further case is that the unique mask responsible for an enlargement is omitted. Then one can still perform the same enlargement by satisfying it voluntarily.

**Two masks.** On the remaining private space a mask of rank at least two rules out at most a quarter of the points. One such mask leaves a spanning set. Two can cover an affine half only if both have rank two and their excluded sets are disjoint quarters partitioning that half. Two disjoint affine hyperplanes inside the half would have to be parallel. Their spaces of linear forms would then coincide, excluded by the finite property. Therefore the points obeying both masks still span the whole private affine space. This argument is uniform in all offsets. Products of nonempty spanning sets span the product, as one can vary each factor from a fixed point while holding the others fixed.

Consequently the current trial, parity, history and external clauses, **together with** each new choice of masks, admit a subset of $W$ spanning $W$. Induct on the number of inferences. Any affine consequence at the next step holds everywhere in $W$. In particular the test never derives inconsistency. This applies to every eligible pair and pattern even for a dead source. It concerns tests that retain affine consequences. Retaining arbitrary nonlinear consequences, splitting into more trials or using the entire list of masks at once changes the question.

## Overwrites and other ways around the example

The [propagation witness argument](when-every-pair-repair-has-to-give-a-whole-sat-witness.md) uses only incidence girth at least ten, boundary distances at least six, connectedness of the XOR primal graph after deleting any three vertices, and the ability to complete any two values on each triple locally. All hold for the new blocks including their masks. In the girth argument a mask is an ordinary triple internal to a block. Thus the same $`N-2`$ bound and four-test extraction apply. The old matching upper bound uses an extension with opposite keys, which exists for each live source.

With the partition in hand, the key blocks alone are also small enough to enumerate over the common boundary and private assignments. The example puts no lower bound on that approach. More generally a syntactic one-way copy is only a sufficient condition. For a direct failure case, add the 29th mask to the 27-mask block, keeping the other block at 28. The all-zero word before the key flip still works. Neither possible direction in the implemented rule passes, since the refined correspondence is unique and each side has an unmatched scope. This changes no incidence or private-span premise of the affine test.

## Reproduction

```sh
python3 -B experiments/testing_a_pair_copy_when_every_affine_trial_remains.py
lean +leanprover/lean4:v4.19.0 -t0 -DwarningAsError=true lean/SafeLiteralCopy.lean
```

The Python tests check the block templates, elimination and ranks, all $`2^{16}`$ parity words before fixing the boundary, and the 7,627 private sets of at most two pins. For the 7,503 size-two sets the private span had dimension one on 14 sets, two without enlargement on 7,233 and two requiring enlargement on 256. The rank-two quotient spans were pairwise distinct throughout. The two-key controls have 252 active positions and 31,625 eligible pairs. Direct single-mask affine closure after a pin pair gives these counts.

| Mask counts | Trial outcomes at codimension two | At codimension three | Refutations |
|---|---:|---:|---:|
| 48 and 48, each opposite sign | 125,198 | 1,302 | 0 |
| 28 and 27 | 125,321 | 1,179 | 0 |

Codimension is relative to the active parity space with dummies zero. This direct scan takes one residual clause at a time. The simultaneous two-mask result uses the quotient check and the proof above. The first line forces opposite unique active assignments on equal relaxed histories. Both 250-bit propagation witnesses pass. The second line checks four actual solutions at the returned pair under each signed permutation and two surviving patterns after applying the computed copy. One more row produces the decline described above. With all eight possible source clauses on three bits, or just the last seven, the procedure still returns a certified copy on the respective 12,528 and 11,040 active positions. The first is dead. On the second a lifted word and its image pass every decoded clause. The tests supply the exact eligible edge predicate in the two large cases, and the full list in the small cases. As in the previous note they do not expand the enormous optional strip.

[Lean 4.19](../lean/SafeLiteralCopy.lean) checks `SafeLiteralCopy.preserve` without axioms, including signs, constants, tautologies and clause containment. `SafeLiteralCopy.fill` uses only `propext`. It checks the local spanning argument constructively in the following form. Pick two independent forms of the first mask and one of the second independent of them. On the half satisfying the chosen second literal, all values of the first two forms occur. Three good corners fill the fourth by ternary XOR. One point on the other half obeying both masks then fills the other half. For the rank conditions here the choices exist by distinctness in the rank-two case. On the other half, make a second independent literal of the second mask true, and choose a form from the first mask outside the span of those two to make true as well. The independence and graph tests, algorithm, complexity and overall argument are outside Lean.
