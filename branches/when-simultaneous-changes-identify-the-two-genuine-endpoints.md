# When simultaneous changes identify the two genuine endpoints

Can the [affine escape from the shift test](when-every-wrong-address-survives-all-fixed-changes-to-a-word.md#an-affine-update-gets-through) be found without the layout, or even without knowing how to implement the change? Here is a sufficient condition on the original signed clauses. It uses the promise of **two real words**, applies before reading any measured value and allows auxiliary changes with unknown coefficients.

## Count available changes at a real word

Take a conjunction of local Boolean tables and binary affine equations. For example group a signed ternary print by unordered support, intersecting the allowed patterns of all its clauses. Pull out affine tables as their linear systems. The rest of the tables may overlap arbitrarily. An inessential coordinate is one whose value does not affect membership and may be dropped.

Test a proposed trigger, a conjunction on a bounded number of sites. Consider an actual satisfying word on which the trigger holds. Hold some named positions, including the trigger, fixed. Designate a set of ports $P$. Require the essential positions of every remaining nonaffine table to be held or in $P$. The other positions, denoted $I$, can be moved subject only to the affine equations. Let $B$ be a row basis for the projected constraints on **changes** in $P$. Thus, if the homogeneous equations after freezing the held positions are $`A_I d_I+A_P d_P=0`$, then

```math
                 B d_P=0 \quad\Longleftrightarrow\quad
              \exists d_I,\ A_I d_I+A_P d_P=0 .
```

Compute this by binary elimination, using the rows $`w A_P`$ with $`w A_I=0`$. It is important to eliminate the intermediate prefixes. Freezing one of them on the wrong side of a measurement can destroy the change.

Suppose there are $b$ independent change bits $e$ on the ports. In detail, give an injective linear map $`e\mapsto d_P`$ that can depend on **the actual word**. Give also linear conditions $`C e=0`$ under which every such change preserves all the nonaffine tables. The checks below make this a public certificate even when the values needed for the map are unknown. Write $`r=\mathrm{rank}\, B`$ and $`q=\mathrm{rank}\, C`$. There must be at least

```math
                   2^{\max(0,b-q-r)}
```

distinct satisfying words with the trigger. Indeed, restrict to $`\ker C`$, then impose the projected equations on the image. This loses at most $r$ further dimensions. Fix a lift for each surviving change and apply it to the **same** real word. Distinct changed ports already give distinct words. No algorithm needs that word, the unknown slopes, a distinguished changed site, or a sampler for the lifts.

On a genuine pair, $`b-q-r\ge2`$ rules out the trigger. A true unique old source needs only $`b-q-r\ge1`$. One can also use the latter threshold for a pair if both endpoints are known to differ outside the movable positions. Without this information one independent change could be exactly the [endpoint swap](when-every-wrong-address-survives-all-fixed-changes-to-a-word.md#which-inequalities). For example the two constant words allowed by equality along a chain have a common one-dimensional translation space.

This argument uses a conditional symmetry. [Conditional autarkies, Definition 2.3 in SAT 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.8/LIPIcs.SAT.2026.8.html), fix a partial solution touching only satisfied clauses once the condition holds. Here the changed values can vary with held bits and arbitrary unknown chain states. The [earlier direct literal repair comparison](what-one-safe-literal-substitution-would-have-to-find.md) requires a proposed map sending one assignment to another. For this test a rank upper bound on the constraints on **all** changes is enough.

## Obtain local periods by inspection

Here is a concrete check with a signed literal trigger. Find distinct owner bits $y$ and disjoint output names $z$ in the ports. Suppose each output has one owner and the signed equivalence $`z=h\land y`$ is certified for a held signed name $h$. Check the three forbidden patterns $`(h,y,\neg z)`$, $`(z,\neg h)`$, $`(z,\neg y)`$ using full triples and projections of signed tables onto pairs. The expression lists the literals that cannot be true simultaneously. The same owner may have several outputs.

Change each $y$ by its own bit $`e_y`$ and each of its outputs by $`h e_y`$, where $h$ denotes the truth bit on the actual word. Complementing a printed name preserves its displacement. In particular, these are linear changes at each real word and the owners make the map injective. No values of owners or masks have to be recognized. This works also with different held masks at the outputs.

For each remaining nonaffine table inspect its scope, held mask and trigger names, and owners of outputs there. Enumerate these constantly many bits. On each setting consistent with the trigger, the signed equivalences used there and the original table, require the changed pattern still to be accepted. The allowed local $e$ form a binary subspace. To see this fix the held values, including the values of the masks. The changes are translations preserving the indicated local set. They preserve the equivalences themselves. Containment is equality by finiteness, so composition adds translations. Intersect these spaces over held values, write equations and stack them to get $C$. This test depends only on the printed input.

It is also possible to use any other change family for which a bounded local enumeration certifies the indicated linear slopes and preservation. Even when a slope rule needs a different local period calculation at each real word, an upper bound on the rank loss suffices.

## What this buys on the power family

In the [false activation construction](when-every-wrong-address-survives-all-fixed-changes-to-a-word.md#the-component), take all free fillers as owners, with their declared products, and hold all other nonlinear inputs. Assign activation one for the test. Every clamp now allows either value. The product periods cost zero additional rows. Even if one holds **every** individual raw exit fixed, the $R$ measurement rows cost at most $R$ dimensions. Internal chain values can be recomputed by successive XORs. All later values, including the array, stay fixed except for copies that track the changes. The number of fillers exceeds $R+1$. Hence the activation must be zero.

This construction can have many independent such components, provided each component has more than $R+1$ fillers. The test may be applied to them one at a time. If the only other old sites are pinned or determined by propagation, the old source can then be filled. A sufficient acquisition condition is that the certified groups are recognized by the table tests above, the indicated XOR and copy gates survive among the affine equations and the rest of the signed input completes by local propagation after a bounded number of extra choices. This is a condition to check, not a promise on every allowed old formula.

On a generating-side test one may use the known component partition and recover every measured bit by actual evaluation of the uniquely determined source. On the public side try polynomially many suggested trigger and owner lists, using only verified exclusions. After propagation enumerate up to logarithmically many bits when needed, always checking full assignments in the initial clauses. Stop only on two distinct verified words or a declared failure. There are polynomial costs for the table operations, sparse or dense elimination, the number of proposed lists and the final search. Use a fixed cap on the number of trials on arbitrary inputs. Having both words gives a separating parity at one position with certainty. The [uniform comparison](recovering-the-old-word-from-shifted-address-pairs.md) would need a guarantee on general instances.

## A public recovery on the very same print

The [reader and verifier](../experiments/recovering_the_genuine_signed_address_from_simultaneous_periods.py), `5f7d869f6`, call the [signed table, guard guess and propagation routines](../experiments/a_short_public_key_for_the_genuine_signed_pair.py) from `c732d6876`. That [key calculation](one-more-degree-on-two-signed-lists-can-select-the-genuine-pair.md) freezes the nonlinear positions remaining after removing selected scopes. Here no constraints are dropped. The new test **allows changes of nonlinear positions** and bounds their joint constraints without knowing the mask. The only arguments to `read` are the arity and the list of signed clauses.

We regenerate exactly the `fde560f68` print with 2,412,444 positions and 9,821,001 signed clauses. Look for literals with at least 64 binary exclusions. Look among their neighbors for repeated AND pairs certified as above, then for at least 32 owners with two outputs each under a common trigger. These cutoffs select trials, not conclusions. The reader finds 106 candidate anchor names and 757 repeated input pairs at the initial filter. One group remains. The trigger is the negative literal on 2,266,092. Its mask is positive on 203,943.

* The group has 117 independent owners and 234 outputs. For all 819 nonaffine scopes with essential group inputs or outputs the local test admits every change. Thus $q=0$.
* Projecting through 2,222,160 interior pivots leaves rank 35 on the indicated positions. With the trigger true there would be at least $`2^{82}`$ words. Consequently the positive literal on 2,266,092 holds in both real words.
* After this inference, the trial of 1,665,287 as a signed literal for the small outer guard leaves a choice on 28,171. Trying both bits there and propagating yields two complete words. The verifier checks every row and compares the recovered pair with the original endpoints. Thus position 28,171 itself is a separating parity.

For the [proposed-address score](recovering-the-old-word-from-shifted-address-pairs.md#check-of-the-receiving-comparison), the generating side can compare the recovered difference on diagonal positions with each proposed one. This equality test scores one at the true address 6 and on four of 32 independent uniform choices, giving a difference of $`7/8`$ on this print. The reader never receives those diagonal indices. The count includes the two free suffix bits. This is the same reduced example in which every proposal admitted all fixed changes in the moment test. No lower bound on the frequency of these groups for general inputs is known here, and the success rate on this one input does not establish the class comparison.
