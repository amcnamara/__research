# When permuting every site cannot repair one pair

The [earlier repair](how-many-bits-must-read-a-different-site-to-repair-a-lost-solution.md) needed many sites to read other bits. A signed permutation still sufficed. Consider giving a [safe pair chooser](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) any polynomial list of signed permutations of the Boolean target positions. Can such a list always justify at least one prohibition? Here is an obstruction for **every** eligible pair, together with an efficient way around it using only literal substitutions. The problem of choosing a safe prohibition in general remains open.

## Cost and answer

A repair entry assigns each output a constant or a signed input literal. Let $u$ count the input sites it never reads. Multiple reads of a site are allowed. The list can be chosen with full knowledge of the source, releases, history, earlier examples and the proposed prohibition. The choice of entry may depend arbitrarily on the *entire threatened solution*. The list covers the prohibition if every genuine target word with the forbidden values is sent by at least one entry to a genuine word avoiding them. We impose no efficient test for choosing the entry.

For every sufficiently large even $q$ we give promised calls on $`H=2q^4`$ targets. They can include a transformed arbitrary proper 3-SAT input. They are live precisely when that input is satisfiable. On live calls every pattern of every eligible pair is genuine.

* If each entry leaves at most $`q^2/100`$ inputs unread, the length $M$ of any covering list satisfies

```math
          M\ \ge\ (4096/4095)^{\lfloor q/1200\rfloor}.
```

This includes permutations with any sign changes, even ones moving **every** bit. The lower bound is superpolynomial in the actual program size since the signed print is polynomial in $q$.
* A deterministic polynomial procedure gets a valid prohibition and one covering substitution with exactly $`q^2/2`$ unread positions. A whole-clause check only needs direct matches, tautologies and single binary resolutions. Thus the optimum worst entry of a polynomial list has cost of order $`\sqrt{H}`$.
* The number counts input names before equality elimination. After identifying equivalent names a single symmetry suffices. The [reader](../experiments/choosing_a_safe_pair_by_reusing_one_copy_in_each_chain.py) finds the needed exchange on the given rows. An arbitrary change of encoding could also affect this cost.

The comparison with [Simplify, Order, Break, Repeat, SAT 2026, Section 2.1 Definition 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.4/LIPIcs.SAT.2026.4.html) is at the decoded source plus history. I grant the substitution redundancy test there. The upper construction finds a witness for that test. The lower permits any justification of the semantic repairs, including a different entry for each threat if enough are listed. It has no implication for proofs after other clauses are added or removed.

Searching for bit permutations with independent tampering brought up [Agrawal, Gupta, Maji, Pandey and Prabhakaran, ePrint 2014/841, Theorem 1](https://eprint.iacr.org/2014/841.pdf#page=7). Their existence statement covers bitwise maps followed by a permutation. Non-malleability at the message level allows the same decoded message. Here a change of valid word preserving the hidden source assignment is already enough. This led to testing agreement on *words* and including the possibility of copying a site twice. I have no general novelty determination.

## Make all eligible choices genuine

Use three groups of $q$ root bits $`p_i,y_j,z_k`$ with indices modulo $q$. For each ordered pair $`(i,j)`$ put one majority on

```math
                (p_i,y_j,z_{i+j}).
```

Each root occurs in $q$ triples. Two roots in distinct groups determine a unique triple. Index the triples by

```math
        e(i,j) = 2\big(iq/2 + (j\bmod(q/2))\big)+\lfloor 2j/q\rfloor .
```

Represent the majority by a chain of $`q^2+2+e(i,j)`$ Boolean positions. The binary history includes implications in chain order. The source contains the usual six majority clauses using the **first** bit. For example each pair of true inputs forces that bit true. It also includes two clauses forcing the last bit to imply the first, one with $`p_i`$ and one with its negation as third literal. All positions in a chain agree on genuine solutions. The closing implication goes in the source because it could not be added as a prohibition on a still full pair.

Reserve two of the $p$ roots as keys. On nine others include three disjoint positive clauses of length three. If desired put the [primary construction with three shares and private chains](how-many-bits-must-read-a-different-site-to-repair-a-lost-solution.md#primary-variables-that-can-realize-any-pair) on other $p$ roots. Allow at most $`q/200`$ roots for all these uses together. It suffices to take $q$ linear in the original size with a large enough constant. With any fixed solution of the source SAT input, each pair of primary positions realizes every pattern. Give all remaining $p$ roots complete freedom. The source meets the row budget. It takes eight rows per gate, three extra clauses and at most a linear number of rows for the optional input.

Take the unused targets as dummies. This is possible since the used count is

```math
             3q + q^2(q^2+2) + q^2(q^2-1)/2 \lt 2q^4 .
```

After the chain steps let each dummy imply each key. Finally forbid both keys being one. Every dummy is now zero. Before imposing the source, the full pairs consist of distinct active sites except the two keys together and pairs within a chain. The minimum degree exceeds any fixed logarithmic peeling threshold for large $q$. These bans also fit the chronological requirement.

* When adding an implication along a chain, the next site is independent of the existing prefix. Each proposed pair from a dummy to a key is still full since the keys can both be one, and either can be zero subject to the other implication. With all dummies zero the key pair is full until the final ban.
* At every stage all pairs across distinct chains are full. The endpoints of the pending ban see at least one site in each other chain. For every setting of any full pair one can choose a completion, then independently choose a constant value on each untouched chain. There are at least $`2^{q^2-2}`$ such earlier targets, enough for any fixed polynomial bank. The signed release construction supplies their earlier words without solving the source.

Now assume a genuine source solution. Every pair of roots other than the two keys can be prescribed. For one gate and one root, two unprescribed inputs can give the gate its requested value. When one of these is a key the other key can be zero, since this case uses the $p$ input only when the prescribed root lies in the gate. For two gates with no shared root set their $y$ and $z$ inputs to the desired values. If their $p$ input is shared the same works. If a $y$ or $z$ input is shared, give it the requested value of the first gate. Set the other unshared $y$ or $z$ inputs to their respective requested values. Only the second gate can then need its $p$ input prescribed. Thus every eligible pattern is genuine.

## Why an entry with few unread sites loses a local pattern

Fix the proposed prohibition and a genuine assignment with this pattern. Keep fixed the source roots, keys, nine roots of the three extra clauses and at most six other roots touching the pair. Set one of the three disjoint extra clauses to all ones. This is always possible because the requested pair touches at most two $p$ roots. Let $V$ index the remaining free roots. Every setting on $V$ gives a threatened solution by filling in the majorities. This cube suffices for the lower bound.

Fix a list entry with $`u\le q^2/100`$. Let $S$ be the set of cube settings on which it produces a valid repair. Put $`h=\lfloor q/1200\rfloor`$. Take any nonempty subset $T$ of $S$ on which fewer than $`12h`$ more roots of $V$ have been fixed. Here we mean just that all settings in $T$ agree outside the remaining set $B$ of free positions, with $`|V|-|B|\lt 12h`$. I claim that **some twelve positions of** $B$ **miss a pattern**.

Suppose instead that all projections onto twelve positions of $B$ are full. So are all smaller ones. An identity on $T$ using at most twelve free roots therefore holds even when those roots vary independently with the other fixed values unchanged. In particular this applies to the validity of each output majority equation. Each of its four sites reads a constant, a root or a signed majority of three roots. This observation does not use any locality of how the repair entry was prepared.

Call a triple clean when its three roots belong to $B$. At most $`q/50`$ roots are outside $B$ for sufficiently large $q$, so at most $`q^2/50`$ triples are unclean. A clean gate is a nonconstant function on $T$ distinct up to sign from every old site outside its own chain. It depends on all three inputs, and no other gate contains even two of them. These tests use at most six free bits.

### Pin down many gates by copy counts

Discard clean gates as follows, counting **old** chains.

1. Discard any chain with an unread position or with a position read more than once. At most $`2u`$ chains are lost. Indeed, after paying one output for every read input there are only $u$ outputs left, including constants.
2. Discard any chain read by a new root, losing at most $`3q`$ more. No site of a remaining chain can feed a dummy, whose new bit is fixed.
3. Every remaining old chain therefore feeds only new chains. If one output in a new chain reads this old one, **all** its outputs do, since they agree on $T$ and this old value has no other representative up to sign. Each old position is read exactly once. The longest chain has length less than twice the shortest. Consequently the old chain feeds one whole chain of the same length. Distinct lengths make it the very same chain. Its new majority equals its old majority up to a fixed sign.
4. For each new root, list the at most three old roots used by its source literal. Discard triples in which a new root reads a different old root in that triple. This costs at most $`9q`$ triples since each ordered pair lies in at most one triple.

More than $`9q^2/10`$ triples remain for large $q$. In any such triple fix temporarily all other roots read by its three root outputs. Each new root is now a unary function of the corresponding old bit. The majority of these three functions equals the old majority up to the sign of the chain, on all eight settings. Each function must use its input since the majority does. Each must have the chain sign. For instance if two signs differ, making those two old bits equal produces two opposite new bits, allowing the third to decide despite the old majority being fixed. This proves a common sign on the triple on all of $T$.

In each part fewer than $`2q/5`$ roots can have remaining degree at most $`3q/4`$, by counting lost triples. There is a remaining triple with two roots in different parts above this degree since the number of pairs between the two large sets exceeds the number of lost triples. Those two roots and their remaining triples have one common sign $s$. This gives more than $`3q/4`$ roots in **each** part with this sign, all in $B$.

### Pin down the rest by two known roots

Take any root, with old and new values $x$ and $y$. Choose an incident triple whose two other old bits $a$ and $b$ belong to the large sets with sign $s$ and do not enter the literal for $y$. There are more than $`q/2`$ choices before avoiding the at most three dependencies. The new majority is

```math
                 \mathrm{maj}(y,a+s,b+s)
```

in binary arithmetic. As a function of the two fresh bits, it depends on both, even when $y$ is constant. It must be realized by a signed old site since the entry gives a valid output. The comparison uses at most eight free bits. The only possible old site using both $a$ and $b$ is in this very gate's chain. Hence for some sign $r$,

```math
        \mathrm{maj}(y,a+s,b+s)=\mathrm{maj}(x,a,b)+r .
```

Equal choices of $a$ and $b$ give $`r=s`$. Unequal ones give $`y=x+s`$. This also holds on the originally fixed roots. A global complement violates the clause kept at all ones. Global identity fixes every chain and dummy and cannot evade the prohibition. This contradiction proves the missing projection claim.

### Count the lost cube settings

Apply the claim and partition $S$ by the observed twelve bits, then repeat within each surviving part. The twelve positions may differ from part to part. Fewer than $`12h`$ bits have been fixed before each of the first $h$ steps, and at least twelve remain. There are at most 4,095 children at each step. Each final part has at most $`2^{|V|-12h}`$ settings. The successful sets of all entries must cover the entire cube. Thus

```math
               2^{|V|} \le M\,4095^h\, 2^{|V|-12h}.
```

This proves the asserted price with no assumption about overlap between the entries.

## Find one covering substitution

Leave the $p$ roots alone. Translate both $y$ and $z$ indices by $`q/2`$. Triples are exchanged in consecutive pairs of lengths. For each new chain position read the mate chain in the corresponding position, repeating its last site if the new chain is longer. Leave the dummies alone. One position of the longer chain is unread in each pair. This gives $`q^2/2`$ unread positions, and the same number of repeated reads, independently of the answers on the source roots.

This substitution exchanges two corresponding positions within the overlap of paired chains. Forbid a pattern with opposite values at these positions. It is sent to the opposite pattern. Indeed every history implication maps to a history implication or tautology. Every majority row maps to a majority row. The two closing rows on a shorter output chain read the penultimate position of the longer mate. They follow by one resolution each with its last implication, since the third literal is on the unchanged $p$ root. The remaining closing rows map directly. The other source rows and all bans outside the chains are unchanged.

Here is how the procedure finds the map from the public data, without a coordinate key.

1. Inspect path components of the binary history. The first site in a chain occurs in eight source rows. The other end occurs in two. The history orients their signs from first to last. Read off the three signed root inputs from the majority rows with positive output in this orientation.
2. Pair consecutive lengths from shortest upwards. The mate of each root is the unique site common to the mate triples of all its occurrences. Indeed the original triples through a root meet only there, and the translation above maps them to precisely the triples through its mate. This also determines its sign.
3. Find any eligible pair exchanged by the recovered substitution. Take value zero at the first site and the value at the second which makes the new first bit one. Check every transformed clause and the new ban as above. Only a successful check permits an answer. If the syntactic test fails the routine can decline. All steps including the whole-row check cost polynomial time on other inputs as well.

The receiver can supply the eligible edges as in the [original call](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#what-the-rule-sees-and-owes). An adapter reads the programmed source and the disabled entries from the signed program. For the large tests the binary history alone gives an equivalent compact membership test. Its two vertices of degree greater than two are the keys and their common neighbours are exactly the dummies. Outside those dummies the full pairs join different components. The graph has no low-degree peel for the tests.

## Verification boundaries

The [checks](../experiments/testing_signed_permutations_against_a_full_history.py) at [dbbc885c5](https://github.com/amcnamara/__research/commit/dbbc885c5) use the decoded source and history, with both polarities shuffled and all original row checks. Run from the repository root with

```sh
python3 -B experiments/testing_signed_permutations_against_a_full_history.py
```

They exercise the substitution without the optional embedded SAT source. They use all the extra disjoint clauses that fit, up to three. The finite examples test the positive action. The counting proof applies asymptotically, with no reliance on a large materialized print.

* On orders 4, 6, 8, 12 and 16 all eligible patterns were realized at the level of distinct chain and root names. Order 16 had 184,220 such tests. Each of the ten signed shuffles included another 4,096 checks of the compact membership test against the known chain positions. The previous signed leaf permutation procedure declined both shuffles through order eight.
* At order 16 there were 131,072 target bits, 2,051 source clauses and 163,105 earlier bans. The two shuffles chose positions $`(1,2414)`$ with pattern `01` and $`(1,103439)`$ with pattern `00`. Both left 128 inputs unread. Each check matched 164,772 rows directly, discarded 128 tautologies and used 256 one-step resolutions. Every setting of the chosen pair had a full genuine word checked before and after the literal update.
* With the history fixed, add clauses forcing the chosen pair to the proposed pattern or its complement. The earlier feasible target views stay identical. Both changes have genuine witnesses. The transformed witnesses violate the added rows and the reader declines. Either forced variant could be handled directly by reading the two units encoded by those rows. The test prevents an incorrect claim from a symmetry of the history alone.
* A clean [archive](https://github.com/amcnamara/__research/commit/c11ad5f11) reproduced the Python output and the Lean results. [ReadingOtherCopies.lean](../lean/ReadingOtherCopies.lean) checks the covering calculation for arbitrary missing projections with varying coordinate sets. Theorems `loss` and `price` use `propext`, `Classical.choice` and `Quot.sound`. The local majority steps `signs`, `both` and `extension` are axiom-free. The checks used Lean 4.19.0 with trust zero and warnings as errors and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The incidence count, existence of the missing projections, legal history and public construction are mathematical arguments here.

The fully expanded strip and its private witnesses were not materialized in these runs. Its lifting statement is the [earlier one](when-one-more-request-restores-an-arbitrary-formula.md). The price concerns repairs on the target vector. It gives no obstruction to a rule that chooses the safe pattern without giving repairs. In particular equality compression and reuse of a literal defeat this specific test. The next issue is whether a change can still be found when no distinct active sites agree up to sign.
