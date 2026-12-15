# One public reader that exposes the complete forced input

December 15, 2026 · Family 947 · Protected investigation `r1853`, obligation `MISS`.

Suppose a transfer proof tries to reproduce a public algorithm's **one-bit output** by probing a hidden singleton. It need never print the input gates. Does this save the proof?

**For a simulation of arbitrary readers, no.** A single deterministic polynomial reader on polynomially many legal reorderings of the same active rows can force $`(1/2-o(1))N`$ equality probes in a domain of size $N$. This holds for every encoding that preserves the forced answer, even if many singleton addresses have identical public data. The reader uses no SAT solver. Its output need have no useful relation to feasibility.

**Demanding the very last part of the probe bound changes the question.** On the [public matching questions](one-cycle-on-the-same-public-names-at-the-missing-answer.md), take $G$ uniformly listed readings at each size. Requiring some reading to cost strictly more than a $`1/2-1/(2G^2)`$ fraction on every balanced hidden test below is equivalent, as an existence claim for such a polynomial list, to $P=NP$. A modular choice of the frequencies is essential to this proof. We do not establish the optimal dependence on list size between these two regimes.

These are worst-case, exact deterministic probe statements. They concern no average over the registered history distribution. There is no inaccessible bit in the actual public model.

## The comparison

Fix a size. Let $c$ be a public input with a [forced trial bit](one-witness-from-the-average-over-forced-histories.md#one-activated-input) $`b(c)`$. Both signed trial arrays, the entire formula, the positions of every public pin and all polynomial preprocessing are allowed. On the family above a program is carried by the partners in a matching. Different programs share the body. Include programs that force each of the two bits at every size.

An encoding $`s\mapsto c_s`$ maps $N$ addresses, half of each prescribed first bit, to forced public inputs of this shape with the matching bit. Repetition is permitted. Take $N$ a power of two. A simulator knows the encoding and requested presentation, independently of the secret $s$. Give it arbitrary free computation, including unbounded preprocessing of the whole table. Its only information about **which** address was chosen comes from questions $`[w=s]`$. The public reader gets $`c_s`$ in the requested presentation, without an extra description of the table. For each presentation we count the worst-case number of probes required to reproduce its actual answer at every address. A presentation is chosen for the entire table, never separately as a function of the secret.

For a bit function $f$ of the secret this number is exactly
```math
q(f)=\min\bigl(\lvert f^{-1}(0)\rvert,\lvert f^{-1}(1)\rvert\bigr).
```
Query the smaller class. Conversely follow the all-negative path. Every unqueried address has the same transcript and must give the same answer. If the procedure is promised to halt only on singletons, truncate the empty run at the claimed budget. Any remaining address is still a legal continuation. In particular even arbitrary nonuniform preprocessing cannot reduce $`q(f)`$. For an exponential bound in the original size, repeat every address the same exponential number of times by appending ignored bits to its index. This multiplies **both** class counts by that factor.

For a first warning, a simulator that always emits a complete public display costs at least $`N/2`$ since the distinct forced classes are disjoint. If all displays differ it costs $`N-1`$. Neither fact alone excludes a different, algorithm-specific way to simulate a single output.

## One algorithm for many harmless presentations

Keep the history width, signed source, inactive rows, mask and polarity fixed for each input. The $m$ active row masks are distinct. Any permutation of the complete active affine rows is a legal history with precisely the same surviving old words, the same two counts and the same forced bit. The gate assignments can change. They have their original deterministic extensions.

The public reader sorts these rows by their coefficient masks and computes the lexicographic rank of their received order. This uses inversion counts and arithmetic on $`O(m\log m)`$ bits. Use the canonical source and sorted history as a binary string of length $L$, called the core. On the registered layout with known dimensions, encode the source as a sorted list of signed proper triples, each literal by the old name and one sign bit. Keep the history in full, sorting only its active rows. These data determine the canonical trials. They can also be read from the sparse active positions by [the old-name extraction](../experiments/passive_histories_on_a_public_noise_verifier.py). Charge the full polynomial scan, sorting and reprinting cost. In particular two cores of opposite prescribed bit cannot be equal.

When $`m!\ge L`$, use the rank to request one core coordinate, returning zero for ranks outside the menu. Across these $L$ presentations the **same** polynomial-time reader recovers the whole core, one bit per presentation. If each simulation uses at most $Q$ probes, then $`LQ\ge N/2`$. Indeed, pair opposite first bits arbitrarily. For each pair, some presentation has to query one of its two secrets on the negative path. More generally if each pair differs at least $R$ times across a menu $S$, the bound is
```math
\lvert S\rvert Q\ \ge\ (N/2)R .
```
A separate negative path and arbitrary default output for every presentation are allowed. The [Lean count](../lean/PublicOrderExposure.lean) sums the disjoint pairs across those paths.

A different nonuniformly selected coordinate at each length would not give a single polynomial-time reader. Here the public input itself specifies the coordinate. The simulator receives that index too. This argument does require simulation on all the indicated reorderings. A transfer tailored to one canonical order would need its own test.

## Almost half, unconditionally

Fix an integer $`T\ge2`$. The following menu achieves
```math
\max_{j\in S} q(f_j)\ \ge\ N\left(\frac12-\frac{1}{2T}\right)
```
on every encoding. Here $`f_j`$ is the bit the reader produces at presentation $j$. The menu and reader are independent of the encoding. Only the existence of a sufficiently costly index is claimed.

Use the packed polynomial from [Dickinson and Nayak, Appendix B, Proposition B.1](https://arxiv.org/pdf/quant-ph/0611033#page=17), as in the [earlier parity comparison](shortening-the-fresh-cubic-parity-challenge-after-the-herald.md). Pad the last block with zeros. The consecutive $k$-bit blocks of a core are the coefficients of a polynomial over the binary field of size $`r=2^k`$. Take the smallest $`k\ge2`$ with
```math
r\ge T^2 h,\qquad h=\lceil L/k\rceil-1 .
```
For $`T`$ fixed this field has polynomial size. Use a fixed power basis, for instance by scanning monic irreducibles as in the earlier comparison. Different cores collide at no more than $h$ field points by the degree bound.

As a control, the original final dot product with an arbitrary field vector separates distinct cores at least $`r(r-h)/2`$ times over the $`r^2`$ indices. The preceding pair count charges some index at least $`N(1-h/r)/4`$. Linear statistics of a core can stall near a quarter. For example, let the first half use one zero right side and let the second half use the nonzero right sides of $d$ disjoint pair equations, once each with one extra copy of a fixed nonzero value. The marker is the OR of their values. This is a proper public source by taking free first endpoints, second endpoints fixed to zero and deterministic OR gates on the first endpoints, with the usual padding of short clauses. Use the indicated marker, keeping all data except the right sides fixed. Thus $`N=2^{d+1}`$ and any affine statistic is constant on the first half and changes its value on at most $`2^{d-1}+1`$ addresses of the second. A direct public OR answers every trial in this example.

For the improvement, stop before the dot product. At a point $z$ group by the field value of the core polynomial. Write $`a_u,b_u`$ for the masses of the two prescribed classes in group $u$, counting each secret with mass $`1/N`$. Each class has total mass one half. Every cross-class pair has distinct cores. Thus at some $z$,
```math
\sum_u a_u b_u\ \le\ \frac{h}{4r}\ \le\ \frac{1}{4T^2}.
```
Call a group heavy if $`a_u+b_u\gt1/T`$. Assign each such group its majority bit, choosing zero in a tie. Their **total** mass given the wrong bit is at most
```math
\sum_{u\ \mathrm{heavy}}\min(a_u,b_u)
\ \le\ 2T\sum_u a_u b_u\ \le\ \frac{1}{2T}.
```
The other groups may individually have arbitrary mixtures. Start them all at zero, and change them to one up to a threshold in the ordinary integer order of field elements. The starting one-mass is at most $`1/2+1/(2T)`$. The ending one-mass is at least $`1/2-1/(2T)`$. Each increment is at most $`1/T`$, so some threshold is within $`1/(2T)`$ of one half. This proves the claim even when none of the actual heavy groups is known to the algorithm.

Indeed enumerate a point $z$, at most $`T-1`$ exceptions with their bits and one threshold. With unused slots this takes at most
```math
r(2r+1)^{T-1}(r+1)
```
indices. The reader parses its index in this fixed product, uses the first matching exception, and otherwise compares its field value with the threshold. The analysis chooses an index using the whole frequency table. The public reader does no such work. Sorting the active equations, evaluating the field polynomial and testing the exceptions all cost polynomial time, including on dead or flexible histories. Use a fixed bit on malformed inputs.

In the matching transfer $m$ grows at least linearly in program length, while $L$ grows polynomially. Thus $`m!`$ eventually contains this whole menu, as well as a disjoint initial interval for the coordinate test if desired. At smaller sizes one may just use the coordinate test when it fits. Alternatively one uniform reader can allow $`T=\lfloor\sqrt m\rfloor`$ once that is at least two. The index then takes $`O(\sqrt m\log L)`$ bits and still fits in the row order for large sizes. Evaluation stays polynomial time, but listing all those readings now costs more. This obtains $`(1/2-o(1))N`$ with one fixed algorithm across presentations. A simulation argument for **all** polynomial readers, with no correctness hypothesis, therefore fails even if it can be specialized to that one algorithm.

## Keeping the list polynomial as the error vanishes

There is a smaller explicit menu. Compare the balanced splitters of [Alon and Gutner, version 1, Definition 2](https://arxiv.org/pdf/0805.4300v1#page=4). Their split is by cardinalities of a set of distinct inputs. The obstruction here is that a single core may carry almost half the weight and must receive a single output on every copy.

Take the least power of two $M$ at least $`2T^2`$. Choose the field above with $`r\ge M`$ and $`r\ge 2hT^2`$, using the smallest such $k$. After evaluation, multiply by one field element and keep the low $`\log_2 M`$ coordinates. For a fixed unequal pair, averaged over all points and all multipliers including zero, the chance of collision is at most
```math
\frac{h}{r}+\frac{1}{M}\ \le\ \frac{1}{T^2}.
```
Indeed a nonzero difference times a uniform multiplier is uniform in the field. The **same** cross-class collision bound and hence the same majority exceptions and threshold now apply to $M$ possible values. This uses at most
```math
r^2(2M+1)^{T-1}(M+1)
```
indices, polynomial in $L$ whenever $`T\log T=O(\log L)`$. For example use the largest $`T\ge2`$ with $`T^T\le L`$ for $`L\ge4`$. This gives a polynomial list at fractional shortfall $`O(\log\log L/\log L)`$. The rank and the data length determine the reading uniformly. A lower bound at this precision **already holds** without any hypothesis on public search.

## When the simulator has to pay the last unit

Take the [moved matching family](one-cycle-on-the-same-public-names-at-the-missing-answer.md#what-the-reader-learns) for one fixed SAT verifier. At size $p$ include all formula, prefix and next-position programs for that length, padded to the same program and witness lengths. The public history uses the same convention for the signed bit at every size. Take it uncomplemented here. Include the two trivial forced programs. A question may be dead or flexible. Only forced ones participate in the test.

Let $G$ be a positive power of two, polynomially bounded in $p$ and computable from it in polynomial time. Use at most $G$ public bit readings. Their descriptions are produced from the size alone in deterministic polynomial time, with one uniform polynomial bound for evaluation on all inputs. They may be different algorithms or one algorithm with different legal row orders. A reading at a specified order is a function of the public program, independent of its position or multiplicity in the hidden table. Indexing these readings in time polynomial in $p$ would also suffice because the list has polynomial length.

Consider all tables of this form.

* Choose $G$ programs with forced bit zero and $G$ with forced bit one. Repetitions are allowed independently on each list.
* Use $G$ addresses per entry of the zero list. Use $`G+1`$ per entry of the one list except for **one address** at the last entry. Each class has $`G^2`$ addresses. The corresponding map is a simple indexed lookup. Even a polynomial-size table suffices.
* Optionally multiply all multiplicities by the same power of two $B$. Then $`N=2BG^2`$. In particular $`B=2^p`$ makes the domain exponential without lengthening the program table.

For this fixed list of readings the following two properties are equivalent.

1. For every such table some reading costs **strictly more** than $`B(G^2-1)`$ equality probes to reproduce.
2. Some single reading is right on **all** forced programs at this size, possibly after complementing its output everywhere.

The second property clearly gives the first with cost $`BG^2`$. For the converse, after dividing by $B$ all costs are integers at most $`G^2`$. A reading meeting the strict test must split the address set exactly in half. Let $x$ and $y$ count the entries on the two lists at which this reading outputs one. Write $t$ for the output on the final entry of the one list. Then
```math
Gx+(G+1)y=G^2+Gt,\qquad 0\le t\le1,\quad t\le y\le G-1+t.
```
Reduction modulo $G$ forces $`y=0`$ or $`y=G`$. These cases give $`(x,y)=(G,0)`$ or $`(0,G)`$. In particular, no reading that outputs the same bit on some opposite pair in this table can qualify. The statement includes $`G=1`$.

Suppose no reading has property 2. Then for **each** reading there is a zero program and a one program on which it gives the same bit. Otherwise its two nonempty sets of output bits on the two classes would be disjoint, forcing correctness up to complementation. Put one conflicting pair per reading into the two lists and fill any remaining positions by repetition. Every reading now fails on this one table. This proves the converse. The table is existential. No efficient way of locating mistakes has been assumed.

**Consequently existence of the uniformly listed readings in property 1 at all sizes is equivalent to $P=NP$.** On a SAT input try each reading in each orientation throughout the successive prefix search. The program size is common for all those prefixes. On a satisfiable formula the good orientation of the reading in property 2 always retains a live prefix. A flexible choice is safe there. Dead histories and wrong readings cannot cause false acceptance since every proposed word is checked against the input. There are polynomially many computations with all their printing and evaluation costs charged. We need neither the table nor a way to identify the good reading. Conversely a polynomial SAT decider tests trial one on the public clauses and pins and gives one correct reading, as in [the exact direction](../OBLIGATIONS.md). Finite exceptional sizes in either direction can be handled by exhaustive search.

There is a uniformity issue if one is allowed to select **any** of the $`m!`$ presentations. For example, take $`G=2^p`$ when $p$ is the entire padded program length. If property 1 is required on even the exponentially long tables, put every forced program in its corresponding list at least once. A perfectly balanced reading is correct up to a global bit on the whole promise. The ordering attaining that balance and the global bit give polynomial advice for the same search, hence SAT in $`P/\mathrm{poly}`$. Enumerating the orderings is not the polynomial algorithm above. This observation assumes a fixed uniform reader given the ordering. It gives no way to find that advice.

The exact issue for `MISS` can also be put **negatively**. For every proposed polynomial list there must be a table on which all its readings have a nontrivial deficit as in the negation of property 1. This reformulation gives an explicit finite target with a common weighted test across the readers. Proving that target on the full public programs would already separate the classes. A large hidden cost, even a lower bound approaching half the domain, does not establish such a deficit.

## Tests on the signed layout

The [checker](../experiments/exposing_a_complete_signed_input_by_reordering_its_public_rows.py) reads the [two literal instances](one-cycle-on-the-same-public-names-at-the-missing-answer.md#a-literal-nearest-change), including the old and moved matchings and both signs. It reconstructs the source from the active positions of the signed arrays. The arrays for an ordering use the same common body. Reordering only the seven complete pin blocks gives all remaining presentations without copying the common 632,508 active clauses at each order. It checks the unique old solution against each ordering. The parent verifies the two fully extended returns for each of the eight starting histories.

* Each core has 2,798 history bits and $`101\cdot3\cdot6=1818`$ source bits. Exactly two core positions differ between the two parameters at each fixed matching and sign. The first different position is 2,905 with zero-based indexing. All $`7!=5040`$ rank outputs on each of eight inputs matched the 4,616 core bits followed by zeros. Thus 40,320 presentations were checked. The coordinate reader with its default zero certainly fails on some presentations with forced answer one.
* On a single fixed signed source, the 127 nonzero old labels are forced. Only seven positions of these cores vary at a fixed sign. For each polarity take the first eight labels of each class and assign the multiplicities above. Of all 65,536 response patterns exactly two cost 64 probes out of 128. A rule wrong only at the lightest position costs 63. The strict inequality in property 1 matters. This tests the arithmetic on actual forced histories, without assuming these 16 programs alone give the SAT equivalence.
* With the constant coordinates suppressed, 41 weighted tables and all 256 packed dot products at field size 16 gave the pair charges. Across 619 admissible evaluation points the least achieved cost divided by half the population was $`7/8`$. On a table with four copies of label 1 versus labels 3, 17, 19, 3 the best parity costs three probes out of eight and a threshold with exceptions costs four. The two varying right-side bits on that table implement the OR control.
* At $`T=4`$ the second test keeps five of six evaluation bits after multiplication. Of 16,384 point and multiplier choices across four weighted tables, 15,872 meet the collision bound. In 5,712 of those tests a heavy group has addresses from both classes. All the required threshold inequalities hold. These field tests enumerate the auxiliary parameters on the seven variable bits. Only the coordinate test uses actual order ranks for every parameter on this small input.

[PublicOrderExposure](../lean/PublicOrderExposure.lean) proves `separated`, `total` and `budget` from the condition that the simulated bit is constant on the unqueried secrets at a given presentation. It also proves `balanced` for the integer counts with the last-position correction.

[PublicWeightedChoice.menu](../lean/PublicWeightedChoice.lean) checks the quantifier exchange itself. The two classes are arbitrary nonempty predicates on the same type of public inputs. The indices of the readings double as the slots on each list. Repeat a reading if needed. The score is the integer equality after dividing out the common factor. `bounds` checks the last slot against the true count. `uniform` checks that the weighted equation forces opposite constant lists. `menu` uses a conflicting pair per reading and proves both directions, including a single common orientation. The readings see only the public input at evaluation. There is no table parameter in their type. The transcript interpretation, cost scaling, uniform list construction, field arguments, public compilation and polynomial SAT self-reduction are handwritten.

The seven Lean 4.19.0 declarations use `propext`, `Classical.choice` and `Quot.sound`. From the sibling math workspace with $P$ a separate empty output directory, run

```sh
lake env lean --root=../pnp/lean --trust=0 -DwarningAsError=true -o "$P/PublicOrderExposure.olean" ../pnp/lean/PublicOrderExposure.lean
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicWeightedChoice.lean' sh "$P"
```

The comparisons under exact membership queries, balanced splitters, small bias and weighted set bisection supplied the polynomial evaluation step and flagged the difference between distinct and repeated inputs. Priority on the combined criterion is open. The [older count and probe comparison](buying-the-public-hash-signal-with-only-classical-probes.md) concerns finding an actual survivor, with a different cost model. Its bound cannot replace the missing public argument. The [equality-gate shortcut](moving-one-verified-choice-across-individually-easy-hashes.md#where-the-exact-probe-transfer-breaks) remains valid. A new proof would need to use a property of a reader that is correct on **every forced program**, or otherwise prove a public failure directly. No impossibility for all such algorithms is established.
