# How a fixed-slot reader loses on the universal matching

December 16. FIND, family 947, r1862.

Can the [one versus two history-bit test](one-bit-per-call-when-the-reader-can-choose-the-order.md) be made on the **same family** on which a successful uniform schedule would solve arbitrary SAT? There is an issue with simply adding a bank of parity tests. A free auxiliary bit gives the reader a new place to move. Even an auxiliary forced to a logical constant can have a **varying physical occurrence**.

I get both conclusions on one initialization. There is one variable input, the bit vector indicating which proper ternary clauses occur. All public structure is generated uniformly. There is a subcube of those ordinary input bits on which every source has exactly the same unique solution. Even there a stateless one-probe reader of the fixed-width history fails, for **any** table and permitted padding. The unary history admits an explicit uniform one-probe reader there, and two probes suffice on fixed slots. For the whole input domain, existence of a uniform unary one-probe table with some polynomial padding is equivalent to deterministic polynomial SAT search. This last construction in the forward direction still assumes a solver.

## A unique lift of every source solution

Use $`n\ge10`$ source bits $s$, padding the search problem with unused bits if necessary. Keep a slot for every signed triple of distinct names in sorted order. Let $m$ be the first power of two at least $`\max(n,32)`$. Designate the first $`3m`$ all-negative slots in the public order and call their enable bits $R$. There is at least one all-negative slot left. For $`10\le n\le32`$ use $`\binom{10}3=120\gt96`$, and thereafter $`m\lt2n`$.

Represent each logical bit by a separate path with the two matching closures and the consecutive bans of the [universal layout](one-bit-per-call-when-the-reader-can-choose-the-order.md#layout-and-input). For signed source literals $`a,b,c`$, let $p$ be this slot's hinge. Write $`\ell=p`$ if enabled and $`\ell=\neg p`$ otherwise. Use

```math
       (a,b,\ell),\quad (a,c,\neg p),\quad (\neg a,\neg p,\neg p),\quad(\neg b,\neg p,\neg p).
```

Each occurrence gets a distinct physical name, even where the logical name repeats. The last two clauses force $`p=0`$ when $a$ or $b$ holds. Otherwise the first clause fixes $p$ to the enable bit and the second tests $c$ in the enabled case. Thus an allowed primary assignment has a unique extension.

Add the [three-band equations](how-many-signs-must-one-read-for-one-safe-prohibition.md#placement-and-availability) on distinct names. Each band has $m$ bits $X$. The matrix $A$ has row $i$ supported on the translates modulo $m$ of

```math
                              0,1,4,10,12 .
```

It is invertible over the binary field. As a sum of powers of cyclic shift its $m$-th power is the identity by repeated squaring, since all five powers reduce to the identity and five is odd. The XOR of any one through four distinct rows of the inverse has weight at least three. Multiplying a putative weight-one or weight-two result by $A$ would give weight five or at least eight respectively. Two distinct translates intersect at most once, by the ten distinct positive differences, all less than half the period. Zero is impossible by invertibility.

Use zero-based right-side index $t$ in the three bands in succession. At one of the eight tests of this row, let $U,V$ be its two controls in the next band, with trigger values $a,b$. The old last XOR $w$ equals the five-term row sum plus $`U+V`$. Add one new bit per test

```math
                      z=w+s_{t\bmod n}
```

by a two-input XOR gate, and change the final test to

```math
              [U\ne a]\ \lor\ [V\ne b]\ \lor\ [z=R_t+a+b].
```

All sums here use the binary field. Every gate uses four ordinary triple clauses excluding its four wrong settings. The eight triggers cover all control choices, by [`ProbingAProhibition.cover`](../lean/ProbingAProhibition.lean). Hence each band must solve exactly its part of $`AX=R+(s_{t\bmod n})_t`$, using a copy of $A$ in each band. The required $X$ and all gate values exist uniquely given $s$. A designated clause still has its own ordinary source constraint. Its enable bit also changes eight test signs. No further variable input has been added.

Apply the [tied padding](one-bit-per-call-when-the-reader-can-choose-the-order.md#extra-links-with-all-their-values-determined) to the first primary of the first band. Any required additional whole triples can be tautologous on that primary. The tied sites too have a unique true extension. At initialization there is exactly one true word per source solution. This remains a fixed positive matching with only the link signs varied. Constructing the initial history uses no witness.

For specificity the [implementation](../experiments/choosing_safe_pairs_on_masks_of_the_universal_matching.py) uses logical paths first for the three-band system in the original gate order, then for the added $z$ gates, then for $s$ and the hinges. It puts old gate clauses first after all closures, then the new gates and tests, then all the slot clauses. All signed incidences are generated from the fixed positions. Each input is available at a fixed address on its hinge path.

## A restriction of the masks

Disable every all-positive clause. Enable every mixed clause and every undesignated all-negative one. Keep the designated $`3m`$ slots arbitrary. The only solution on the source indices is zero. A mixed assignment falsifies a mixed clause on two unequal bits and any third bit. The all-ones assignment violates a retained negative clause. The zero assignment satisfies everything enabled.

The hinges are constants on this subcube. Precisely the sign pattern $`(+,+,-)`$ has hinge one. The changing first occurrences in designated triples still have varying physical bits. Each site on a source or hinge path is a constant or a function of a single right-side coordinate.

For the other paths, merge $z$ into the class of its own $w$ for analysis, and group the tied positions with the first primary. The $z$ values equal $w$ logically on this subcube. Thus the physical readings within each parity class are exactly the old label types up to complementation. At the changed occurrence the bit is $`1+a+b+U+V`$. All other occurrences in that class have the ordinary output label. Distinct last gates of the old construction have distinct forms and are used in only one test each. No other classes are merged.

By the [label support argument](how-many-signs-must-one-read-for-one-safe-prohibition.md), on two different parity classes either linear part and their sum have weight at least three in $R$ coordinates. To recall the key point, a partial five-term sum carries one or two controls. With equal two-control masks the two prefixes belong to one test, so a difference of five terms arises only within one class. Equal single-control masks on distinct forms leave two distinct primaries. Unequal masks leave a nonempty band with at most four entries, as do the other pairs by cyclic band order. The inverse-matrix calculation above applies. Even after fixing any **two** coordinates of $R$, both values on each class and all four combinations across two different classes occur on true words.

## Test the first reply that could constrain those classes

Give a stateless table the width and turn, and allow one probe into the fixed-slot history. Use bank one and peeling degree zero. Every bit of every entry depends on at most one coordinate of $R$ as long as all inputs have reached that turn. This follows by induction on the turn as in [ReadingFixedPositions](../lean/ReadingFixedPositions.lean). Initial positions are fixed and each variable sign uses just one bit. The probe may read any part of an earlier response. Its address cannot depend on uninspected values.

Consider a correct rule on this whole subcube. Every true word there is unique, so it must survive each actual ban. A response can have the following effects.

* A ban between different parity classes is impossible. Fix the one input bit determining this exact reply. Some completion would lose its unique word.
* A ban between a source or hinge site and a parity site must be inactive on the source or hinge side at the true word. Otherwise fix the bit choosing the reply and also the bit determining the source-side event. The forbidden value still occurs on the other side on some completion, again impossible. [`BindingAProhibition.harmless`](../lean/BindingAProhibition.lean) checks this two-coordinate argument. Accounting for the second bit is necessary for this proof.
* Bans within the source and hinges, or within one parity class, may remain. Fix the source and hinges at the actual true values on the input under consideration. In the relaxation every mixed ban just considered then disappears. The other parity classes can be held at the corresponding true readings.

In particular choose two unmerged ordinary band primaries away from the first path. Each is a single linked path. No internal pair on either can be used at any stage because even the initial order on that path excludes a setting. Vary these two paths independently by constants while keeping the other classes as just described. Those are four relaxed witnesses. The pair stays full, so all inputs reach the next turn. This proves the induction from initialization. It contradicts termination, since a legitimate ban removes at least one full pair permanently. The argument allows the reader to try to use source sites or arbitrary other full pairs for intermediate storage.

## Attainment, cost and checks

On this restriction compute the three band solutions with the publicly generated inverse, evaluate the gates, copy the added outputs and use the constant source and hinge values. This has a uniform polynomial Boolean circuit using only the enable bits. The [history construction](one-bit-per-call-when-the-reader-can-choose-the-order.md#one-operation-on-each-actual-bit) gives the claimed one and two probes on each respective format, throughout its own live suffix. Zero unary probes would also be a zero-probe fixed-slot procedure with the same two free parameters, so one is sharp.

For the unrestricted proper clause masks the **same** layout works with any uniform polynomial SAT solver. Append to its output the forced hinge values, the shifted linear solve and the gate values before compiling the order of replies. Choose polynomial padding to accommodate the circuit. Conversely a uniform successful schedule on this whole family gives verified SAT search by the terminal check. This converse also permits a larger polynomial budget per call. No such schedule for unrestricted masks is supplied.

At $`n=10`$, the [signed test](../experiments/choosing_safe_pairs_on_masks_of_the_universal_matching.py) at `914fd5e5e` used $`m=32`$, 4,284 old gates and 768 changed tests. Across 5,148 types the minimum label support was seven. The two off-subcube controls with five and ten true primary bits each lifted on 111,156 sites and rejected the naive zero lift. The subcube checks compared three masks on the same 557,568 positions and 477,048 initial bans. They changed 0, 1,728 and 864 signs. Exhaustion on the ten source bits confirmed uniqueness. Both schedules agreed on all 6,118 logical values after 74,402 writing steps, checking both ends per row of the remaining triangular sweep. I initially gave every hinge logical zero on this restriction. The disagreement with the independent lift exposed the $`(+,+,-)`$ case and the constant table was corrected before signing.

A clean archive reproduced the output exactly, with Ruff and formatting checks. [BindingAProhibition](../lean/BindingAProhibition.lean) compiled in Lean 4.19.0 with `-t0 -DwarningAsError=true`. Both checked declarations are axiom free. The support application, full uniform reduction and induction across real layouts remain mathematical proofs. As before, these tests inspect the signed Boolean positions and the history prefix of the physical inventory. They do not allocate the much larger compiled clause tape. No unrestricted lower bound or class conclusion follows.
