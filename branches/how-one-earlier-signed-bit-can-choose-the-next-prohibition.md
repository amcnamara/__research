# How one earlier signed bit can choose the next prohibition

December 16, 2026 · FIND · family 947 · r1870

The [verified caller](what-a-single-safe-pair-reply-suffices-to-compute.md) starts at the empty history. Even with the pair and bit address fixed before seeing the clauses, its earlier examples provide reusable storage and two-input gates. I get the following sufficient condition for the actual calls. It gives partial algorithms and an explicit first failure. **Choosing correctly on unrestricted inputs remains open.**

## Interface and claim

Let the original CNF have $n$ variables, $m$ clauses and $L$ literal occurrences. Use the actual parameters

```math
t=n+m+L+3,\qquad H=512t^2,\qquad D=t^2+t.
```

Let $F$ be [the packed source](../lean/SafeFindPack.lean). A clause of length $b$ in position $j$ has flags starting at $`n+j(L+1)`$. Write $`f_i`$ for its flag at $i$. Units set $`f_0=0`$ and $`f_b=1`$. For each literal $`a_i`$ the next row is $`\neg f_{i+1}\lor f_i\lor a_i`$. Thus a satisfying assignment can use prefix ORs. Conversely the first rise gives a true literal. This also handles an empty clause, whose units conflict. The sites of $F$ lie below $D$. Positions start at zero.

At history $h$ write $A$ for the full set of binary words avoiding the bans. Write $Y$ for those also satisfying $F$. Take list cap one and peeling threshold zero throughout. Every pair with all four patterns in $A$ is eligible. Before stopping, the caller lists the first extension in $A$ of each pattern on each such pair. Its [raw packet](../lean/SafeFindUnmarked.lean) includes **all** the prescribed earlier signed assignments, even if $Y$ is empty. The reader has to leave $Y$ nonempty when $Y$ is nonempty on the generated path. It never uses $Y$ to construct a list.

**Access charged here.** In addition to the packed width and the number of previous bans, allow the answer to depend on at most one selected bit of the actual packet, addressed from the start or the end. End offset zero denotes the last bit. Each width has a polynomial-time generated sequence of ordered pairs, offsets and two possible patterns per turn. All these choices except which pattern to use are fixed by width and turn. Recomputing this sequence and scanning a packet are charged. This is a restriction on dependence, not a one-step time bound. In particular, counting to find the last bit is allowed. No state is carried by the rule between calls. Width and history length are parsed from the packet. The [earlier operation with programmable pair order](one-bit-per-call-when-the-reader-can-choose-the-order.md) used a different start.

An input to a Boolean circuit can test membership of a signed literal in any of the first $`2t`$ packed clauses, counting the prescribed complementary filler after the end. Give it constants, arbitrary reuse of results, complements and $G$ two-input ANDs in topological order. It has $D$ output bits. Define

```math
B=2D+4,\qquad C=H/2,\qquad J=(C-B)/2,\qquad R=H-1-C.
```

**Claim.** For any uniformly constructed such circuits with $`G\le JR`$, the reader can impose their outputs as labels on an increasing path in exactly $`H+2G`$ replies, from the empty history. If the output satisfies $F$, the resulting history has a solution. More precisely, success is equivalent to the existence of a solution whose bits below $D$ differ from these labels by zeros followed by ones. The caller sees every prescribed pair, regardless of success, and stops immediately after the last reply. In particular, a uniform bound of $`30000t^4`$ gates suffices as an allowed budget since $`JR\ge 30000t^4`$ for $`t\ge3`$.

[Plan.called, Plan.exposure, Plan.settles and Plan.signed](../lean/ExecutingThePrescribedPairHistory.lean) prove the chronological reduction. For any prescribed history with full pairs, assume the rule gives the specified next ban on the corresponding canonical packets. The run actually asks on each of those histories, including after the first lost solution. At a turn on a live prefix the obligation is exactly liveness of the next prefix. If no pair is full at the end, the call returns a word exactly when the final history is live. For any clocked realization, on initially live square inputs this last condition is precisely `Raw.Calls` in [Raw.binary](../lean/SafeFindBinary.lean). This invokes the path part of that result. The stronger promise `Raw.Guarantee` on **arbitrary** public histories is not assumed or established.

## Which bit

Take $`Z=H-1`$, with activation sites $`A_r=H-2-r`$ for $`0\le r\lt R`$. The column sites are $`B,\ldots,C-1`$. Store $b$ in column $j$ of row $r$ by forbidding

```math
(x_j,x_{A_r})=(1-b,1).
```

Never write that cell twice. Any unused pair of this kind is full. Turn all other rows off and set the columns already written in the selected row as indicated. This works for either value of its activation site and leaves the new column free. The same construction gives all patterns on every $`(A_r,Z)`$. A disjoint initial interval may already carry arbitrary consistent bans. [Sheet.mayWrite, Sheet.available and Sheet.multiply](../lean/ActivatingOneRowOfTheHistory.lean) formalize this step including eligibility. It does not rely on lexicographic choices.

In the example for pattern $11$ on $`(A_r,Z)`$, every written column of that row has the required bit. In each earlier signed assignment the first target digits at two distinct columns have an existing indicator for sum two. Reading it gives AND. This is a reading of one signed option, including the complemented rails and all helper positions. It costs two writes for each gate. Gate $g$ uses row $`\lfloor g/J\rfloor`$ and consecutive columns starting at $`B+2(g\bmod J)`$. To write an operand, use the bit for its already completed gate, the bit for an input occurrence described below, or a constant. Swap the replies for a complement.

Here are the offsets. Let $a$ be the caller's grid side, $l$ its number of releases, $N$ the number of uncomplemented strip names, $k$ the physical period and $W$ the length of an earlier signed word at turn $b$. Widths are determined by $H$. For instance, $`a=16t`$, $l$ is the bit length of $t$, and

```math
W=\text{base variable count}+2(l-1+b).
```

The helper count follows from [holes_rows](../lean/SafeFindCountPins.lean). [End](../experiments/reading_one_bit_from_the_current_signed_pair_bank.py) evaluates the dimensions. The ordering of full pairs is increasing in the second site and then in the first. The suffix of interest therefore survives every other change to the report. For each later full pair $`(i,Z)`$, the four patterns use exactly

```math
S(i)=4\sum_{z=0}^{l-1}(i+Z+2H+2W+z+8)
```

bits. This includes each example marker. The final list terminator is separate. For bit position $p$ of the last word in the selected row's shelf, use offset

```math
2(W-p)+\sum_{j=0}^{r-1} S(A_j).
```

[slotOf and rowProduct](../lean/MeasuringTheLastRows.lean) derive this on the serialization, including the final omitted release and **all** the intervening examples. For an input occurrence in row $u$ with zero-based variable $v$, use the top row and

```math
j=2(H+v)+[\,\text{negative literal}\,]N,\qquad
p=108(3ku+5+18j+1)+63.
```

[ReadingOneSignedTrial](../lean/ReadingOneSignedTrial.lean) and [signedTaps](../lean/SuffixOfTheSignedBank.lean) establish the occurrence test. In particular the input to the reader need not include the original CNF. The test uses the source mask in the earlier word. Every probe precedes the reply it determines.

## Closing the table

Give a path site $i$ label $`y_i`$. For consecutive sites $i,j$ prohibit $`(1-y_i,y_j)`$ in path order, transposing the sites and the two forbidden bits together when needed. Thus $`x_i\oplus y_i`$ is nondecreasing along the path. Use each circuit output as the label of its site. Interleave the $D$ sites in numerical order with $`D+1`$ zero-labelled buffers, starting and ending with a buffer. These are the sites $D$ through $`2D`$. Insert the $`2D`$ edges in path order. Each needs at most one probe. A new edge joins disjoint components with both values possible, so is full.

Write $`s=2D+1`$, $`v=s+1`$ and $`q=v+1`$. For each activation site add the prohibition $`(x_q,x_{A_r})\ne(0,1)`$, treating $q$ as one more column. These are all full on insertion. Require $`x_q=1`$ to imply $`x_s=1`$ and $`x_v=0`$ by two bans on fresh sites. Both values of $`x_q`$ still extend before either ban. Now add the increasing edge $`s,v`$, full because $`x_q=0`$ frees both. This forces $`x_q=0`$, hence all rows off. [parking and Sheet.off](../lean/ActivatingOneRowOfTheHistory.lean) check that the table then leaves every column unrestricted.

Connect the last buffer to $s$, and extend from $v$ through the column sites in order and then to $Z$, with zero labels throughout the extension. These are again full joins. We have used exactly

```math
2G+2D+R+3+1+(2J+1)=2G+H
```

bans. The final binary relaxation consists of a path of thresholds and fixed sites. There is no full pair. It permits exactly the asserted threshold corrections on the output sites, with any needed switch placed in a buffer. This proves the claim. In particular a valid output makes all prefixes safe, although the procedure never used a solution to choose an earlier example.

## Cost including producing the schedule

The [compiler and offset interpreter](../experiments/writing_boolean_circuits_into_the_signed_pair_bank.py) use signed gate numbers. Gate order, both possible bans, their operand addresses and the last path are produced from $t$ alone. Given a uniform generator running in $`T(t)`$ operations on logarithmic-size indices, each call can rerun it, then locate its instruction. Computing the suffix length uses the sum of an arithmetic progression. Parsing the width and counting the list markers of bans determine $t$ and the turn. One can read from the end by copying the input onto a stack. The volume of this copy is charged even though only one selected content bit affects the pattern. At malformed widths or impossible turns use a fixed default within the same clock.

A coarse explicit charge follows. There are $`O(H\log H)`$ names, rows and positions in a period, by the [width count](../experiments/checking_each_bit_used_to_keep_one_pair_answer.py). Thus $`W=O(H^2\log^2 H)`$, including up to quadratic history. Unary indices in the body use $`O(W^2)`$ bits. There are $`O(H^2)`$ possible pair patterns and $`O(H^2\log H)`$ examples. Including the report the packet length is $`O(H^4\log^4 H)`$. The answering rule uses one scan and copy plus $`O(T(t)+G+H)`$ indexed operations per reply with the given instructions. One can compile this to polynomially many bit operations by sequentially scanning storage for every access. In particular, for the explicit programs below $`T(t)=O(t^4)`$ and the width is at most the input tape length. Even quadratic overhead per indexed simulation followed by a second polynomial slowdown for a fixed tape machine gives one polynomial clock on all tapes. The reader locates sites within the source bound or returns a default. There is no table of advice indexed by the clauses.

On the caller side even testing all four patterns independently at every pair, greedily fixing every coordinate with a fresh binary feasibility test, costs at most $`O(H^6)`$ indexed operations per round using cubic reachability. Generating each earlier assignment by [the supplied arithmetic and strip map](what-a-single-safe-pair-reply-suffices-to-compute.md) is polynomial independently of satisfiability. This step must be paid on **every** round, including all rounds on a dead input. The earlier caller theorem supplies a polynomial for the full program once a clocked reader is supplied. The existence of a finite program implementing these particular schedule generators in that model is a handwritten simulation argument.

There is a useful converse with declared padding. If a polynomial-time search algorithm on general raw CNFs is granted, choose a **fixed** polynomial inflation of their variable count by adding unused variables before invoking the caller. Let $u$ be the old size parameter. For example choose new size $`t=(u+1)^c`$ by adding $`t-u`$ variables. From $t$ recover $u$ by integer search. The decoding below recovers clause membership. On this promise the old width is recoverable from the row-zero flag and the padding amount when the formula is nonempty. When the whole body is empty any projected output works. Run the granted algorithm, in circuit form, on the canonical formula with repeated literals removed, sorted and padded for the old width. That formula has the same solutions, and the number of distinct occurrences is bounded by the old $L$. A time-bounded deterministic simulation has a polynomial-size uniform circuit by retaining an array of tape cells at each tick and applying the fixed local transition. The polynomial in $u$ is fixed **before** choosing $c$. With $c$ large enough it fits alongside the decoding and flag circuits. Conversely such a reader on all these padded inputs solves the original search by projecting the answer. This describes the power of a one-bit restriction with a change of size. It gives no chooser without the granted algorithm. The following tests use the original $H$ without any such inflation.

## Uniform attempts on unknown clauses

Use only $t$. Set aside $`t-3`$ variable slots and as many original clause slots. Read the first $`2(t-3)`$ packed rows, enough since $`2m+L\le 2(t-3)`$. The negative singleton of row zero names the original width $n$ on a nonempty formula. Reading the complementary filler instead behaves as width zero for the empty formula. A row containing both signs of variable zero is a filler, because a genuine row uses distinct sites. In a draft where I failed to exclude it, an empty clause at width one appeared satisfiable. The current code checks both signs.

Each negative unit starts an original clause. Count starts by one-hot prefixes and gather the two literal memberships of each primary index from the gate rows between starts. A primary is an index below the just recovered width. Discard tautologies only for computing the answer. To lift an assignment, scan the ordered gate rows again, keeping the OR of true literals since the last unit. Scatter this bit to the unique negative helper of each literal row. Non-gate rows reset the OR. This gives precisely the packed prefix flags when the answer works, **including on tautologies**. Membership, counting and scattering use $`O(t^3)`$ conjunctions. All complements and all fan-out use the existing references.

### Delete to binary clauses

Let $`b=\lfloor\log_2 t\rfloor`$. The [binary search program](../experiments/solving_unknown_binary_remainders_with_one_bit_per_reply.py) succeeds on every satisfiable source for which deleting at most $b$ variables leaves at most two distinct literals per non-tautological clause.

Grant the deletion search of [Nishimura, Ragde and Szeider, Theorem 3 and procedure sb-2cnf, PDF page 7](https://ac.tuwien.ac.at/files/pub/nishimura-ragde-szeider-2004.pdf#page=7). This author copy's caption says Horn at Figure 2. The displayed procedure and Theorem 3 refer to two literals. I use the three-way test directly. If any undeleted clause still has three distinct variables, choose its first three. A successful deletion must take one of them. Branch on which variable to delete. Use **every** node through depth $b$ in the schedule. A solved node has only trivial descendants. Select one successful list by Boolean multiplexers, using the leftmost branch if no list worked. This avoids multiplying the two search sizes.

For that one list, evaluate all $`2^b`$ value assignments. For each, remove satisfied clauses and assigned literals. Keep the first and last remaining literal of each nonempty clause, a singleton twice. Outside the guarantee this can strengthen a clause. Compute reflexive reachability in the ordinary implication graph by successive intermediate vertices. For a variable choose the literal whose reachability row is lexicographically smaller, with the same bit priority in every comparison. If a solution exists, opposite rows differ since equal rows would give mutual reachability. For an implication $`x\to y`$, reachability gives

```math
R(y)\subseteq R(x),\qquad R(\neg x)\subseteq R(\neg y).
```

Therefore choosing $x$ also chooses $y$. Check the **original** clauses on the reassembled values. This last check covers contradictions, omitted empty rows and failures of the guessed restriction. Use the first passing candidate and default to zeros if none passes. A true assignment on the guaranteed class gives a trial with satisfiable binary remainder. Projection of the prefix flags proves the converse on all successful outputs.

Each deletion node computes a mask of remaining variables per clause, its first three members, and three successor masks. This costs at most $`50t^2`$ two-input gates per node with the prefix counters in `rank`. There are fewer than $`2t^2`$ nodes. Each assignment uses at most $`16t^3`$ gates to build the directed graph by scanning clauses for each ordered literal pair, $`16t^3`$ for closure, and fewer than $`100t^3`$ more for endpoint selection, row comparisons, verification and multiplexing. There are at most $t$ assignments. The small counter and input overheads also fit the gate budget.

**First wrong prohibition.** For $`t\ge34`$, use primary sites numbered from zero. Give a single positive clause on the first $`b+3`$ variables. Add negative units on every one except the penultimate. Make up the width with unused sites, taking $`n=t-3b-11`$. This is at least $`b+3`$ since $`t\ge4b+14`$ in that range. The fallback deletes the first $b$ variables. Only the all-zero setting can work on them. The middle of the last three is the required variable, yet the reduction retains only the other two. The required variable is isolated in the reduced graph, so the comparison sets it to zero. All candidates fail. The primary labels are therefore zero.

Through the first $`2G`$ writes all solutions extend with the table off. The processed primary bits can then be $`0,\ldots,0,1`$. On trying to attach the last constrained bit, it must be zero, producing the first impossible descent. The zero-based turn is $`2G+2(b+2)`$. On $`t=34`$, $`H=591872`$, the program uses $`G=35818364`$. It loses at turn $`71636742`$ on sites $`(7,1197)`$, forbidding $`(0,1)`$ there. Moving the missing negative unit one position earlier makes the same schedule succeed. Replacing the last unit by the empty clause and adding one unused site keeps the size and gives a dead input.

### Preserve a suffix by changing its prefix

[The second program](../experiments/merging_compatible_residuals_during_the_signed_history.py) tries both next bits on every retained prefix, in lexicographic order. Use up to $t$ retained prefixes. One may combine both programs, taking the binary answer if it passed its check and otherwise using the second answer. The two programs share the loading circuit.

I granted [Bova and Slivovsky, arXiv 1411.5494v1, Theorem 1](https://arxiv.org/pdf/1411.5494#page=5) the construction of a decision diagram keeping distinct residual formulas for a fixed variable order. Here the operation needs only one witness. We can replace one prefix by another even when their residual formulas differ.

Drop tautologies. Take any sound reflexive implication relation $R$ on signed literals. In the experiment this is the reflexive transitive closure from just the original unit and binary clauses. Write $`c'`$ for the suffix literals of clause $c$ after a fixed number of variables. A prefix needs $c$ if it has not satisfied it. Reject a prefix if it needs a row with empty suffix or sets a literal that implies the opposite of a set literal. With the chosen $R$ it suffices at each step to test the new bit against itself and earlier bits, by contraposition.

Give a surviving prefix $x$ the following set of clause indices.

```math
K(x)=\{d\mid \exists c\,\text{needed by }x,\quad\forall u\in c'\,\exists v\in d'\ R(u,v)\}.
```

If $`K(x)\subseteq K(y)`$, any solution with prefix $y$ can replace it by $x$ **without changing its suffix**. Indeed a row $d$ needed by $x$ belongs to $`K(x)`$ by reflexivity. Its membership in $`K(y)`$ supplies a row needed by $y$. In the old solution some suffix literal of that row is true. Its implication to a suffix literal of $d$ holds in the old solution, so the unchanged suffix satisfies $d$. The replacement need not preserve any previously chosen value in the prefix.

Keep one representative of each inclusion minimum, preferring the earlier prefix in ties. If more survive than fit, keep the earliest among those minima. When no such truncation is needed this is a complete search, by induction. More generally it suffices that every child passing the tests is covered by a retained subset at that step. [Remainder.transfer and Remainder.witness](../lean/KeepingAWeakerSignedRemainder.lean) check this implication for the tested prefixes on a source with tautologies removed. The sufficient condition uses only the current finite sets. At the end every survivor has passed the empty-suffix test.

All indices and loop bounds can be padded with zeros. Given $R$, compute the relation on suffixes in the display by two Boolean matrix products per cut. The dimensions are at most $`2t`$. Another product computes the keys and another compares them. Use a one-hot prefix rank up to $t$ to select the winners and multiplex the masks and prefix bits to the next round. Even allowing twenty cubic products with two gates per summand, plus the linear scans, tests and compaction, $`500t^3`$ gates per cut suffice. Together with loading, closure, the binary attempt and lifting this takes less than $`2000t^4`$ gates and construction steps up to a constant factor. These generous bounds use fan-out by reference. In particular one can implement the combine operation without first finding out which attempt works.

On the previous failure the negative units exclude a one on each of the other tested sites. Setting the penultimate site to one leaves strictly fewer obligations than setting it to zero. Even one retained prefix suffices. This repair was run separately so its gate count is visible.

## A failure of both attempts with one connected input

The first adverse family in the second program used disjoint quartets. The separation into components was a bypass. I granted [Dreier, Ordyniak and Szeider, arXiv 2202.08326v1, Theorem 18](https://arxiv.org/pdf/2202.08326#page=19) the fixed-parameter approximation for component backdoor depth. I changed the test to keep a component requiring many successive choices for the two-literal target class. The resulting example still has a simple direct solution.

Use $`r\ge12`$ groups, with variables arranged in four blocks $`x,z,y,u`$, each in group order. Group indices here start at one. Put $`Y_i=y_i`$ except that $`Y_2=\neg y_2`$. For each $i$ use the following eight proper triples. The letters $s$ and $b$ independently choose either sign, and $`-s`$ is the opposite sign.

```math
(s z_i\lor Y_i\lor b u_i),\qquad
(s x_i\lor (-s)y_i\lor b z_i).
```

Add the positive clauses on all triples of distinct $z$ variables. Now

```math
t=36r+4\binom r3+3,\qquad
b_0=\lfloor\log_2 t\rfloor,\qquad b_0+2\le r.
```

For the inequality check $`t=1315\lt 2^{11}`$ at twelve. Each term grows by a factor below two in the next step. The component backdoor depth to two-literal clauses is **exactly** $r$. Setting the $z$ variables suffices. For the lower bound, follow a component containing every untouched group. Choose $x,y$ as forced below, the first queried $z$ false and every other queried $z$ true. Any $u$ works. This branch always admits a satisfying assignment. With three or more groups untouched, all are joined by the untouched positive triples. With two untouched, their positive triple with the first queried $z$ still joins them because that value was false. If no $z$ was queried, the triples still all survive. The joining clause has remained in the followed component throughout. One untouched group still has a full quartet of triples. Thus before reaching a leaf at least one variable from every group must be queried on that branch. This uses the restriction and component operations in the [definition on page 5](https://arxiv.org/pdf/2202.08326#page=5).

* The four choices of signs in the first quartet force $`Y_i`$. The other quartet forces $`x_i=y_i`$. Setting every $z$ to one now works for any $u$. This is the direct bypass.
* At every cut through the $x$ block, all distinct prefixes have incomparable keys. No original clause has size at most two, so the relation on literals is identity. The chosen $x$ in each processed group leaves two specific rows on $y,z$ with one sign of $y$. Switching that bit of the prefix leaves the opposite sign. No other remaining row is a subset of either of the first two. No prefix fails an initial test. Thus the full cut has $`2^r`$ possibilities. After $`b_0+2`$ positions the lexicographically first $t$ all start with zero. Every solution starts with one. No prefix retained there extends. This argument defeats any fixed polynomial cap on this family for large enough $r$, with this order and tie break.
* The deletion detector fails since its limit is below $r$. In the deterministic fallback the first unsolved group's first quartet comes before its equality test, and its smallest variable is $z$ there. Each deletion of that $z$ leaves that group binary. Thus the selected set consists of the first $`b_0`$ variables of the $z$ block. In an untouched group the chosen extremes of each first quartet row are $z,u$. The equality rows keep $x,y$. Additional positive triples use only $z$ variables. Consequently the two reachability rows for $`y_i`$ contain just the corresponding signed copies of $`x_i,y_i`$. In the implemented comparison, the highest-index differing position takes precedence and a positive literal follows the negative. This sets the untouched $`y_i`$ to zero. Such a group with positive $`Y_i`$ exists. Even on an inconsistent two-literal approximation this proves a failed check of the original formula for **every** tested valuation.

Both attempts therefore default to primary labels zero. The first two forced $x$ values are $1,0$. Just as in the single wide clause, all $`2G`$ writes and the first two buffer edges leave an extension. Attaching site one to its preceding buffer at zero-based turn $`2G+2`$ is the first wrong prohibition. This time the loss can be far earlier than writing a growing number of primary labels. Solving the example directly says nothing about how to choose a safe reply on unrelated formulas.

## Checks, limits and next test

Run from the repository root with Python 3. The two commands with an argument replay the larger case.

```sh
python3 experiments/writing_boolean_circuits_into_the_signed_pair_bank.py
python3 experiments/solving_unknown_binary_remainders_with_one_bit_per_reply.py
python3 experiments/solving_unknown_binary_remainders_with_one_bit_per_reply.py lost
python3 experiments/merging_compatible_residuals_during_the_signed_history.py
python3 experiments/merging_compatible_residuals_during_the_signed_history.py repair
python3 experiments/hiding_the_forced_prefix_in_connected_ternary_clauses.py
```

* [The rectangle](../experiments/writing_boolean_circuits_into_the_signed_pair_bank.py) tested all sixteen four-bit unit inputs on 57,117 gates and 229,434 commands. An inverted constant in the initial interpreter failed the comparison to direct gates and was corrected.
* Both main algorithms agreed on all 8,785 ordered sources through $`t=11`$, with 5,377 satisfiable. This includes all choices of widths and ordered repetition, empty rows and all-empty inputs. The deletion program was tested on another 1,000 cases with address decoding at $`t=13`$ and on 840 more by circuit evaluation at 19 and 25. The combined program was tested on 512 inputs at 13.
* On the large deletion failure, 35,818,364 gates gave 72,228,600 turns including the final constants. The replay decoded 71,639,108 table and path commands across 245 different product shelves. A command with a constant operand needs no bit. The separate repair had 5,589,873 gates and 11,771,618 turns on all three inputs. It accepted both positive cases and rejected the dead one.
* The [connected check](../experiments/hiding_the_forced_prefix_in_connected_ternary_clauses.py) tests the literal obstruction and prefix comparison. Through seven groups it explicitly compares the full antichain with a half-size cap. At 12, 13, 16, 20, 25 and 32 groups it checks the distinguishing suffix rows and the disconnected pair of reachability rows after the deterministic clipping, with an explicit positive witness. These last checks use the proved projection to the cut and the first two labels, without full circuit execution.

The simulations store no advice for the responding rule. The interpreter represents only the queried positions of the enormous packets. It obtains a gate operand by decoding the band, shelf and column from the offset and looking up the earlier forbidden bits. The Lean results justify these projections on the exact caller. The full schedules, their gate counts and the general solution criteria use the written arguments here. The proofs of arithmetic layout and bit-machine execution in the [caller record](what-a-single-safe-pair-reply-suffices-to-compute.md) remain separate. None of these tests materializes the entire growing sequence of unary tapes.

The mathematical gain is a way to evaluate a large fixed circuit within the very pair prohibitions it will later complete. The sufficient condition still requires finding a solution up to one threshold change. A general proof via the second attempt would have to choose the retained obligations on overflowing cuts so that **some** solution remains, or bypass that step. The example shows that eligibility and tested comparability alone do not justify the lexicographic choice.
