# Which signed response patterns a frozen program must hide

Fix one ordinary frozen column of the [waiting verifier](one-fixed-verifier-that-waits-for-an-actual-error.md#local-acceptance-on-a-frozen-interval). For every sufficiently large $m$ construct $n$ inputs at length $`m^E`$. Compare the actual answers on these same inputs in all the tests below.

* A valid short indexed proof that **any one specified partial or complete pattern is impossible** for these answers forces a real error on this column. For instance, a short proof that the sum of all answers is even suffices. There is no need to prove the value of a single answer.
* If the column is permanent, all these answers are zero. Yet no such short proof exists for **any** missing pattern. In particular no nonempty set of their positions can have a parity certified this way.
* There is a reason to test the full group even if every proper subcollection has already been tested. **Conditionally on permanent agreement somewhere**, another ordinary program on its own column has no such proofs on any proper subcollection, has accurate auxiliary answers, passes the restricted test, and fails the full test on the very first position. Its proof of a full parity fits the same budget. This implication uses the polynomial algorithm supplied by the hypothesis.

I cannot force a short exclusion for an unrestricted ordinary program. The last example changes the program and makes a conditional comparison. It gives no example of unconditional permanent agreement.

## Same inputs and proof budget

Use $`E=i+8`$, $`C=Ek`$ and $`X(y)=h0^{|y|^E-|h|-|y|}y`$ as in the [single rejection test](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#what-has-to-fit). The answer at $`X(y)`$ is $`U(y)`$. Use $D$ for the ordinary opponent's actual clocked prediction on the full word. Take

```math
n=\left\lfloor m^{1/(4C^2)}\right\rfloor,\qquad
s=\left\lfloor m^{1/(2C^2)}\right\rfloor .
```

A fixed nondeterministic program $G$ gets $`z_{a,j}`$ starting with a tag one, mode bit $a$, unary $`1^n0`$, and $n$ bits with a single one in position $j$. The remaining data give $m$ in binary and a copy of $G$'s text. For $`a\in\{0,1\}`$ and $`1\le j\le n`$ put

```math
y_{a,j}=\widehat G\,\widehat{z_{a,j}}\,1^t,\qquad
t=m-|\widehat G|-|\widehat{z_{a,j}}|=m-o(m),\qquad
w_j=D(X(y_{1,j})).
```

Here $`\widehat v=1^{|v|}0v`$. Mode zero offers all proper projections. Mode one also offers the full table. Both modes address exactly the vector $w$ of **mode-one** predictions. Supplying genuine program text when choosing the inputs suffices for $G$ to specify the same inputs again. There is no enumeration of possible texts.

A proposal $c$ of $s$ bits, padded in fixed fields, gives a pattern $`P\in\{0,1,*\}^n`$ and an indexed Boolean derivation. In mode zero require some star. The [local proof rules](when-a-shorter-question-finds-a-real-error-on-the-same-clock.md#local-proofs-on-the-actual-input) apply with the following changes.

1. Use $n$ copies of the equations of the actual run of the opponent up to the full timeout on the specified inputs. Finite control, tape symbols and head marks can be given bit encodings. For each read bit use an XOR scan over cells of their symbol bit times the head mark. The real head is unique. The local equations determine every value, including rejection on a timeout.
2. Admit as extra premises the final output bits specified by $P$. Require a contradiction as last line. Lines can be circuits, and a consequence can use up to three earlier lines. A long list of premises can first be joined by repeated binary conjunctions. Each line and all its explicit names and pointers must fit the output format of the indexing circuit. The complete description including that circuit must fit $s$ bits.
3. The program checking for a defect gets the fixed target data independent of the guess. An address in any input, including the one requested position in the corresponding lane, is locally computable. Syntax, global mode requirements, a wrong axiom or last line, or a false implication can all be tested as before. The last test guesses an assignment on the names in the relevant lines. A fixed multitape machine can check circuit and name consistency by sorting the guessed gate and wire records. The nondeterministic cost is $`s\log^{O(1)}m`$. All input indexing uses binary arithmetic of size $`\log^{O(1)}m`$ per address.

A valid proposal therefore excludes $w$ from the pattern by ordinary induction. For a given $P$ fill its stars by zero, using the first star, if present, to make the total parity even. Denote the completion by $`v(P)`$. It agrees with every specified bit. Use a common total order of descriptions giving first priority to every description of $`(1,0,\ldots,0)`$, breaking ties and ordering all others lexicographically. All descriptions count, with invalid format treated as a defect and default pattern zero where needed.

## Paying twice for priority

For fixed mode $a$, prepare two shorter tests on the same column. In both tests the input data of the auxiliary program start with a zero tag. Neither test uses the label $j$ supplied to $G$.

* $`L(c)`$ is the full word $`X(v)`$ with $v$ asking for a defect in $c$. Its payload has length $`r=s\log^{O(1)}m`$ by the local check.
* $`R(c)`$ asks whether **some earlier** $`c'`$ has $`D(L(c'))=0`$. Its program guesses the earlier description and runs the actual clocked opponent. The length of its payload can be $`u=r^C\log^{O(1)}m`$. This answer concerns the real predictions at the lower level even when one is erroneous.

Choose the two lengths with sufficient fixed logarithmic overhead and unary time padding, growing strictly in the order $`r\lt u\lt m`$ for large $m$. Thus all full lengths exceed the start of the interval. The program $G$ guesses $c$ and accepts exactly when

```math
D(L(c))=0,\qquad D(R(c))=0,\qquad v(P(c))_j=1 .
```

Writing and running both padded inputs uses $`u^C\log^{O(1)}m=m^{1/2+o(1)}`$ steps. This includes the counters and all candidate comparisons. Everything fits the unary allowance $t$. The universal verifier and its exponent six have not changed.

If there is an error on either kind of shorter question we already have a real discrepancy. Otherwise the true vector in each mode is exactly the completion of its **first valid proposal**, or all zero when there is none. Apply this in mode one. If any proposal is valid, agreement of $w$ with that vector makes it satisfy its own excluded pattern. This is impossible. With none valid, only the all-zero vector can agree. The observer can search without a polynomial bound for an actual discrepancy. The acceptance program never performs that search.

Merely guessing any exclusion independently at each bit would fail. Suppose $`w=11`$ and the only certified exclusions are $10$ and $01$. The coordinatewise OR of their completions gives $11$ again.

There is a useful restricted version with just one lower call on a **separate** family. Offer only full pattern exclusions of $`1^j0^{n-j}`$ for $`0\le j\le n`$, and accept a coordinate when some enabled prefix contains it. Under agreement on the defect questions the largest enabled prefix is the true vector. Thus agreement again excludes every valid proposal. Here the budget can grow as $`m^\delta`$ for any fixed $`0\lt\delta\lt1/C`$, with $n$ small enough to fit the explicit patterns and implications. Every nonconstant affine bit equation on the outputs fails on some prefix, since consecutive prefixes differ at just one position. A short proof of such an equation, with room to append the evaluation and contradiction, suffices. This special case does not permit arbitrary incomparable omissions.

## A conditional program passing every proper projection

Suppose there is a permanent column somewhere. By [reading that column at perfect powers](one-fixed-verifier-that-waits-for-an-actual-error.md#exactly-where-progress-could-stop) there is an ordinary deterministic polynomial-time solver $S$ for $U$, with finite exceptions included. Compile the following new program $q$ before choosing a sufficiently generous clock exponent for it. Test it at any fixed occurrence of that header. The inputs now use $G$ for this new opponent.

Read the header, skip the zero gap, and parse the payload. Our program encodings are nonempty so its first one locates the start. At a zero tag run $S$ on the original payload and return its answer. At a one tag erase the mode and copy the selector into a private track. Keep a public template allowing replacement of those bits. Without using the private track, prepare the first $`n-1`$ mode-zero payloads in order and obtain their $S$ answers. Broadcast each answer at its position and the XOR of those answers at the last position. Return the selected value. Time is polynomial since $n$ is read in unary, each call is to the fixed solver on a payload of length at most the input length, and malformed structure can be cut off. No simulation of the machine described by the payload is required by this wrapper.

Let $`u_0`$ be the true vector in mode zero. In both modes $q$ predicts the first $`n-1`$ entries of $`u_0`$ followed by their parity. All shorter answers are correct by $S$. Every possible $`u_0`$ under the selection rule is even, including the default zero. Therefore both prediction vectors equal $`u_0`$. Any valid proper exclusion would now make $w$ satisfy that excluded pattern by the mode-zero rule. Hence none exists. This includes any shorter proof ignoring a position that fits the stated proof format. We get $`w=u_0=0`$.

Still, the following short proof excludes the odd pattern $`(1,0,\ldots,0)`$. Its priority forces the true vector in mode one to be exactly that pattern. The error is a false negative on the first full-mode input.

### Deriving even parity without evaluating the solver

Here are implementation and proof details needed to ensure that the last omission really fits. Use separate public and private symbol tracks with a common head. Keep a private accumulator bit in the finite state, and otherwise let the public control ignore private data. A finite product alphabet or state is encoded by its bits. We may specify total Boolean transition functions, reserving unused states for inert behavior.

1. Through the start of the selector the initial parsing schedule is explicit. Use a unary countdown tape for each self-delimited field, pushing a mark at each one of the length, then removing one at each data bit. Copy that field in parallel. Read the two tags and the unary selector length in the same manner. Skip the gap by a simple scan. The number of scans before the end of the selector is bounded independently of $m$. Each has known endpoints, head positions affine in time on the scan, and symbols given by initial data, fixed marks or copies. Use a one-way input, with no return to earlier positions. At each selector bit save the bit on the private track at a fresh cell, mark that cell with a public one, and put a placeholder in the public template. Leave zero on both tracks elsewhere. No public control branch reads that bit.
2. Thus the initial private symbols across the $n$ executions XOR to their public marker at every cell. After the selector, copy the rest of the input to public storage, then perform all remaining work on those tapes. The differing raw bits are never used again. Finish the one-way copying scan up to the end using the same index arithmetic. Set a permanent public phase bit there. Throughout that phase the transition ignores the external input and cannot return to parsing. Preserve the phase bit on all public states, including unused codes. The public simulation after that scan has equal initial data and equal public transitions in all lanes, irrespective of the length or internal complexity of $S$.
3. After saving the selector leave both its track and the companion marks unchanged. Let the current read values be $`s_j`$ privately and $`s_0`$ publicly. At a read these satisfy $`\bigoplus_j s_j=s_0`$. At each cell a common head mark distributes over XOR, and the scan uses XOR for all partial reads. Equality of public heads and the per-cell relation imply the relation at the read, even without a proof of uniqueness of the head. Start a public accumulator $A$ and each private bit $`B_j`$ at zero. With a common broadcast bit $b$, zero between broadcasts, update by

```math
A\gets A\oplus(b\land s_0),\qquad
B_j\gets B_j\oplus(b\land s_j).
```

   Thus $`\bigoplus_j B_j=A`$ at every step. Use the selector track sequentially on the broadcasts. In a genuine completed run the final broadcast clears $A$. Output $`B_j`$ only on a common normal halt with $`A=0`$. Otherwise output zero, including on timeout. One can freeze the public control and bits at a halt and wire the acceptance flag to this rule. This proves the predicted parity symbolically without a time bound on $S$ inside the proof.
4. To index the derivation, allocate slots in increasing time order for the read gates, finite transition, cell updates and next state, in cell order for each read scan. For the explicit copying scans derive the known bits gate by gate, including read partial sums. A single marked cell gives their values by comparing its position with the scan index. Thereafter derive persistence of the phase bit, equalities of the public work and control bits across the copies and the private XOR equations above. For one gate group gather the required equations and previously derived assertions by a chain of conjunctions, then apply the Boolean implication rule. These implications are the fixed bit update laws, equality under a common transition, and the XOR identities above. Include a last chain gathering the prescribed odd output bits and the parity consequence. Unused slots can hold tautologies.

The time and cell counters have $`O(\log m)`$ bits. Within a group the assertions use $`O(n)`$ gates or names with $`O(\log m)`$-bit addresses up to fixed factors. A circuit printing one line can use a separate copy of the address arithmetic per lane and mask those beyond a requested conjunction prefix. Slot addresses use fixed binary subfields and padding. All scan endpoints and initial copied data in the explicit phase are computed from the parameters and the supplied program text. No slot address depends on a late configuration. This gives $`n\log^{O(1)}m=o(s)`$ bits for the indexed generator including its wire addresses. The hypothetical solver is compiled into a fixed finite control. There is no advice containing its history.

## Comparisons and checks

The classical [proof complexity generator formulation, page 1](https://www2.karlin.mff.cuni.cz/~krajicek/generator.pdf#page=1) studies tautologies saying specified strings miss the range of a function. Here the table is determined by fixed runs, with no seed. The [implicit proof idea](https://www2.karlin.mff.cuni.cz/~krajicek/implicit.pdf) supplies the comparison for indexing. Our cost is the description plus the two opposing calls at their physical padded lengths. We do not supply a short proof of the index circuit's correctness in a separate proof system, or claim a size lower bound for a fixed explicit proof system.

[Four Lean results](../lean/FrozenSignedResponses.lean) at `e79e38884` check the first valid choice, contradiction for the full table, even completion and restoration for proper choices, and parity updates. The machine construction, clock costs and indexing are hand arguments. In a clean signed archive at `e7b4efdaa` these declarations passed Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and only standard axioms. The [finite replay](../experiments/check_signed_answers_on_the_same_frozen_words.py) checked 128 sound two-bit status assignments with one agreement, 6,144 hostile pairs of lower-answer lists including 1,740 cases needing a lower error, 9,329 proper completions and 920,644 forbidden comparisons through eight positions. It also checked private-track dispatch through 513 positions, 43,680 local update laws and 150 symbolic head masks. It parameterizes the solver outputs. It does not run a universal polynomial solver or materialize the large padded inputs.
