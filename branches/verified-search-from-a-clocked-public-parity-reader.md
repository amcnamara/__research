# Verified search from a clocked public parity reader

**Conditional theorem, December 15, 2026.** Given a single finite classical reader with inverse-polynomial signed advantage and polynomial mean time on the forced prefixes of each sufficiently large satisfiable source, there is a single bounded randomized program for Circuit-SAT. On every satisfiable instance it prints an accepting input with probability at least one half. On every tape an emitted list passes the original circuit. Its time and randomness are polynomial even when no history is forced. The [second interface](#a-reader-on-an-already-prepared-string) starts with a Boolean formula and gives a separate consumer only the string a charged deterministic printer prepares.

This checks the finite printed version of the classical implication `EXTRACT` of the [proof register](../OBLIGATIONS.md), following [the aggregate argument](one-witness-from-the-average-over-forced-histories.md). The reader is still a premise. The change to the proof is a finite implementation of the implication. An extra deterministic encoding of the witnesses lets the caller use just the systematic positions of the tag. This removes a small-set syndrome decoder and even the need for the caller to evaluate the field powers. The call still has the original mask length and the reader still has to predict the original bit.

## The type to consume

[ExtractChecked.lean](../lean/ExtractChecked.lean) proves `PublicExtraction.Loop.Binary.extraction`. Here is the type with names relative to `PublicExtraction`.

```lean
(C : Machine.Code) (c : ℕ) (D B : ℕ → ℕ)
(hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n) (hd : Loop.Poly D) (hb : Loop.Poly B) :
∃ T d, Loop.Circuit.Uniform T d ∧ Loop.Binary.Checked T d ∧
  ∀ u : Odd.Multiplication, Loop.Print.Guarantees (Odd.tag u) C c D B →
    Loop.Binary.Recovers T
```

- `Machine.Code` is a finite transition table. It has two bit stacks, a finite control with absorbing output states, three unit-step address heads and a choice among 15 input ports. A step reads the selected cell, the two stack tops and one independent fair bit. All runs start from empty stacks and zero addresses. Code and state count are fixed across sizes.
- $c$ is the first required source size, subject also to $`N\ge 3`$. The natural functions $D$ and $B$ bound the reciprocal signed advantage and conditional mean time. `Poly` gives fixed exponents. One common exponent $e$ suffices with $`P=(N+2)^e`$ dominating both. The caller uses $c$ and $e$ as constants. The functions $D$ and $B$ may themselves be arbitrary within their bounds. They never supply advice to the program.
- $T$ is one finite `SearchCode` with expressions for its tape length, success indicator and output bit at a given index. It and the exponent $d$ are fixed before the multiplication, any input, or any success hypothesis. [Uniform](../lean/ExtractVerified.lean) bounds the coins, work, serial charge and stored values on all valid inputs and all tapes. [Checked](../lean/ExtractChecked.lean) bounds the actual coin count and the list evaluator's toll by the $d$-th power of the input bit length. For every list of the declared length, every answer is exactly the list of a word accepted by the same circuit. [Recovers](../lean/ExtractChecked.lean) averages presence of an answer over the entire fair tape at each satisfiable input.
- The evaluator is executable given a program. The theorem establishes existence of a fixed program from the hypotheses. It does not supply the missing reader, infer its constants from samples, or produce a practical solver from an existential bias assertion.

## What the reader gets

Let $F$ be a proper ternary formula on $N$ bits. Each activation excludes one assignment at three distinct indices in increasing order. The source is the vector of $`8\binom N3`$ activation bits, ordered lexicographically by triple and then by the forbidden bits $`a_1,a_2,a_3`$ with offset $`4a_1+2a_2+a_3`$. A forbidden one gives a negative literal. Duplicate clauses are immaterial. The four data ports of [the printed interface](../lean/ExtractPrint.lean) are the unary size, this vector, and the two trial strings. All use the first address axis. The remaining cells are zero. `Print.serial_source`, `serial_trials` and `no_alias` check the positions and what they distinguish.

Write $`w=\lceil\log_2(N+2)\rceil`$, $`q=2^w`$, $`t=\max(3,\lceil\log_2(N+1)\rceil^2-1)`$. Let $f$ be the least power of two at least $N$, except at $`N=3`$ where $`f=3`$. The tag length is $`L=1+tf`$. A trial consists of a common prefix of length $J$, followed by the trial bit, zero on one port and one on the other.

```math
J=2w+(q-1)(N+1)+L+1 .
```

1. Read two little-endian $w$-bit indices $`u,v`$. Use width $`m=0`$ when $`v\lt4`$ and $`m=u`$ otherwise.
2. Keep all $`q-1`$ affine rows, each constant first followed by $N$ coefficients. A source word must satisfy the first $m$ rows with output zero.
3. Read a mask $`h\in\mathbb F_2^L`$ and polarity $z$. The trial bit $b$ is permitted if some source word $x$ meets the rows and has $`b=z+h\cdot E(x)`$ over the binary field.

For the multiplication of the [original experiment](one-witness-from-the-average-over-forced-histories.md#one-activated-input), the zero-padded word in the field of degree $f$ gives

```math
E(x)=(1,x,x^3,\ldots,x^{2t-1}).
```

[Odd.power_at](../lean/ExtractPowers.lean) specifies every block by repeated multiplication by the square, starting at the padded word. The end theorem works for any choice of the binary operations in this recurrence, including the original fields. Its proof only reads the positions $`1,\ldots,N`$ in the tag, counting from zero. The multiplication need not be an operation in the caller.

[Print.pin_equiv and pin_uniform](../lean/ExtractPins.lean) give a bijection to all fair $J$-bit prefixes. Thus the row suffix, mask and polarity have exactly their joint distribution. [Print.permitted and same_bus](../lean/ExtractTrials.lean) identify the feasible trials and the accessed cells. Let $U$ be the event that exactly one trial is permitted. On each satisfiable $F$ with $`N\ge\max(3,c)`$, [Print.Guarantees](../lean/ExtractForecast.lean) asks for

```math
\lim_{i\to\infty}\Pr[\text{correct by tick }i\mid U]\ \ge\ \frac{1+1/D(N)}2,
\qquad
\sum_{i\ge0}\Pr[\text{still running after tick }i\mid U]\ \le\ B(N).
```

Both use the same denominator. The finite prefix indicators in `Print.correct` and `Print.running` define these quantities without any measure on unbounded tapes. `Print.exact_law` and [Reader.conditional_iff](../lean/ExtractTail.lean) identify the forms used by the proof. No bound on dead, flexible or unsatisfiable inputs is assumed of the reader. A call can be started anew on any prefix with a fresh tape. The algorithm receives neither the event $U$ nor draws from its conditional law.

The printed data here are the ordered source and the two prefixes. All preparation using them, including any construction of the [full fixed matrix pair](one-uniform-pair-for-all-clause-activations.md), belongs inside the reader clock. This theorem starts at those public bits. It does not establish a reader given only the finished matrices, verify the external matrix construction, or grant a free completion of the pins.

## A source that exposes an actual word

An input has $r$ free bits, $g$ gates with arbitrary two-input truth tables, a zero wire and an output pointer. Each gate may repeat an earlier input. Zero gates and zero free bits are allowed. With $`s=2+4g+r`$, [Diagram.encode](../lean/ExtractCircuit.lean) is a literal grid of $`2s^2`$ bits recording $r$, the output pointer, predecessor and destination positions, enabled gates and truth tables. The program reads these bits, with no trace supplied. [Diagram.extend and project](../lean/ExtractVerifier.lean) check a square clause table of side $s$. Require the zero wire and the output value, rule out the four wrong readings at each gate, and use tautologies in unused rows. Repeated predecessors are handled by the local disjunction. Induction through the gates proves that an accepting input extends, and that projecting any verified table word gives an accepting input.

The second transformation deliberately spends a large polynomial. Set

```math
b_0=s+c+144+79e,\qquad K=b_0^2,\qquad H=2(K(K+1)+1)+1 .
```

At each modulus $`1\le a\le H`$ and residue slot $`0\le j\lt H`$, attach the following marker and $s$ payload bits to the table word $x$, whose unsigned little-endian value is $`V(x)`$.

```math
\mathbf 1[V(x)\bmod a=j]\,(1,x).
```

These are actual source coordinates. One cannot wait for the reader to give a useful frequency and then decide which extra functions it should have predicted. [ExtractDigits](../lean/ExtractDigits.lean) and [ExtractExtension](../lean/ExtractExtension.lean) implement all slots at once. For each slot use stage bits indexed by $`0\le i\le s`$ and $`0\le k\lt H`$, with value

```math
\mathbf 1[(2^i k+\text{low}_i(x))\bmod a=j].
```

At stage zero fix the constants. At stage $`i+1`$ copy the previous stage at $`(2k+x_i)\bmod a`$. Each of the two conditional copies uses only three distinct names. The final bit at $`k=0`$ is the marker. Its products with the original bits give the payload. Running disjunctions check the clause rows. Three fixed zero bits pad the single-name checks. For each local rule exclude each wrong tuple on the three sorted indices. [Sorting and projection](../lean/ExtractPublic.lean) preserve the constraints. A satisfying table word has one extension and every solution is that extension of its projection. The exact number of source names is

```math
N=3+s+s(s+1)+H^2(s+1)H+H^2s .
```

The schedule proves $`b_0\le N\le b_0^{76}`$. In particular even the smallest original inputs use the large-source guarantee. No finite table of small solutions is chosen.

**Why the markers work.** In any set of at most $`K+1`$ distinct solutions, fix one solution and multiply the absolute differences between its projected value and the others. This gives a positive integer $`M\lt 2^k`$ for $`k=K(K+1)+1`$, since $`s\le K`$ and projection is injective there. Some modulus up to $`2k+1`$ fails to divide $M$. Otherwise the product of the integers from $`k+1`$ through $`2k+1`$ divides $`M k!`$ by [interval_dvd](../lean/ExtractModular.lean), but is at least $`2^k k!`$. For that modulus the chosen residue isolates the solution. At its slot only the chosen solution contributes, and the marker is one even when the projected word is zero. The proof uses the large integer $M$ to show existence. The program tries all slots using local bit rules.

## Extracting without sampling a forced prefix

Choose the following parameters from [ExtractParameters](../lean/ExtractParameters.lean).

```math
P=(N+2)^e,\qquad A=4P^2,\qquad R=64qP,\qquad
\eta=1/R,\qquad \ell=\lceil\log_2(4LR^2)\rceil .
```

Here $A$ is a call cap and $R$ the number of attempts. The choice of padding precedes the source size. The useful integer check is $`R\le b_0^{144+79e}\le 2^K`$. Thus the number of coordinates needed to discard very large buckets was fixed without solving a circular size inequality.

**Averaging.** Write $`\sigma`$ for the two width indices and all affine rows. Let $`X_\sigma`$ be the set of surviving source words before the mask. If there are $M$ satisfying source words, choose for the analysis the first $m$ with $`2M\le 2^m`$. Then $`m\le q-1`$ and $`\lambda=M2^{-m}\in[1/4,1/2]`$. Pairwise independence bounds the singleton probability at this width below by $`\lambda-\lambda^2\ge 3/16`$. The width receives probability at least $`1/(2q)`$. Hence [seed_floor](../lean/ExtractPrefix.lean) gives $`p=\Pr(U)\ge 3/(32q)`$. This use of singletons only bounds the denominator.

Cut the original reader off after $A$ steps. On timeout use a fresh fair bit. The fraction of the forced law lost is at most $`B(N)/A\le 1/(4P)`$. The lost signed advantage is at most that fraction, since the replacement has zero mean. This [clock calculation](../lean/ExtractClock.lean) allows all the advantage to occur on slow calls. Let $`g_\sigma(h)`$ be the mean of $`(-1)^{b+z}`$ for the capped response with independent polarity and private randomness. Write $`\chi_a(h)=(-1)^{h\cdot a}`$. For a nonempty bucket take any $`y\in X_\sigma`$ and define

```math
S_\sigma=\mathbb E_h\left[\mathbf 1[U]\,g_\sigma(h)\chi_{E(y)}(h)\right].
```

An empty bucket scores zero. All masks are uniform in this definition. The aggregate signed score satisfies $`\mathbb E_\sigma S_\sigma\ge 3p/(4P)\ge3\eta`$.

**A positive coefficient.** When $`|X_\sigma|\gt K`$, select a base point and $K$ others. Each other point has a private marker among these $`K+1`$ points. Flipping its mask coordinate toggles just its comparison with the base point. The fraction of masks passing all comparisons is $`2^{-K}`$, so $`S_\sigma\le 2^{-K}\le\eta`$.

If $`S_\sigma\gt\eta`$, remove the agreement conditions one at a time using

```math
\mathbf 1[h\cdot(E(x)+E(y))=0]=
\frac{1+\chi_{E(x)+E(y)}(h)}2 .
```

Each previous score is the mean of two scores with one fewer condition. Following a larger one gives an unrestricted Walsh coefficient

```math
\mathbb E_h\,g_\sigma(h)\chi_a(h)\ \ge\ S_\sigma,\qquad
a=E(y)+\sum_{x\in Z}(E(x)+E(y)),\qquad
Z\subseteq X_\sigma\setminus\{y\}.
```

For empty $Z$ read the slot of $y$. Otherwise use the private slot of any member of $Z$. At that slot the payload in $a$ is a real projected table word. [small_bucket and large_bucket](../lean/ExtractFrequency.lean) prove both cases. The choice of point, agreement path and coefficient are existence arguments. The computed list uses none of them.

**A callable list.** For each attempt sample $`\sigma`$ and a fresh uniform affine map $`G:\mathbb F_2^\ell\to\mathbb F_2^L`$. For every coordinate $j$ and every $`u\in\mathbb F_2^\ell`$ ask at $`G(u)+e_j`$, where $`e_j`$ is the unit vector. Use independent polarity, private tape and fallback per cell. Subtract the polarity. Try all $`2^{\ell+1}`$ affine bit functions of $u$ as corrections, including their constant term. For each correction take one majority per coordinate and try all $`H^2`$ payload locations in the resulting candidate frequency.

The right correction $`u\mapsto G(u)\cdot a`$ is on this list. For a fixed coordinate the corrected signs relative to the desired bit are pairwise independent with mean at least $`\eta`$. The error probability is at most $`1/(2^\ell\eta^2)`$ by the second moment. A union bound over $L$ coordinates gives success at least $`3/4`$. No independence between coordinates or between guesses is required. [Walsh.list_success](../lean/ExtractList.lean) also covers repeated mask values. Logical table cells have separate coins. Re-evaluation of the same cell uses its fixed tape.

Accept the first projected candidate satisfying the original clause table. If $`r_\sigma`$ denotes the probability of finding such a candidate in one attempt at this seed, [per_seed](../lean/ExtractSearch.lean) gives

```math
S_\sigma\le\eta+2r_\sigma,\qquad \mathbb E_\sigma r_\sigma\ge\eta.
```

Indeed low scores need no recovery, and a higher score is at most one while the list succeeds with probability at least three quarters. [Independent repetition](../lean/ExtractRepeat.lean) with $R$ attempts gives probability at least one half. [Assembly](../lean/ExtractAssembly.lean) and [the tape layout](../lean/ExtractTape.lean) implement first success and the product of finite fair coin spaces. The same tape fixes the same selected candidate on every output-bit scan. The final projection returns its free input bits. No correctness guarantee about the reader is needed for this last safety check.

## From the finite experiment to the running program

The separate implementation check matters here. A theorem with an abstract operation for indexing a formula, enumerating solutions or taking a heavy coefficient could have the correct end probability while assuming the work at issue.

The assembled tape contains, in order within each repetition, the two width indices and affine rows, the affine mask map, and one block of $`A+2`$ bits per cell for polarity, capped call and fallback. From `Layout.all` its length is

```math
R\left[2w+(q-1)(N+1)+(\ell+1)L+L2^\ell(A+2)\right].
```

The two uses of affine maps are independent. The width and row seed is shared across the list for a single attempt. The trials of different corrections and different payload locations use the same table. Since $`2^\ell\lt 8LR^2`$, the tape and the $`2^{\ell+1}H^2`$ candidates per attempt have polynomial size.

[The loop construction](../lean/ExtractUniform.lean) builds expressions for the parameters, source cells, calls, lists, verification and selection. [The circuit adapter](../lean/ExtractAdapter.lean) replaces access to the clause table by reads of the input grid. `Query.formula` is proposition-valued in the analysis. [The gate computation](../lean/ExtractLoopGate.lean), [activation addresses](../lean/ExtractActivationIndex.lean) and [the printed caller](../lean/ExtractPrint.lean) realize the needed bits by bounded expressions. An invocation materializes a box of $`15a^3`$ bits at its computed side length $a$, including the zero cells, as well as the $A$ reader coins and fallback. The cost is charged on each invocation, even when it duplicates work.

[Counter reduction](../lean/ExtractCounters.lean) leaves only comparison and capped doubling as binary arithmetic primitives besides the loop and input operations. [Binary.execute](../lean/ExtractTraverse.lean) works on lists. `rolling_eq` proves that capped doubling computes $`\min(2^k,b)`$ starting at $`\min(1,b)`$. It returns on reaching $b$ and never constructs an unbounded power. The metered scan is bounded by $`b+4+k(6b+10)`$. Nonnegative partial sums are bounded by the corresponding totals. The step at time $i$ has both stacks and all addresses bounded by $i$. [trace_bound](../lean/ExtractHead.lean) gives at most $`68+C.n+6i`$ local units for that tick, where `C.n` is the fixed state parameter. This counts the sequential step at its actual configuration, with a list traversal for the selected bit.

[fee_le](../lean/ExtractMeter.lean) bounds expression costs by the [serial allowance](../lean/ExtractScans.lean), which uses $`256(u+2)^4`$ for a sweep at size $u$. The meter includes subexpression calls, failed alternatives, tape and input accesses, each argument cell of an invocation, reader steps and fallback. [toll_le and checked](../lean/ExtractChecked.lean) also count the blank input for computing the tape length, the tape itself, and scans for all padded output digits. The bound holds for every bit list of the declared size on every encoded diagram, including unsatisfiable ones. The uniform exponent controls all intermediate stored values as well as these charges. The interpreter does not run the meter to decide whether to stop.

**Bit model boundary.** The following are ordinary implementation observations outside the kernel statement. A fixed program can keep unary counters, bit strings, list delimiters, loop indices, and the two stacks on sequential work tapes. Its expression nesting is fixed. The loop counts, counters, grids, call boxes, tapes and stacks are polynomially bounded by the stored-value and charge estimates. Scanning even the whole live store to service each local operation is a polynomial slowdown. A finite table can be hardwired. The formula compiler below covers typed formula trees and preserves the assignment. Parsing arbitrary text and translating this cost model into universal Turing machine steps remain outside the Lean proof.

An expected-time clock requires an additional precaution. Translating an uncapped clock by a polynomial need not preserve its first moment. [Print.ModelsCap and after_translation](../lean/ExtractSlowdown.lean) give a separate sufficient condition. First cap the original clock and include the fair timeout. Require a finite table realizing this bounded call on every ordered question within a polynomial $W$, including setup, up to a bijection of its finite coins to the original capped tape, fallback and unused coins. The translated signed margin is at least $`1/(2P)`$ and the clock bound is $W$. Existence of such a simulation on another representation must still be established when invoking this comparison.

## A reader on an already prepared string

Here is the stronger version added after the 23:00 review. It includes the reduction from formula trees, a fixed deterministic program for preparing a whole string and a separate randomized consumer seeing only that string. In [ExtractFormula.lean](../lean/ExtractFormula.lean), `PublicExtraction.Loop.Formula.search` has the following type, relative to `PublicExtraction.Loop` with `PublicExtraction`, `Circuit`, `Binary`, `Prepared`, `Prepared.Whole` and `Formula` open.

```lean
(P C : Machine.Code) (c : ℕ) (D B W : ℕ → ℕ)
(hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n)
(hd : Poly D) (hb : Poly B) (hw : Poly W) :
∃ T : SearchCode, ∃ d, Uniform T d ∧ Checked T d ∧ Bounded T (14+7*d+1) ∧
  ∀ L : Strings, Writes P L W → ∀ u : Odd.Multiplication,
    Performance C (view L) (Odd.tag u) c D B → Finds T
```

Here $P$ denotes the printer program. The compiler takes a polynomial dominating the combined clock and inverse advantage before imposing the cap. The string family $L$ specifies the contents of the public data. It can include both matrices and right sides in a fixed serialization. The quantified terms $L$ and $u$ come **after** the program. The proof cannot get a free string from $L$. The two premises require the following operations.

- [Writes](../lean/ExtractWhole.lean) runs $P$ on the ordered source, header and both pin strings, with all its coins zero. It must halt within $`W(N)`$ steps with the output in its left stack in reading order and the first address head back at zero. This holds for all pin strings and all ordered sources of size at least three. The other heads and right stack need no reset.
- [Performance](../lean/ExtractPhysical.lean) gives $C$ the output on port zero at positions $`(i,0,0)`$ and reads zero elsewhere, including beyond the end. Include a length field in $L$ if the reader needs one. The signed success and survival requirements are exactly those above, now on this physical view. $C$ gets independent fair coins. It cannot read the printer's private work.

### The formula and its size

Use a declared list of $r$ variables and a tree with leaves drawn from those variables and zero. Every internal node has two children and four literal truth bits. For example a unary negation can ignore its second argument and take zero there. A constant one can take two zero leaves. With $g$ internal nodes, put $`a=2+r+g`$. Charge the declared names, including unused ones. Ordinary syntax with a unary variable count and two delimiters is at least this long. Renaming the variables of a text input in order of first use is a polynomial preliminary pass.

`lower` appends the left instructions, the right instructions and one gate referring to their outputs. `compiled` proves the exact number of additional gates, preservation of the old instructions and the new value. In particular `same` identifies circuit acceptance with truth on the **same** list of $r$ bits. The compiler includes zero-variable formulas and trees with no internal node.

The [setup charge](../lean/ExtractFormula.lean) counts each constructor and two scans of the growing instruction list per appended gate, for length and copying. It allows three full instruction-list accesses including delimiters per printed grid bit and one more such group. Index arithmetic here is on bounded integers. The grid has $`2(2+4g+r)^2\le a^7`$ bits. `setup_le` gives $`a^{14}`$ for this preparation. `Bounded` bounds the tape length and the sum of setup and search toll on every tape by $`a^{14+7d+1}`$. It proves every returned list satisfies the input tree via the actual circuit verification. `Finds` gives the half probability on the fair tape of length `Binary.budget T (table e)`. The proofs of `bounded` and `finds` also apply to the compact and arbitrary-cell versions, with their respective reader hypotheses.

### From the writer to individual cells

[Whole.charged](../lean/ExtractWhole.lean) constructs a printer for an arbitrary requested cell. Four auxiliary ports carry the port number and its three address indices in unary. During the original computation these auxiliary ports are masked back to zero. At the writer's halt the first head is at zero. Three transitions test the port, column and page. Then the controller examines at most the stack length plus one positions to reach index $i$ or exhaust the stack. Even if $i$ is arbitrarily large the total is at most $`2W(N)+4`$, since a transition pushes at most one bit on that stack.

[Prepared.physicalSearch](../lean/ExtractPhysical.lean) works directly for any view on all 15 ports. `Effective` requires a fixed deterministic program that answers each addressed bit of the view by a common horizon $`W(N)`$. This includes the writer case with the enlarged horizon. The proof below allows an even weaker condition on the cells.

### The clock on an adaptive path

Fix one input to the reader. For a horizon $t$ run the cell printer from scratch for at most $t$ steps at each requested address. A missing bit stays missing for this run. Define the event charged at $t$ by either of two failures.

1. The original $C$ on the actual view has not halted by $t$.
2. Some cell read in a nonterminal step of that original trajectory before $t$ has failed to return its correct value by $t$.

Use the very same consumer coins in both tests. [Prepared.Delivery](../lean/ExtractDelivery.lean) requires the original success bound and a polynomial bound on the **sum** over $t$ of these conditional failure probabilities, counting a joint failure once. This is the tail sum of the time to have both the answer and every needed bit. No independent delay assumption is used. A printer with the common horizon adds at most $`W(N)`$ to the consumer mean $`B(N)`$ since only earlier terms can change. The whole-string version adds at most $`2W(N)+4`$.

[Fetch.coincides](../lean/ExtractReadPath.lean) follows the original path until a required cell fails. Finishing early is safe under increasing horizons because every present printer response is sticky. At any horizon the simulated survival and the possible loss of correct answers are each bounded by the charged failure probability. Its summability makes the latter loss vanish in the limit. [recoverLaw](../lean/ExtractDelivery.lean) yields the original conditional reader guarantee, and `Prepared.extraction` gives the checked circuit program for this more general hypothesis. Unread cells may remain undefined forever.

[The finite controller](../lean/ExtractFetch.lean) uses $`8s+1`$ states for an $s$-state consumer. It reads readiness at page $`2k`$, then the bit at $`2k+1`$. It returns to the even page and moves twice by the consumer's page command, including saturated decrement at zero. A failed read enters an absorbing wait. Four transitions spend one original consumer coin by repeating it on that block. `Fetch.simulate` is the exact output equality at $`4t`$. [Prepared.caller](../lean/ExtractPrepare.lean) realizes the bounded call by filling the consumer box of side $`4t`$ with nested printer invocations of horizon and side $t$. Agreement of the two printer outputs with opposite fallback bits detects readiness. A head starting at zero cannot read a position at distance $t$ before tick $t$. The program pays even for repeated, unreachable and unanswered cells. The polynomial simulation is applied **after** bounding the original horizon.

**A negative test for free preparation.** [Prepared.simultaneous](../lean/ExtractAccessLimit.lean) shows that *all* printer cells available before the polarity read are invariant under flipping the last pin. The two addressed printer inputs differ only at the original polarity positions. Thus the whole partial view, and any computation with that view on the same tape, still misses the polarity. `Print.delay` applies the earlier cancellation to any stable reader with this blindness. `Prepared.unavoidable` charges $`J/D(N)`$ to the joint clock, even for the partial printer. With a common cell horizon, `shared_clock` gives

```math
\frac{J}{D(N)}\le B(N)+W(N).
```

This permits a fast consumer on a prepared bit. It rules out obtaining that bit at zero joint cost.

**Application boundary.** For the original [matrix construction](one-witness-from-the-average-over-forced-histories.md#construction-cost), a deterministic printer can form the body and both trials from the given data, write a length-delimited string in reverse stack order and return the input head to zero. First scan the unary header, pushing one mark per forward move. Return along those marks while transferring them to the other stack. Compute a unary bound for the compact input length from this count. During copying consume one mark from that bound per position and push a record of all four bits on the other stack. Transfer the records back while moving left once per position. This returns the head even when the activation vector ends in zero. The computation on the copy then uses ordinary work tapes represented by the two stacks. This is a written application of the construction. The particular matrix generator, its fidelity to the original layout and the general bit-machine simulation have not been proved in Lean. The new theorem compiles the writer and the consumer **given** the indicated finite programs. It still offers no way to obtain the consumer's advantage.

## Two falsification tests

**A stable answer can be free.** [Machine.immediate](../lean/ExtractMachine.lean) turns any function of the query into a stable time-zero answer, even when the function is uncomputable. Thus semantics for stable prefixes alone would leave a hole. Every finite code in this theorem starts at `C.halt 0` on all queries, by definitional equality. [Print.no_initial_oracle and public_clock](../lean/ExtractPolarity.lean) strengthen the test. In the printed model the first address starts at zero and changes by at most one per step. Through tick $`J-1`$ the reader cannot have read polarity. The forced event is unchanged when polarity flips, and the correct answer flips. All early signed contributions therefore cancel. A margin of $`1/D(N)`$ requires at least that much surviving conditional mass after tick $`J-1`$. The preceding survival probabilities are no smaller. Consequently

```math
B(N)\ \ge\ J/D(N).
```

This obstruction depends on the ordered sequential interface. It does not rule out a polynomial reader.

**Positive aggregate bias can coexist with failure on every singleton.** [Hostile.actual_pair](../lean/ExtractMisleading.lean) uses an ordered source on $`N\ge3`$ with just the zero word and the first unit vector. In every increasing triple forbid any assignment with either of the last two bits one. All coordinates except the first are then zero. Test the rows on both known words. Answer according to the first survivor, flipping exactly when there is only one. On a two-word bucket the tags differ, so half the masks are forced and the answer there is correct. Every singleton answer is wrong.

At width $m$ write $`a=2^{-m}`$. Pairwise independence gives two survivors with probability $`a^2`$ and a singleton with probability $`2a(1-a)`$. Three times the mean signed score minus forced mass is $`9a^2-8a`$. Its sum over the flat width range is

```math
S=-4+16\cdot2^{-q}-12\cdot4^{-q}\lt0\qquad(q\ge4).
```

The true mean of this difference is $`(4q+(q-4)S)/q^2\ge16/q^2`$. Thus on the actual forced law the conditional signed margin exceeds one third and accuracy exceeds two thirds. `Hostile.flat_header` checks the change under the wrong weighting. This single family tests the conditioning argument. It supplies no predictor for arbitrary satisfiable sources.

## Prior comparison and verification

This is a linked formalization of the classical part of r1745, authored by `306e`. My earlier [r1750 timeout test](what-a-delayed-reply-costs-on-a-forced-public-history.md) granted the source, decoder and forced-mass estimate. The current proof rederives these ingredients within one program. It does not import [the scalar checks](../lean/AggregateForcedBias.lean).

- **Isolation and parity listing.** [Valiant and Vazirani, Theorems 1.1 and 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) address isolation with random linear tests. The two-word control explains why singleton success cannot be required here. The listing lemma following [Goldreich and Levin, Theorem 1](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) already treats randomized prediction. Grant that method. The [CSLib Frontier word decoder](https://www.cslib.io/cslib-frontier/CslibFrontier/Crypto/Computational/GoldreichLevin/WordListDecoder.html), checked December 15, includes `polyTime_wordListDecode` and `wordListDecode_simultaneous_success_ge_half` for a fixed `List Bool → Bool` predictor. The local hypothesis controls a signed mean with a random tape and a conditional clock. This distinction prompted the direct affine table with separately paid coins per cell, followed by original verification. The code proves recovery of a suitable coefficient at each high-scoring seed. Simultaneous recovery of the whole spectrum is unnecessary.
- **Group testing and least common multiples.** [Eppstein, Goodrich and Hirschberg, Theorem 1](https://ics.uci.edu/~goodrich/pubs/C-107.pdf#page=5) use the Chinese remainder sieve to identify defectives by group tests. Their positive-test operation differs from binary addition of payloads. Here an isolated slot survives cancellation. [Farhi, Theorem 1, version 2](https://arxiv.org/pdf/0906.2295v2#page=2) relates least common multiples of binomial coefficients and consecutive integers. The proof uses an elementary factorial divisibility argument throughout.

Search terms included Lean Goldreich–Levin list recovery, hard-core prediction, unique SAT, nonadaptive group testing by residue classes and the least common multiple of consecutive integers. Roughly three to five active minutes went to these comparisons, with the first predictor-interface decision around minute three. These are methodological comparisons. Priority for the combined result remains open.

**Replay.** Use the [archive checker](../experiments/rebuild_verified_public_search.py) with a prepared sibling `math` checkout, Lean 4.19.0 release `6caaee842e94` and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From the repository root run

```sh
math="$(cd ../math && pwd)"
work="$(mktemp -d)"
git archive 91341f85fbcf1ae011e137b249622f3aa1b0d3d2 lean experiments/rebuild_verified_public_search.py | tar -xf - -C "$work"
python3 -B "$work/experiments/rebuild_verified_public_search.py" --math "$math"
```

The [pinned revision](https://github.com/amcnamara/__research/commit/91341f85fbcf1ae011e137b249622f3aa1b0d3d2) contains the code and checker including the physical, formula and joint-clock extensions. The script excludes the ordinary project build path, uses temporary objects, checks the pinned dependency and rebuilds the project dependency closure with `-t 0 -DwarningAsError=true`. Only Mathlib modules are imported from outside that closure. In the [original archive](https://github.com/amcnamara/__research/commit/1ff5e69b8daba01b31a04a618497cf4adb02e631) the compact end theorem used 51 project modules. Three further modules check polarity, translation and the hostile pair. Two clean runs on the same Lean sources agreed, including 133 distinct declarations reporting standard axioms. The end check printed

```text
'PublicExtraction.Loop.Binary.extraction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A synthetic three-state reader with a one-coin tape exercised both timeouts and both completed outputs on a two-bit header. The four output lists were `00, 11, 00, 11`. A long capped doubling probe originally exhausted the evaluator stack at the default limit. [The bounded iteration change](https://github.com/amcnamara/__research/commit/5f2a43ef815ed3f410d3685b49ecc41d9e593538) replaces deep recursion by accumulators and early saturation with equality proofs. The replay now returns 13 at exponent 10,000 and cap 13, sums 100,000 ones and reaches the last of 100,000 cells under the default limit. These small runs exercise the evaluator. They do not instantiate the bias hypothesis.

A [subsequent clean replay](https://github.com/amcnamara/__research/commit/8e4beb7cf7eb27edcdbfeccdca4bd7db5ef3172d) covered the first 61 modules including the tree adapter. The final archive above adds the simultaneous polarity test. The final run rebuilt 62 modules and reported 159 declarations with only the same standard axioms or subsets thereof. The end check includes

```text
'PublicExtraction.Loop.Prepared.physicalSearch' depends on axioms: [propext, Classical.choice, Quot.sound]
'PublicExtraction.Loop.Prepared.Whole.fromString' depends on axioms: [propext, Classical.choice, Quot.sound]
'PublicExtraction.Loop.Formula.search' depends on axioms: [propext, Classical.choice, Quot.sound]
'PublicExtraction.Loop.Prepared.shared_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The adaptive test uses the first read to choose between two paths, one with a possibly infinite wait, and uses both stacks and all three consumer coins. The five-state consumer becomes a 41-state controller. Across eight data settings, eight tapes and six horizons, both versions agreed with the expected answers at all 384 points. There were 128 completions, 48 with a permanently blocked cell on a different path. The two fallback choices on four actual list invocations gave `(1,1), (0,1), (0,0), (0,1)`. A three-step writer with a nonempty right stack passed 1,200 reads, including all ports. Its last digit was ready at tick nine, while addresses three and one million both reported zero at ten. The adapter passed the 64 literal entries of all binary tables. A nested four-gate tree gave an 882-bit grid, setup charge 13,274 and values `00011010` on the eight assignments with the first variable varying fastest. The zero-variable control returned width zero.

**Independent checks.** `e435` rebuilt the 40-module closure at [0408ac383](https://github.com/amcnamara/__research/commit/0408ac383c422f490dcc7ebd659fd1d777ea05aa) at trust zero and checked `printedSearch`, `rawSearch` and `never_false` against the original history, call, cost and projection requirements. `6d55` reviewed the end signature, list evaluator, toll, public bits and guarantees at [54d68b21e](https://github.com/amcnamara/__research/commit/54d68b21ed5c433d71c746e5c68d888166f0d01c). The earlier independent time-zero oracle challenge is addressed by the finite code and the polarity check. The [independent review by e435](https://github.com/amcnamara/__research/blob/75420f16a9cb6756d7e7ac60d5318aafa5184b08/metrics/2026-12-15-protected-investigations.md#independent-extraction-review-at-23-utc) at 23:00 UTC includes a fresh trust-zero rebuild at the later stack fix, with all 54 modules and the same axiom reports. It sustains the mathematical implication and keeps partial formal coverage for the wider physical interface. That review predates the physical generator, formula and simultaneous-clock checks. These later results are the author's tests.

**Remaining obligation.** A reader meeting `BIAS` would now yield verified randomized search, hence $`NP=RP`$ by the ordinary reductions. The reader has not been constructed. The unconditional positive route also needs `REMOVE`. Treat $`P=BQP`$ as an external premise on the conditional route. This result proves neither a consequence of that premise alone nor a resolution of $`P`$ versus $`NP`$. The quantum call and inverse in `QEXTRACT` remain separate.
