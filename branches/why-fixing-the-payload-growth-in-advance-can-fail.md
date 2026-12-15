# Why fixing the payload growth in advance can fail

**CLOCK, r1852.** The [fixed verifier with a changing payload](one-fixed-verifier-that-waits-for-an-actual-error.md) has a sharp quantifier restriction. If $`\mathrm P\ne\mathrm{NP}`$, some subpolynomial width suffices. Can we prescribe such a width before starting the diagonal? Even allowing a factor depending arbitrarily on the opposing clock, a proof from the separation and the quantum collapse alone would have to use a nonrelativizing step.

Fix **any** total computable $`f:\mathbb N\to\mathbb N`$ with $`f(N)+1=N^{o(1)}`$. There is a recursive oracle $A$ such that

```math
\mathrm P^A=\mathrm{BQP}^A
\subsetneq\mathrm{UP}^A\cap\mathrm{coUP}^A,\qquad
\mathrm E^A=\mathrm{NE}^A .
```

It has all the following properties with that **same** $f$.

1. Every $`\mathrm{NP}^A`$ language with at most $`2^{f(N)}`$ positive words of each sufficiently large length $N$ is in $`\mathrm P^A`$. The positions can be arbitrary. More generally a polynomial-time predictor accepts all the positives, and is exact at every sufficiently large length that meets the bound.
2. No single verifier can force an error on every program's own column when only the last $`w(k) f(N)`$ bits of the tail are free. Here $`w:\mathbb N\to\mathbb N`$ can be any function with finite values, without an effectiveness condition. One oracle works for all such $w$.
3. Even with unrestricted tails, no such coverage is possible if we require at most $`2^{w(k) f(N)}`$ jointly positive words per column per length. This still holds when coverage and the count are both restricted to a fixed $`\mathrm{NP}^A`$ predicate on the full word.

The second and third statements use an ordinary program syntax admitting inert padding, specified below. They hold for all sufficiently large $k$ on suitable padded programs with the **same executable part**. An error may be of either sign. We use the [column convention](one-verifier-against-every-padded-polynomial-clock.md#accounting-for-the-input) with full input length $N$, clock $`(N+2)^k`$ and $`\widehat v=1^{|v|}0v`$. Distinct words are counted once regardless of certificate multiplicity.

The order is $`\forall f\,\exists A`$. No single recursive oracle can do this for every $f$ at once. Indeed the preceding fixed verifier relative to such an oracle would give an actual hard language whose payload bound is itself total computable, since the oracle is recursive. Its single designated header at each length gives a **global** bound on the number of positives. It would contradict item 1 with that bound.

### Comparisons

Grant the sparse and tally equivalence of [Hartmanis, Immerman and Sewelson, pages 162–164](https://cics.umass.edu/~immerman/HIS85.pdf#page=5), the summary oracle and response vector count in [Allender, Theorem 1, pages 9–11](https://people.cs.rutgers.edu/~allender/papers/mst.upsep.pdf#page=9), and the quantum collapse comparison of [Fortnow and Rogers, version 1, Theorem 4.2](https://arxiv.org/pdf/cs/9811023v1#page=9). The historical comparison in Allender's introduction includes the earlier oracle results of Dekhtyar, Wilson and Kurtz. The usual polynomial census would require too much time on the allowed lists here. We use short residues and space-bounded access to the auxiliary tags. The [positive threshold construction](the-exact-clock-threshold-with-hidden-keys.md) already controls a fixed polynomial number of accessible summary answers. In the present case there can be superpolynomially many, and reading the whole vector in polynomial time would invalidate the simulation. The new estimate allows one dictionary serving all descriptions at a given scale, selected after the shorter answers are fixed. Priority beyond these comparisons is open.

## The query interface

Let the full oracle be $`A=G\oplus F\oplus Z`$, with fixed disjoint tags. A bound on addresses includes all writing. Lengths specified inside a tag are payload lengths, so a bound $s$ on total query length also bounds every payload by $s$. Malformed queries have value zero. Use the following computable numbers.

```math
\begin{aligned}
a_N&=\lceil\log_2(N+2)\rceil,\\[0pt]
u(N)&=\max\{a_N,\min\{N,f(N)\}\},\\[0pt]
b(t)&=(t+1)^4+\max_{1\le m\le 2^t}u(m)^2.
\end{aligned}
```

Thus $`b(t)=2^{o(t)}`$ by first bounding individual large arguments by any prescribed positive power, then taking the maximum with the finitely many earlier terms. The difference $`b(t)-b(t-1)`$ is at least $`(t+1)^4-t^4`$. We need no computational efficiency in the definition of $f$.

**Keys.** For every binary $x$ of length $`n\ge1`$ the only valid hit on $`G(x,w)`$ is its key of length $3n$, with address obtained by concatenation. All keys are all-zero except at

```math
n_0=2^{16},\qquad n_{i+1}=2^{n_i}.
```

At each such $n$ we will choose the entire table $g$ of true addresses simultaneously. Its first key bits give a language in $`\mathrm{UP}^A\cap\mathrm{coUP}^A`$ by guessing the full key for either sign. Set its empty-word value to zero.

**Space tag.** The bit $`Z(v)`$, on a payload of length $L$, simulates a deterministic machine with access only to $F$, with at most $L$ work cells including all query cells. Use an encoded program and encoded input followed by blank padding. Reject overflows and nonhalting computations by a configuration counter. The configuration description takes polynomially many bits in $L$, including head positions, state and symbols. Each computation is therefore evaluable in polynomial space with $F$ and depends on $F$ only through length $L$. Conversely any fixed deterministic polynomial-space computation with that access reduces to a single query by padding to its space bound. A call to $Z$ cannot directly ask $G$.

**Auxiliary tags.** Within $F$ give each type its own fixed tag. The following lengths exclude the type tag. All remaining positions are set to zero.

* Supply the bits of $u(N)$ on input $N$ in unary and a requested bit index. The cost of recovering the clipped value is polynomial in $N+2$. These data depend only on the originally fixed function.
* For $`t\ge1`$ and $`z=\widehat e v`$ of length at most $b(t)$, store $`Y_t(z)`$ as $`\widehat z`$ padded with zeroes to length $`2^{t+1}`$, provided it fits. The answer is whether nondeterministic program $e$ with the **full** oracle accepts $v$ within $`2^t`$ steps. Any recursive access to $F$, including through $Z$, uses strictly shorter payloads.
* At scale $`s=2^t\ge n_0`$ take $n$ to be the largest tower length at most $s$. Supply a status bit and a copy slot at length $8s$. The scale is called hidden when $`16 b(t)\le n`$. The status states whether it is hidden. At other scales the copy slot gives $`G(x,w)`$ for every row of length $n$. The copy slot is empty at hidden scales.
* At a hidden scale supply the membership bits of a dictionary $`K_s\subseteq g`$ of size strictly less than $`s 2^{b(t)}`$, at length $`s^2`$. The dictionary will be chosen using only the current table, earlier tables and the prefix of $F$ through length $s$. At other scales use the empty set.

The status, copy and dictionary slots can use separate types. For the last two types use the fixed $4n$ bits of the address followed by zero padding. The scale is recovered from the slot length. Each scale has only one relevant tower length. The copy slots give no table information on the hidden portion of a stage. For example, if $s$ is hidden and an earlier copy at the same $n$ fits through $s$, its scale was hidden too by monotonicity of $b$.

Once $G$ is fixed, the rules define $F$ in increasing order of length. In particular to test a circuit using $Z$ at size $s$ we need only $F$ through length $s$. The current dictionary is strictly later. This order also permits a finite stage construction of $G$ as shown below.

## Why the compact answers suffice

Take $`t=O(N+1)`$ sufficiently large for a fixed NE machine's time $`2^t`$. Its data fit the length cap $b(t)$, so the summary gives $`\mathrm E^A=\mathrm{NE}^A`$. In fact every nondeterministic $`2^{o(N)}`$ time language can be decided in time $`2^{\epsilon N}`$ for every fixed $`\epsilon\gt0`$ by the same argument with $`t=\lceil\epsilon N/2\rceil+O(1)`$. This rules out every individual positive constant threshold of the [earlier rate test](one-verifier-against-every-padded-polynomial-clock.md). We now handle widths far above that scale.

### Recovering positive inputs without their locations

For any set $S$ of at most $B$ positive $N$-bit strings interpreted as integers, the following is exact.

```math
x\in S
\quad\Longleftrightarrow\quad
\forall d\in\{1,\ldots,2(NB+1)\}\quad
\exists y\in S:\ y\equiv x\pmod d .
\qquad (1)
```

For a nonmember the product of $`|x-y|`$ over $S$ is positive and at most $`2^{NB}`$. If the right side holds, every modulus through $`2m`$, $`m=NB+1`$, divides the product. So does $`\binom{2m}{m}`$. Indeed for each prime the highest power occurring in the binomial coefficient is at most $2m$ by the factorial valuation formula. But the coefficient is at least $`2^m`$ by its successive ratios. This is impossible. The converse is immediate even if the set is larger.

For item 1 put $`B=2^{a_N u(N)}`$. Take $S$ to be the positive inputs of a fixed NP language at length $N$. A deterministic machine with $F$ and polynomial space enumerates **all** the moduli in (1). For each it computes the residue of $x$ and asks $`Y_t`$ for the existence of an $N$-bit positive with that residue. The nondeterministic program guesses the input and certificate and checks the residue and verifier. Taking $`t=c a_N`$ with a sufficiently large fixed integer $c$ pays its polynomial time. The data in a query are only the fixed machine, $N$, the modulus and the residue, of total length

```math
O(1+a_N+a_N u(N))\le b(t)
```

for all sufficiently large $N$, by the square term and fourth power in the definition of $b$. All numeric fields can use self-delimiting encodings. The address $`2^{t+1}`$ fits in polynomial space. A single padded query to $Z$ executes this full loop. At all large lengths the result accepts every true positive. When $`|S|\le B`$ it is exact. The finitely many initial lengths of a language can be built in. For large $N$, $`u(N)\ge f(N)`$.

### Keeping one program while changing its header

For clarity use a syntax where $`p_\ell=\widehat p\,0^\ell`$ runs the compiled program $p$ with the suffix ignored. This can also be arranged by an efficiently constructible string of unreachable states with a readable active part. The size of a clocked input includes every bit of this code. Fix the proposed NP language $V$ and an NP permission predicate $R$ on whole words, all relative to $A$.

Use a program $p$ performing (1) on the current column, with $S$ consisting of the words accepted by both $R$ and $V$. The checks of column, length and the two predicates belong inside the guessed computation. The compact data also include the executable part $p$, $`\ell`$ and $k$. They are read from the **input header**, so the program need not contain its own code. The summary program reconstructs $`h=\widehat{p_\ell}\,\widehat{\mathrm{bin}(k)}`$ from these data. This takes polynomial time in $N$. The predictor can reject when $`k\gt N`$. We use only columns with $`N\ge k`$ throughout. Then the added data cost $`O_p(1+\log N)`$ bits since both $`\ell`$ and $k$ are at most $N$. There is one polynomial time bound on the predictor independent of the inert suffix and the clock. The choice of $c$ can be based on the two given verifiers and on a uniform decoder with the executable part supplied as data. Any constant code overhead is absorbed for sufficiently long headers.

Fix any sufficiently large $k$ to cover the predictor's polynomial, **then** choose $`\ell`$ so large that all lengths in this column are at least $k$, pass the fixed size checks, and have $`a_N\ge w(k)`$. The predictor accepts every member of $S$, so every one of them is a jointly positive word. A permitted error at any length forces

```math
|S|\gt B=2^{a_Nu(N)}\ge 2^{w(k) f(N)} .
```

This proves item 3. No size or computability bound on $w$ entered the predictor.

For item 2 use as $R$ the larger permission set that the tail vanishes before its last $`a_Nu(N)`$ bits. This is deterministically checkable with $F$. There are at most $B$ such words on the column, so the predictor is always exact there. The permitted inputs in item 2 are among them. This argument uses the location of the free bits. For arbitrary locations, item 3 requires that the permission predicate itself be given in NP, or one can count all jointly positive inputs on the column.

## Choosing keys that survive the extra access

Fix a tower length $n$ after earlier tables have been fixed. Choose a trial table by independently selecting one uniform $3n$-bit key in each of $`M=2^n`$ rows. First establish upper bounds on two fractions of excluded tables. All estimates include the information available from the earlier auxiliary tags.

### Information through a hidden scale

At a hidden $`s=2^t`$ the relevant part of the $F$ prefix through length $s$ can be specified with at most $`L_t=2^{b(t)}`$ bits, given the public length rules and earlier fixed tables. The only unknown data are the summary answers and the lists for earlier dictionaries within this same tower stage. One bound on their total description length is

```math
t\,2^{b(t-1)+1}
+(t+1)(4n+1)\,2^{\lfloor t/2\rfloor+b(\lfloor t/2\rfloor)}
\ \le\ 2^{b(t)} .
\qquad (2)
```

The first term allows all compact words, even invalid ones. A dictionary with slot length at most $s$ has scale at most $`2^{\lfloor t/2\rfloor}`$. Encode it by a sorted padded list of addresses with one presence bit per entry. All slot ranges and capacities are known, including those of empty lists. This gives the second term. For $`t\ge16`$ and $`n\le 2^t`$, the left side is at most $`2^{b(t-1)+3t+5}`$, covered by the fourth-power increment. There is no charge for arbitrary answers to $Z$ **in addition** to this information, since the bounded space oracle is determined by the prefix.

### A common dictionary for all short descriptions

For a fixed candidate prefix from (2), take a menu of at most $`2^s`$ explicitly encoded quantum circuits including inputs, each encoded in $s$ bits with designated inert padding. Require at most $s$ queries, each using at most $s$ address bits. Use the [same exact gate convention and query weights](the-exact-clock-threshold-with-hidden-keys.md#one-dictionary-for-a-reference-computation) with $`r=s`$ and $`\tau=s^{-6}`$. All oracles other than the current key rows are fixed by the prefix, shorter tables and public rules. In particular a circuit can query $F$ or $Z$ coherently. Its reference weights at dictionary $d$ are computed by replacing the current membership table with the indicator of $d$.

Say a dictionary works if no descriptor has a bad run starting from it. As before, a bad run can add $s$ fresh true heavy addresses, or it can add $`j\lt s`$ and reach a light remainder with mass at least $`(s-j)\tau`$. The count starts **after** the initial dictionary. We need, for all except a small fraction of tables $g$, a single $`d\subseteq g`$ with $`|d|\lt sL_t`$ that works.

Consider tables having no such dictionary. Start with the empty set. Repeat the following $`L_t`$ times, never observing whether any guess was correct until the very end.

1. Guess a descriptor uniformly from the $s$-bit strings. Use the current set of recorded addresses as the initial reference dictionary.
2. Guess $s$ more addresses by the [weighted procedure](the-exact-clock-threshold-with-hidden-keys.md#one-dictionary-for-a-reference-computation). Fail on repetitions anywhere in the experiment. The independent fair decision on whether to update the reference applies only within this batch.
3. For the next batch use **all** recorded addresses, even those recorded while the reference was held fixed.

On any such table, conditional on success so far, the dictionary size before each batch is below $`sL_t`$. Some bad descriptor exists even if its identity depends on all earlier guesses. Guessing it and following the bad run succeeds with probability at least $`2^{-s}(\tau/2)^s`$ per batch. Conversely each leaf of this single guessing tree requires $`sL_t`$ distinct true addresses. For a random table the chance all of them are true is at most $`2^{-3nsL_t}`$. No assumption of independence conditioned on a chosen dictionary is being made. Comparing gives the fraction without a working dictionary at a fixed prefix at most

```math
\bigl(2^s(2s^6)^s\,2^{-3ns}\bigr)^{L_t}
=2^{(2+6t-3n)sL_t}
\le 2^{-2nsL_t}.
```

Here $`16(t+1)^4\le n`$. Accounting for any of the $`2^{L_t}`$ possible prefix descriptions still leaves at most $`2^{-nsL_t}`$. There are fewer than $n$ hidden scales since $`t\lt n`$, so the total excluded fraction is less than a quarter.

The delay is important. For instance with two true addresses, one probe, and a dictionary of at most one address, a fixed bit choosing one of the two as the sole weight-one probe is harmless. Include that address. But if the bit is allowed to read the current dictionary and choose an address missing from it, no such dictionary works at threshold one. This is why we price the **earlier** descriptions before guaranteeing the new one.

### Lower bound against ordinary deterministic programs

If a hidden scale exists let $q$ be the largest one. It is less than $`2^n`$, the next tower length, since its exponent $t$ satisfies $`16(t+1)^4\le n`$. For any fixed constant $c$ a power of two at least $`n^c`$ is hidden eventually, taking $`t=\lceil(c+1)\log_2 n\rceil`$ and using $`b(t)=2^{o(t)}`$. Thus $q$ eventually pays for **every** fixed polynomial.

Target one deterministic program at each tower stage, repeating each infinitely often. Allow it $q$ steps per input, interpreting timeout as rejection. Apply the [adaptive prediction bound](the-exact-clock-threshold-with-hidden-keys.md#how-many-vectors-can-one-program-predict) at that largest scale to the $M$ predictions together. For a fixed prefix only the $n$-bit rows of $G$ are unknown, and each label has $`2^{3n-1}`$ possible key tails. The fraction of trial tables on which **any** advice vector from (2) lets it make at most $`M/4`$ mistakes is bounded by

```math
2^{L_t-M/8}\left(1+2^{1-3n}\right)^{Mq}\lt 1/4 .
```

Indeed $`L_t\le2^{n/16}`$ and $`Mq\,2^{1-3n}\le 1/4`$. The comparison permits the use of every legal bounded-space query and even all the accessible summary bits at once. When there is no hidden scale, skip this program test and use the default table.

### Existence, effectivity and the quantum simulation

The two excluded fractions sum to less than one. At each stage use the lexicographically first table meeting both tests, even when the prefix strings used for testing include unrealizable descriptions. Interpret malformed descriptions by fixed defaults. No later table can change those tests. For the actual prefix, choose the first suitable dictionary in fixed order, using exhaustive search. This defines the slots successively with no cycle. In particular $`s^2\lt 2^n`$ at hidden scales. For choosing a table we need only finitely many candidate prefixes and circuits, the computed length rules and the earlier tables. Exact path probabilities are rational. To evaluate actual $F$ slots recursively, the program in a summary cannot use that slot or any later one, and the test defining each dictionary sees shorter slots only. These are finite computations, with no efficient construction asserted. This proves recursiveness. The language of label bits defeats every deterministic polynomial-time machine, including machines using the actual summaries.

For the other direction choose an explicit circuit size padded to a power of two $s$ covering the description with input, all lengths, query counts and an encoding of the wires. This is polynomial in the original time. If there is no tower length at most $s$, every query to $G$ is determined by the public rule. Otherwise find the largest such $n$ by capped arithmetic. All previous tables can be read explicitly since $`2^m\le s`$ at each previous length $m$, so enumerating even all $4m$-bit addresses costs at most $`s^4`$ per length. A status query at length $8s$ resolves whether the current table has a late copy. With a copy, the whole computation can be evaluated in polynomial space with $F$ given the older tables, hence by one $Z$ query.

At a hidden scale the deterministic simulator can test initial membership in $`K_s`$ by a **single** $F$ query of payload length $`s^2`$. It never reads out this entire set. Inside a polynomial-space reference evaluation, answer the current $G$ queries by this test together with the at most $s$ explicit hits learned later. The original shorter $Z$ gates are evaluated by their ordinary deterministic polynomial-space algorithms with $F$, reusing work space. Thus all the reference prefix weights can be compared by polynomial-length calls to $Z$ even when $`|K_s|`$ is superpolynomial in $s$.

As in the [earlier simulation](the-exact-clock-threshold-with-hidden-keys.md#implementing-the-deterministic-simulation), at most $`s^6`$ heavy prefixes survive per depth, and we directly query $G$ on the remaining heavy candidates. Every update adds one new hit, and fewer than $s$ updates are possible because the dictionary works for the actual descriptor. At the final reference the average discrepancy weight is below $`s\tau`$. The acceptance probability changes by at most $`4s^{-3/2}\lt 1/6`$. This gives deterministic polynomial-time separation of the two promised ranges, hence the claimed quantum collapse. In particular the space tag is used only with its proper auxiliary oracle. An unrestricted space oracle with direct access to the hidden key table would destroy the lower bound.

## Verification and limits

The comparison of all residues is proved in [AllResiduesOnAPaddedClockColumn.lean](../lean/AllResiduesOnAPaddedClockColumn.lean), `PaddedColumn.residues` at `f2bd8eb5b`. In [ManyHiddenClockedKeys.lean](../lean/ManyHiddenClockedKeys.lean), `HiddenClockKeys.Probe.missing_dictionary` at `ef100da30` proves the repeated estimate with an arbitrary menu. In its notation take $r=s$, $`L=L_t`$, and bound the number of tables containing a fixed set of $Lr$ keys by the size of the entire sample space times $`2^{-3nLr}`$. The lemma restricts the table family to the ones having no working dictionary. It permits different choices of the failing descriptor at each stage. The prediction calculation uses [adaptive advice and the volume bound](../lean/AdaptiveClockedKeyPredictions.lean) at `ded650dc5`. All passed clean signed Lean 4.19.0 replays with standard axioms and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The uniform machine, address and hybrid arguments above are by hand.

[SelectingOnePaddedClockTable.lean](../lean/SelectingOnePaddedClockTable.lean) at `9794b7a52` connects the two counts on the same finite sample space. The theorem `ClockChoice.prescribed` works with the actual graph of one key per row. Distinct answers in one row have no simultaneous extension. The final theorem `ClockChoice.choose_table` quantifies over a menu of deterministic trees and, independently, a list of pairs consisting of a scale and an accessible prefix. Its conclusion chooses the table **first**, then gives for every pair one dictionary working for all of that pair's reference procedures. To instantiate it, take

```math
|I|=M,\quad |W|=2^{3n-1},\quad m=3M/4,\quad
\text{depth}=Mq,\quad r=s,\quad L=L_t,\quad \tau=s^{-6}.
```

Here $I$ indexes rows and $W$ is the space of possible tails of the key after removing the first bit. The slot for each pair permits all $s$-bit descriptions. The budget hypothesis bounds the sum of lost **numbers of tables** by less than $`(2|W|)^M`$. The two fraction estimates above give this after multiplication by that cardinality. Numerical growth estimates, the compilation to menus and the infinite stage construction remain by hand. A common signed archive at `9794b7a52` passed all seven CLOCK modules with eighteen printed declarations and all three finite suites.

The [finite checker](../experiments/check_adaptive_padded_column_bounds.py), signed at `61a641719`, passed from a clean archive. It tested 1,050,698 set and input combinations through four bits. With a claimed bound of one, twelve actual distinct positives fooled every modulus through twelve on a missing five-bit input. All twelve would themselves be jointly positive. Among 32,768 five-row tables and two advice values, fourteen table and advice pairs required more entries to serve two probe orders at once than the harder order alone. Allowing the worse advice, 268 tables had no working set of size below two and two had none of size below four. The checker also tested same-level feedback, 72 scale budgets with three early skips, an irregular allowance and 60 compact column encodings. These are finite probes of the estimates.

```sh
python3 -B experiments/check_adaptive_padded_column_bounds.py
# From a matching mathlib project, with PNP pointing to the checkout.
out=$(mktemp -d)
lake env bash -ec '
export LEAN_PATH="$2:$LEAN_PATH"
for name in ManyHiddenClockedKeys AdaptiveClockedKeyPredictions AllResiduesOnAPaddedClockColumn SelectingOnePaddedClockTable
do
  lean --trust=0 -DwarningAsError=true -R "$1/lean" -o "$2/$name.olean" "$1/lean/$name.lean"
done
' -- "$PNP" "$out"
```

This closes the case of a prescribed subpolynomial allowance **for a relativizing deduction**. It leaves the ordinary existence of an error at each step of the changing schedule open. No conclusion about ordinary P versus NP follows even upon assuming $`\mathrm P=\mathrm{BQP}`$ externally.
