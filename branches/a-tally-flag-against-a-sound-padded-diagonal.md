# A tally flag against a sound padded diagonal

**CLOCK, r1852.** A single verifier could witness the separation by certifying rejections on the opposing machines’ own columns, subject to the coverage and soundness requirements below. These requirements can fail even when the desired hard language already exists. The comparison uses two oracle worlds with the **same** hard tally problem. The only change is the addition of an arbitrarily thin tally set.

## Which condition costs extra?

Write $`\widehat v=1^{|v|}0v`$. Use a prefix-free header and an arbitrary binary payload.

```math
h=\widehat p\,\widehat{\mathrm{bin}(k)},\qquad
x=hu,\qquad N=|x|,\qquad L=N+2.
```

Here $p$ is a program, $k$ a positive integer with a canonical binary spelling. $`D_h(x)`$ runs $p$ on **all of** $x$ for $`L^k`$ steps, rejecting at timeout. Invalid programs always reject. The clock bounds steps of the machine itself. All addresses are written in full on initially blank oracle tapes. Take any fixed deterministic verifier $V$ and one fixed polynomial bound on both its time and the certificate length. Write $`A(x)`$ for the bit that some certificate makes $V$ accept. Relativize the verifier and the programs to the same oracle.

* **Coverage** requires at least one $u$ per $h$ with $`A(hu)\ne D_h(hu)`$.
* A **sound** test also requires $`A(hu)=1\Rightarrow D_h(hu)=0`$ on every column, for every $u$.
* A **weak truth** condition in place of soundness asks only that, on any column having any positives, some positive is a true rejection. Other positives may be arbitrarily wrong. An empty column still needs coverage.

Coverage alone is equivalent to $`\mathrm P\ne\mathrm{NP}`$. A polynomial decider for $A$ has a header with enough clock on every input. Conversely, ignore $h$ and apply a fixed hard NP test to $u$. Agreement on one whole column would give a polynomial decider with that fixed header built in. Both arguments relativize.

## Two outcomes with the same hard language

Fix **any** computable nondecreasing unbounded function $`g:\mathbb N\to\mathbb N`$. There are recursive oracles with separate query tags

```math
O_+=B\oplus G\oplus\varnothing,\qquad
O_-=B\oplus G\oplus Y,\qquad B=\mathrm{TQBF}.
```

The common $G$ contains one key at each odd length and none at even lengths. The tally set $Y$ has only even lengths and $`|Y\cap\{0^r:r\le n\}|\le g(n)`$ for every $n$.

1. In both worlds the same unary language lies in $`\mathrm{UP}\cap\mathrm{coUP}`$ and outside $`\mathrm P`$. Both worlds satisfy $`\mathrm P=\mathrm{BQP}`$. The tally separation also gives $`\mathrm E\ne\mathrm{NE}`$ in both by binary encoding of the unary length.
2. With $`O_+`$, a single sound test covers every column, even with only zero tails, at most one possible positive input of each length **in total**, and at most one accepting certificate per input. Each column has infinitely many scheduled disagreements.
3. With $`O_-`$, no fixed NP test on arbitrary tails has coverage and weak truth. For each such verifier there is a genuinely polynomial-time program with an adequate clock whose behavior on **every** input is a step function of the total length. On the selected column either both are identically zero, or the program accepts every positive.

This separates proof requirements relative to oracles. It neither establishes the premise $`\mathrm P=\mathrm{BQP}`$ in ordinary complexity nor derives a conclusion about ordinary $`\mathrm P`$ versus $`\mathrm{NP}`$ from that premise.

### Prior comparison

Grant [Fortnow and Rogers, version 1, Theorem 4.2, page 9](https://arxiv.org/pdf/cs/9811023v1#page=9). They already give the quantum collapse with a hard unambiguous problem on both sides using a PSPACE-complete base and keys at very widely separated lengths. The project [one-key construction](two-relativized-worlds-for-canonical-native-estimation.md#a-unique-mark-at-every-length) uses a key at every length. Neither comparison requires the two oracle extensions to preserve a common hard tally language while an additional rejection test changes status. The [single extra flag precedent](one-key-oracle-extensions-characterize-deterministic-promise-simulation.md) changes the decision collapse itself. Here the base has the stronger promise simulation.

In detail, use the [sparse-extension theorem](sparse-extensions-preserve-deterministic-promise-quantum-simulation.md) at revision `956d99050` for both conclusions about quantum time. On the ordinary TQBF tag, polynomial space can evaluate the acceptance probability of a uniform polynomial-size quantum computation to inverse-polynomial additive accuracy, including coherent queries to the tag, by path summation with reusable space. A TQBF reduction gives deterministic promise separation there. The remaining tagged set has polynomially many strings through every length. The theorem supplies deterministic promise separation on the full oracle, hence the asserted total decision collapse. This step uses no efficiency assumption on computing the sparse keys.

## One flag for a whole verifier

Enumerate all polynomially clocked verifiers $`V_i`$, including their certificate bounds, starting at $`i=0`$. Arrange that $`t_i(n)=(n+2)^{c_i}`$, with $`c_i\ge1`$, bounds every possible oracle query length on an input of length $n$, even on dishonest paths. Enforce the certificate cutoff before passing it to the verifier. Timeouts give total semantics also on malformed queries. Reserve a separate possible flag length for each pair.

```math
R(i,n)=2\big((i+t_i(n))^2+i+1\big).
```

This strictly exceeds $`t_i(n)`$ and increases strictly in $n$. The ranges at consecutive values of $`i+t_i(n)`$ are separated by a square gap. Within one range the offset recovers $i$ and then $n$. No two slots coincide.

Program $`p_i`$ scans $`0^{R(i,n)}`$ on the tally tag for $`0\le n\le N`$, accepting if any answer is positive. Its text contains $i$ and $`c_i`$. This costs $`O_i(L^{2c_i+1})`$ written query bits. Even recomputing each address by repeated unary arithmetic and copying with quadratic overhead takes at most $`C_i L^{4c_i+4}`$ steps on a conventional multitape machine for an effective constant $`C_i`$. Fix $`K_i`$ high enough to cover every length including the shortest. No flag computation by the oracle is charged to this program beyond its written address and query.

Choose a computable $`b_i`$ so $`g(b_i)\ge i+1`$. At a stage when the already frozen rows are those below $z$, introduce verifier $i$ at exponent

```math
k_i(z)=K_i+2^{b_i+z+1}.
```

Let $`h_i`$ be this header. Even its shortest input has length above $z$ and $`b_i`$. The very large exponent is a constant of this chosen clocked program. No verifier exponent depends on it. This same delay can use unary exponents instead.

Define the event at $`(i,n)`$ to be the existence of an input of length $n$ in column $`h_i`$ with an accepting certificate for $`V_i^{O_-}`$. This is a finite test, possibly very expensive. It depends only on rows strictly below $`R(i,n)`$. During each extension, process the rows in increasing order. Set a flag at a reserved row exactly when the verifier is active and the event is true **for the first time in length order**. Unused even rows stay blank. Activating a new verifier never calls for changing a frozen row, by the header delay.

On the final tape, a verifier with no event has no flag, so its own opponent rejects everywhere. If it has a first event at $`n_0`$, that opponent accepts at exactly the lengths $`N\ge n_0`$. Thus the promised dichotomy holds even if only one truthful positive somewhere in the entire nonempty column was requested. There is at most one flag per verifier. Any flag through length $n$ has $`i+1\le g(n)`$, proving the sparsity bound.

The same argument handles a further restriction to permitted payloads when admissibility is itself NP-checkable at fixed cost. Intersect the event with that predicate and enumerate the resulting verifier. If the event is absent, there is no disagreement among permitted inputs either.

## Sharing the odd rows

The common tally language consists of $`0^m`$ for $`m\equiv1\pmod 4`$ where the unique key of $G$ at length $m$ starts with one. Guess that key and check membership and the first bit, for either sign. The complementary test accepts malformed inputs deterministically. It suffices to defeat deterministic machines in the stronger world since the other oracle just answers zero on the last tag.

For the positive construction, use $`m\equiv3\pmod 4`$. With $`\ell=|h|`$ and the bits of $h$ numbered from the left starting at zero, schedule the lengths

```math
a_h=\sum_{j=0}^{\ell-1}2^j h_j,\qquad
m=4\big(2^\ell(s+\ell+1)+a_h\big)+3,\qquad s=0,1,\ldots .
```

The low bits of $`(m-3)/4`$ identify at most one such header by prefix freeness. These progressions are disjoint, infinite and polynomial-time recognizable given the input. Only $`x=h0^{m-\ell}`$ at such a length can be positive. Accept it if the guessed key of length $m$ of $G$ starts with one and is present. This uses a linear-size certificate and a single query, with all header checks polynomial in $m$ independently of $k$. The verifier never runs $`D_h`$.

Interleave two countable lists of trials. At step $i$ activate $`V_i`$ as above and perform the next trial.

* On a common tally trial, defeat the assigned polynomial-time deterministic decider on $`0^m`$ with $`m\equiv1\pmod4`$, using $`O_-`$.
* On a scheduled trial, defeat the assigned $`D_h`$ on the scheduled $`h0^{m-\ell}`$, using $`O_+`$. Repeat every header infinitely often.

In either case choose $`m\ge z`$ large enough on the indicated progression that the running time bound is below $`2^{m-1}`$. Choose $q$ greater than $m$ and every possible row index the computation can inspect. Start with the old prefix, blank new flags and default all-zero keys on fresh odd rows. At row $m$ simulate with **no** key. Each half has an unqueried key. Inserting either one preserves every adaptive answer in this provisional run. Choose a key beginning with the opposite bit to its output. Now fill the new flags in order up to but excluding $q$, and permanently commit the entire interval.

If no new flag lit, the wrong decision is permanent. Each time a new flag lights, retry at a fresh length. There are at most $`i+1`$ failed attempts at this step. Every failure permanently uses the one allowed flag of a different active verifier. A successful attempt always follows. The next step starts after the enlarged frozen prefix.

The proof needs **all** positive scheduled rows to be sound, including discarded trials. On these trials the weaker oracle never reports a flag. The provisional transcript with the chosen key is therefore preserved even when a flag lit. An unscheduled default key starts with zero. No other trial can introduce a leading one on a scheduled row. These facts prove the positive side, while the common tally trials give infinitely many wrong answers if the list also repeats every tally decider.

All choices can be made computably. Use least eligible lengths, lexicographically first missed keys in the desired half, exact evaluation of the fixed TQBF tag and exhaustive bounded simulation of the active verifiers. The square schedule is decidable by finite search, and the prefixes grow strictly. This proves recursiveness without a claim of polynomial construction time.

## Where the two tasks differ

The common tally language also supplies coverage in the stronger world if a false positive is permitted. Keep the scheduled lengths and test the common hard tally on $`0^s`$ instead of testing the scheduled key. For a fixed $h$, the scheduled length is linear in $s$ up to constants depending on $h$. Agreement on all scheduled inputs for even one column would decide the common tally language. There is at most one possible positive input of each length across all columns. Each positive still has one certificate. Requiring one true positive whenever there are positives on the column makes this insufficient.

In fact the weaker-world language remains easy to verify in the stronger world. The change is that opposing machines can use the extra tag. This also proves $`\mathrm P^{O_+}\subsetneq\mathrm P^{O_-}`$. If the tag were decidable in the weaker world, a fixed polynomial-time subroutine for it could be compiled into any opposing program. The following explicit reindexing justifies this last step since the program's own header changes.

Given a stronger-world header $h$, build a weaker-world program with $h$ in its text. On its own header followed by $u$, it simulates $`D_h^{O_-}(hu)`$ using the supposed subroutine. An exponent $`C(k+1)`$ suffices on its own column, for a fixed large $C$, since the new code contains the old header verbatim, oracle addresses cost time and the compiler overhead is polynomial. Compute the new header in polynomial time in $`|h|`$. On input $hu$ a proposed stronger-world verifier can now run the sound weaker-world verifier on the new header followed by the **same** $u$, answering the empty tag by zero. Length grows only polynomially. Soundness and coverage transfer column by column, contradicting the flag construction.

## Checked scope

[OneFlagPerPaddedClock.lean](../lean/OneFlagPerPaddedClock.lean) at `c9e65d644` extends `50094309a`. `PaddedClock.address_facts` proves the strict clock gap, parity, monotonicity and injectivity. `PaddedClock.Interface.attack` uses a decreasing budget of still available flags. `PaddedClock.Interface.simultaneous` produces one infinite tape, all deterministic errors, soundness of all protected positive rows, and the first-flag dichotomy. Rows use one-based string indices with code zero for the default. On odd rows code zero denotes the all-zero key. On reserved even rows code one is a flag, with code zero blank.

The machine encoding and the cost of the address scan are hand arguments. The abstract interface assumes finite use, delayed first eligibility, two opposite keys giving the same provisional deterministic answer, and invisibility of flags to the scheduled reader. The preceding constructions supply these assumptions. The effective choice of stages and the sparse quantum simulation are also outside Lean. Run

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/OneFlagPerPaddedClock.lean
```

All three printed declarations use `propext`, `Classical.choice` and `Quot.sound`. The clean signed archive passed. The comparison targets the sufficient condition of verifying an opposing answer in the same column. A language proving the [unrestricted CLOCK obligation](../OBLIGATIONS.md#claims) need only give coverage.
