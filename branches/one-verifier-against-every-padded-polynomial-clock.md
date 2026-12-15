# One verifier against every padded polynomial clock

**CLOCK, r1852.** Fix a verification algorithm before choosing any opposing program, with a single polynomial bounding both certificate length and verification time on the final input. To obtain the separation it suffices to force one wrong decision per clocked program. The room for encoding a test on that program's own column matters. All logarithms below are binary.

| Permitted disagreement inputs | Exact requirement |
|---|---|
| Arbitrary extensions of each header | $`\mathrm P\ne\mathrm{NP}`$ |
| A zero tail of any length | $`\mathrm E\ne\mathrm{NE}`$ |
| Arbitrary tails with at most one jointly positive input per length per header | $`\mathrm E\ne\mathrm{NE}`$ |
| A fixed rational $`\alpha\gt0`$ times the clock exponent times the number of low length bits, rounded down, as free tail bits | One nondeterministic $`2^{o(m)}`$ time language outside every deterministic $`2^{bm}`$ time class for $`0\lt b\lt 1/\alpha`$ |

The third row tolerates an erroneous claim of rejection. For **zero** such claims the [coupled oracle test](a-tally-flag-against-a-sound-padded-diagonal.md) changes the answer while preserving a hard tally language and the quantum collapse. The fourth row includes the rate boundary. Its proof uses the input length itself for data. None of the existence requirements in this table is proved in ordinary complexity.

## Accounting for the input

For a string $v$ put $`\widehat v=1^{|v|}0v`$. Use deterministic multitape programs $p$, with timeout and malformed programs rejecting. Let $`D_h(x)`$ be the result of running $p$ on all of $x$ for at most $`L^k`$ steps, where

```math
h=\widehat p\,\widehat{\mathrm{bin}(k)},\qquad
x=hu,\qquad k\ge1,\qquad N=|x|,\qquad L=N+2.
```

Binary integers have no leading zeroes. A column consists of all inputs with the fixed header $h$. Write $`A(x)`$ for acceptance by the fixed NP verifier with some certificate. Distinct positives are counted by **input**, even when one input has many certificates. Coverage means that for each $h$ at least one permitted $x$ has $`A(x)\ne D_h(x)`$. A polynomial decider for $A$ could take a sufficiently large exponent to agree throughout its own column. Conversely a hard language on the unrestricted tail gives coverage since for a fixed header the opposing machine runs in polynomial time in the tail length.

### Why replaying a trace fails

The [Cslib nondeterministic hierarchy source at revision 7c25159](https://github.com/cslib-community/cslib-frontier/blob/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Computability/Complexity/Classes/Hierarchy/NondeterministicTime.lean) proves a strict increase from degree $d$ to $`6d+14`$. In the [documented lazy diagonal](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/Hierarchy/NondeterministicTime.html) the certificate and step exponents are $`d+2`$ and $`d+3`$. The long end of the interval pays for searching short witnesses. Each choice of $d$ changes the upper bound. Taking all $d$ in the same verifier is exactly where the fixed polynomial is missing.

Consider an explicit model where a run updates an accumulator by XOR with successive private transition bits, for $T$ transitions. Even an arbitrarily long auxiliary transcript cannot give an existential, perfectly sound rejection test inspecting fewer than $T$ distinct private bits on a successful path. Flip an unread bit, keep the certificate, and induct on adaptive queries. Every inspected answer is unchanged while the actual answer reverses. This includes any proposal to check just the reported boundaries of shorter intervals. For a query budget $`L^c`$ take $`T=L^{c+1}`$. In a tape implementation the counters, query addresses and length calculation fit a larger constant exponent, chosen once. Adding padding enlarges $T$ as well. For a transparent program that simply waits and returns a visible bit, a shortcut is immediate. The private model cannot exclude a shortcut based on public source text.

Moving the simulation to a shorter word does not in general determine the output at the longer one. For example let a program return the parity of its input length. Negating the answer one position earlier reproduces the actual answer.

### A necessary minimum length even with arbitrary shortcuts

A fixed program can enumerate the certificates of $A$ in $`2^{O(L^c)}`$ time for a suitable fixed $c$. On its own column, for every sufficiently large $k$, all inputs with $`L^c\le a k\log L`$ are therefore **agreements**, for a sufficiently small fixed $`a\gt0`$. This includes the shortest input when the clock is binary. An exact complement at every self input is impossible. A sound test must have no positive in that interval. In the unrestricted coverage question an error may come later.

There is a stronger comparison if one adopts [Strassle and Subercaseaux, version 1, Theorem 1](https://arxiv.org/pdf/2611.11832v1#page=1). For the ordinary multitape model that preprint gives deterministic time $`2^{O(t/\sqrt{\log t})}`$ from nondeterministic time $`t\ge N`$. Use a fixed integer $`c\ge1`$ with $`t=L^c`$ covering the verifier including all guessing and cutoff bookkeeping. Applying their solver as the opposing program extends the forced agreement window to

```math
L^c\le a k(\log L)^{3/2}
```

for an appropriate constant $a$. This is a comparison with the stated preprint, without an independent validation of its premises. The rest of the argument does not use it. At nondeterministic time $`2^{\sqrt m}`$, for example, their upper bound is still larger than $`2^{bm}`$ for every fixed $b$. Their discussion on page 3 also distinguishes the oracle case.

## Counting only when the list fits

Here $`\mathrm E,\mathrm{NE}`$ denote deterministic and nondeterministic time $`2^{O(m)}`$ on $m$ input bits. Grant [Hartmanis, Immerman and Sewelson, 1985, pages 162–164](https://cics.umass.edu/~immerman/HIS85.pdf#page=5), including their census method and tally equivalence. See also the [formal tally equivalence](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Complexity/Classes/Padding/TallyEquiv.html). Here the cost must be uniform as the clock label and possible list size grow together. The whole accepted language may be dense.

Suppose $`\mathrm E=\mathrm{NE}`$. There exists an integer $t$ **common to all fixed verifiers** with the following property. For any $A$ and even a further fixed NP predicate $R$ specifying permitted inputs, there is one program $p$ such that for every sufficiently large clock $k$ on that code and every length $N$ the program does this.

* If fewer than $`B=L^{\lfloor k/t\rfloor}`$ permitted inputs of length $N$ in the column are positive, it answers exactly on the permitted inputs.
* Otherwise it accepts the entire length in the column.

In particular, any disagreement on a permitted input requires at least $B$ jointly positive inputs there. A proposed verifier with no such overlap at any length cannot give coverage. The same conclusion holds with $`L^{o(k)}`$ overlaps uniformly in the lengths. Nothing requires a known polynomial-time procedure for listing the permitted inputs.

**Uniform machine.** Use a single compact nondeterministic question. Its arguments include the code of a machine testing $`A\land R`$ nondeterministically, $h$, the length $N$, a count $i$, optional rank and bit positions, and a unary exponent $s$ giving a per-candidate cutoff $`2^s`$. Use self-delimiting binary counts including the lower indices. The question asks for $i$ distinct accepted words of length $N$ with header $h$ in strictly increasing order, optionally requiring a one in the specified bit of the specified rank. Guess the words and runs independently. Even on malformed parameters the time is at most single exponential in total query length. The guessed list need not be unique as long as it has not reached the census.

Use the deterministic single-exponential algorithm for this one language. For a particular verifier take $`s=c\lceil\log L\rceil`$ sufficient for every path. Test counts through $B$, stopping at the first failure. Below $B$, the greatest successful count is the exact census. A list at that count contains every accepted word in the unique sorted order. Recover each bit by the optional query and compare the actual input against the recovered list. At count zero reject. At count $B$ do no reconstruction and accept. Premature rank queries can mix the two singleton lists `01` and `10` into a nonexistent `11`.

All query lengths are bounded by a universal constant times

```math
1+|\text{machine}|+|p|+\log(k+2)+(c+1)\log L+\log(B+1).
```

The machine reads $p$ from the header. Query preparation, list comparisons, and at most $`O(BL)`$ calls give an upper bound

```math
C\,(k+2)^a L^{a(c+1)+a\lfloor k/t\rfloor}.
```

The constant $C$ may depend on the fixed texts, including the selected predictor's own code. The exponent coefficient $a$ comes from the universal algorithm and fixed encodings. Compute $B$ by ordinary binary powering or repeated multiplication, with a polynomial cost in $k$ and $L$ absorbed here. Choose $`t\ge4a+4`$ **after** the universal simulation bound, then compile that constant and the verifier into $p$. For all sufficiently large $k$, the two contributions to the displayed exponent are each at most $`k/4`$ and $`C(k+2)^a\le 2^{k/2}\le L^{k/2}`$. This pays for the entire operation even at the shortest admissible length. No fixed point in code length or advice about the list is needed. Only on-column behavior is used. The external clock gives a total deterministic polynomial-time machine on every input for each fixed header.

### The tally boundary and a broadcast reduction

If $`\mathrm E=\mathrm{NE}`$, take $R$ to mean that the tail is all zeroes. The census is at most one. For the third row of the table take $R$ identically true and use the forced overlap at any failure. Conversely, when $`\mathrm E\ne\mathrm{NE}`$ take a hard tally language in NP. On $`h0^s`$ apply it to $`0^s`$, rejecting every other tail. This gives coverage, since agreement on all zero tails for a fixed $h$ would decide the hard tally language. There is at most one possible positive per header and length.

The converse can even give at most one candidate across **all** headers at any length. With $`\ell=|h|`$, interpret $h$ as a low-bit-first integer $`a_h`$. For ordinal $s$ assign $`N=2^\ell(s+\ell+1)+a_h`$. Prefix freeness makes the progressions disjoint. Check that $`x=h0^{N-\ell}`$ is scheduled, and test the tally language on $`0^s`$. At fixed $h$ the actual input length is linear in $s$ up to constants depending on $h$.

This particular sparsification also works for a **sound** test, starting even with a weaker premise. Assume coverage on arbitrary tails, and only that whenever an entire length in a column is accepted by its program, every input there is negative for the verifier. That is equivalent to requiring at least one program rejection at each length containing any verifier positive, with no condition that they coincide.

Compile a new header $`h'`$ from $h$. On input $`h'u`$ the new program ignores the contents of $u$ and runs $`D_h`$ on a scheduled zero-tail input of ordinal $`s=|u|`$. One can give the new program a binary exponent $`k'=2^{C(\ell+1)^2}`$ for a universal large constant $C$. Its code includes the literal $h$. Constructing the scheduled input and clocked simulation take time polynomial in $`N+2`$ and $`(N+2)^k`$, with fixed overhead. The logarithm of this bound is $`O((k+1)(\ell+1+\log(s+2)))`$ and $`k\le2^\ell`$. Thus the clock suffices for every $s$, and $`h'`$ has polynomial length in $`\ell`$.

On the scheduled input for $h$ use an existential test for any positive $`h'u`$ of that ordinal under the original verifier. This costs polynomial time in $N$ since $`|h'|+s`$ is polynomial in $N$ with fixed exponent. Reject nonscheduled inputs. The weaker premise makes every positive a true rejection. If any scheduled program result is one, that input is a disagreement. If all are zero, the entire compiled column rejects, so coverage gives a positive. This proves sound coverage with one scheduled input per length. The [stronger failure in the flag example](a-tally-flag-against-a-sound-padded-diagonal.md) applies even if a single true positive anywhere on a nonempty column would suffice.

## A constant fraction of the clock in address bits

Let $`\alpha=A_0/B_0`$ be positive rational with positive integral numerator and denominator. For $`j=\lfloor\log N\rfloor`$ permit exactly the tails in which only the final

```math
f=\min\big\{|u|,\lfloor\alpha k j\rfloor\big\}
```

bits are free. All others must be zero. This explicit promise differs from an unknown list with the same cardinality. Write $`\mathcal C(\alpha)`$ for coverage with that promise. Soundness is **not** required. Then

```math
\mathcal C(\alpha)\quad\Longleftrightarrow\quad
\exists H\in\mathrm{NTIME}(2^{o(m)})\quad
\forall b\in(0,1/\alpha),\qquad H\notin\mathrm{DTIME}(2^{bm}).
```

Use one nondeterministic machine for $H$, with its worst path exponent divided by $m$ tending to zero. Time classes allow a multiplicative constant. The statement relativizes.

The [Chen–Grohe miniaturization comparison](https://doi.org/10.1137/070687153) relates exponential parameters to fixed-parameter tractability. The overhead allowed here has a specific order. Both the exponent of an actual programmed clock and the exact free-bit count are prescribed. A base or multiplicative factor depending on a parameter cannot silently be reused in that exponent. The combining argument below uses [Ladner's delayed diagonalization method](https://lance.fortnow.com/papers/files/diag.pdf#page=3).

### Compress a putative coverage verifier

For each nonnegative $i$, define a language $`R_i`$ on compact words

```math
y=h\,\widehat{\mathrm{bin}(N)}\,v,\qquad
k\ge i+1,\qquad |v|=\min\{N-|h|,\lfloor\alpha k j\rfloor\}.
```

Test validity, including $`N\ge|h|`$, before any expansion. The arithmetic is polynomial in the compact input and the index. Reject invalid words. Otherwise expand to $`x=h0^{N-|h|-|v|}v`$ and run the coverage verifier nondeterministically. Let $`m=|y|`$. When the entire tail is free, $`m\ge N`$. In the other case $`\alpha(i+1)j\lt |v|+1\le m+1`$. For $`i\le m`$ the resulting nondeterministic times, including guessing, have uniform bounds

```math
(m+2)^a 2^{d m/(i+1)}
```

with constants $a,d$ independent of the index. A single routine with index input suffices.

Fix an index $i$ and a rational $`0\lt b\lt1/\alpha`$. Even agreement except on finitely many words with a $`2^{bm}`$ time decider is impossible. Absorb finite exceptions into the decider and compile a program $p$ that on permitted inputs at clocks $`k\ge i+1`$ computes the compact word and runs that decider. Take $`k=2^z`$. Its compact length satisfies

```math
m\le \alpha k j+2j+2|p|+2z+7.
```

The processor for the fixed decider can be included directly on the multitape machine. Including polynomial preprocessing, the logarithm of total time is bounded by $`b\alpha k j+(c+d'z)j`$ for constants independent of $z,j$, since $`j\ge1`$. After clearing denominators the positive integer gap pays all of the second term for every sufficiently large $z$, using $`z^2\le2^z`$. The bound fits $`L^k`$ on **every** permitted input for such a header. This contradicts coverage.

### Get one language

Enumerate deterministic clocked competitors $`M_i`$ for all rational $`0\lt b\lt1/\alpha`$ and positive integral time factors, with clocks rounded up. Use finite deterministic simulations at this step. The list covers every language in the indicated classes, since a real exponent strictly below the endpoint can be increased to a rational one still below it. For every $i$, $`M_i`$ makes arbitrarily long errors against $`R_i`$.

Start with index and starting length $`(0,0)`$. At length $m$ assign $`R_i`$ for the current $`(i,a)`$. To update, simulate for $m$ steps a fixed deterministic search from scratch on $`(i,a)`$ through words of length at least $a$, looking for a disagreement between $`R_i`$ and $`M_i`$. Exhaustively simulate all the finite paths of the former. Count an error only after reading the entire word and only at length at most $m$. If an error is found, start $`(i+1,m+1)`$ next. Otherwise keep the state.

The index at length $m$ is computable in polynomial time in $m$ by replaying these bounded searches. Each change permanently witnesses an error at a length already assigned to that index. No index can last forever, since at a fixed pair the finite search will eventually succeed. Thus the resulting language $H$ disagrees with all competitors and the index tends to infinity. The uniform bound for $`R_i`$ now gives a single $`2^{o(m)}`$ nondeterministic machine.

### Pack the old word, including the low bits of the length

Conversely, fix one machine for $H$. On $x$ read $`h,N,j`$. Reject if there is insufficient space for all $`\lfloor\alpha k j\rfloor`$ bits or if any prescribed zero is wrong. Concatenate the $j$ low bits of $N$ with those free bits. Remove trailing zeroes and the final one, rejecting a missing delimiter. On the resulting word run the nondeterministic machine for at most $L$ steps. These instructions give a single NP verifier with a fixed certificate length bound and time bound. Binary arithmetic, even for enormous $k$, is on integers of polynomial bit length. The rejection check precedes allocation.

If a fixed column agrees on all its permitted inputs, let $w$ be an arbitrary word of length $m$ and set

```math
W=B_0+A_0 k,\qquad
j=\left\lceil \frac{B_0(m+1)}{W}\right\rceil,\qquad
j+\left\lfloor\frac{A_0 k j}{B_0}\right\rfloor\ge m+1 .
```

Take $w$ followed by a one and enough zeroes to fill the indicated capacity. Use the first $j$ bits as the low bits of $`N=2^j+\mathrm{value}(\text{first }j\text{ bits})`$ and the rest as the free tail. For all sufficiently large $m$, the header and the entire tail fit because $k$ is fixed and $N$ grows exponentially. The nondeterministic clock of $H$ fits $L$ for the same reason. So the actual $`D_h(x)`$ decides $`H(w)`$. Finite exceptions can be included directly.

Building the input and simulating this fixed clock take at most $`2^{kj}`$ times a polynomial in $`m+2`$ with constants depending on $h$. For example, hardwire $p$ and run it with a binary countdown using $`O(k\log L)`$ extra time per step. Now

```math
kj\le \frac{kB_0}{B_0+A_0k}\,m+O_k(1),\qquad
\frac{kB_0}{B_0+A_0k}\lt\frac{B_0}{A_0}.
```

There is room for the polynomial overhead strictly below the forbidden endpoint. This contradicts the choice of $H$. If the length were kept as a fixed power of two and only the payload carried data, the leading coefficient from this calculation would be $`1/\alpha`$ itself. The hypothesis does not exclude a solver at that exact coefficient.

Requiring $`\mathcal C(\alpha)`$ for **every** positive rational $`\alpha`$, even with a different verifier for each, is equivalent to $`\mathrm E\ne\mathrm{NE}`$. Indeed a hard tally tail is always permitted. In the reverse direction the single universal census bound excludes every $`\alpha\lt1/(2t)`$ at a collapse, because the whole address set then has size below $`L^{\lfloor k/t\rfloor}`$ for all sufficiently large $k$.

Without the ceiling on free bits this proof gives no exponential lower bound. In particular we have not converted an arbitrary hard NP language to the stated $H$.

## Verification

[The Lean file](../lean/OneSubexponentialClockLanguage.lean) at `914b1867d` checks the retirement argument and vanishing exponent (`Delays.each_error` and `Delays.subexponential`), the clock absorption after clearing denominators (`self_clock`), and the integer capacity and strict rate (`packing`). The search interface assumes reliable finite witnesses and eventual success at each fixed index and starting length. The slice bound, machine implementation, encoding maps and class implications above are by hand. All four declarations use `propext` and `Quot.sound`. The [finite checker](../experiments/check_padded_clock_diagonals.py) at `e2144f9a9` runs with the standard library.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/OneSubexponentialClockLanguage.lean
python3 -B experiments/check_padded_clock_diagonals.py
```

A clean signed replay decoded all 81,840 strings, including 28,734 requiring no adjustment for a short header window. It classified 14,031 permitted tails and 6,369 rejected ones, separated 380 scheduled lengths and checked 2,860 packing inequalities. In 4,608 small censuses with duplicate certificates, 3,072 reconstructed the exact positives and 1,536 accepted the whole length. The finite delayed search retained 23 errors on 4,096 lengths. The eight accumulator trials had 162,666 transition positions in total, and changing one unqueried position per trial reversed the outcome without changing the reported trace or any inspected answer. The tests do not assume a working deterministic solver for the compact nondeterministic question.
