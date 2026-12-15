# One fixed verifier that waits for an actual error

**CLOCK, r1852.** There is an explicit linear-time verifier that gives the following dichotomy. Use the [same column and time conventions](one-verifier-against-every-padded-polynomial-clock.md#accounting-for-the-input). The length $N$ is the full input length. A header $`h=\widehat p\,\widehat{\mathrm{bin}(k)}`$ specifies the program $p$ and its clock $`(N+2)^k`$. The bit $`D_h(x)`$ is its answer on the actual input, with a timeout counted as zero. Write $`V(x)`$ for the existence of an accepting certificate for the new verifier.

* If $`\mathrm P\ne\mathrm{NP}`$, every header has infinitely many disagreements, on its own column. At a given length all positive words come from just one designated header and can vary only in the last $`m(N)`$ bits. The designated header, $`m(N)`$ and the running maximum of $m$ are computable in time polynomial in the **binary** length of $N$. This maximum and the required certificate lengths grow as $`N^{o(1)}`$ in the sense of eventual upper bounds.
* If $`\mathrm P=\mathrm{NP}`$, a fixed header is eventually designated forever. Its actual clock agrees on every subsequent payload tested there. That agreement decides a fixed complete problem in polynomial time.

All instructions are fixed without knowing which case holds. The conclusion gives an equivalent condition with a single verifier and a precisely located unresolved step. **We do not know that the schedule advances without bound.** A discovered error is evidence for changing the future schedule. It need not be an accepting input, and the verifier does not claim to recognize rejections soundly.

Grant [Ladner's delayed diagonalization method](https://lance.fortnow.com/papers/files/diag.pdf#page=3) and the [padded satisfiability argument in Arora and Barak, Section 4.4](https://users.cs.duke.edu/~reif/courses/complectures/books/AB/diagchap.pdf#page=6). The use of slow padding to keep a language hard is established. Here we track which program, which actual word, which allowed bits and which length are retained after every change. The converse below and the eventual rate can both be checked on this particular schedule. The construction works relative to an oracle as well, using the same oracle in the scheduler. In that case the algorithm producing the width may query it.

## Local acceptance on a frozen interval

Take the complete problem $U$ with strings $`\widehat e\,\widehat z\,1^t`$ asking if the nondeterministic program $e$ accepts $z$ by step $t$. Use a fixed multitape coding and reject malformed strings. For the machine bound one can take programs with a fixed tape alphabet, unary tape counts, and explicit transition lists. For a string of length $m$, specify at most $m$ choices by indices into the list. Each branch uses at most $m$ tapes with $`O(m+1)`$ visited positions each. Store those tapes with head marks, scan the finite table and compare the marked symbols before applying each move. Even scanning the whole representation once per tape symbol entry in a transition, with counters, and rebuilding the oracle query when needed gives a deterministic check in $`O((m+1)^6)`$ time. Reject overlong certificates by cutting off the scan. We can fix $d=6$ for both bounds. Every nondeterministic polynomial-time decider reduces to this problem by supplying its own program, the input and a unary time bound. In the relative version all queries of the simulated machines are charged to their written length.

Enumerate headers $`h_0,h_1,\ldots`$ with every header repeated infinitely often, in time polynomial in the index plus one. For instance at round $r$ interpret each of the first $r+1$ words in length-lexicographic order as a header and substitute a fixed header on failure. For a frozen index $i$ put

```math
e_i=i+d+2,\qquad
m_i(N)=\max\{m\ge0:m^{e_i}\le N\}.
```

The only tested words at that length have form

```math
x=h_i\,0^{N-|h_i|-m_i(N)}y,\qquad |y|=m_i(N).
```

If the exponent of the zero block is negative there is no test. The frozen predicate accepts just when the word has this form and $`y\in U`$. It has **no dependence** on the eventual fate of program $p$.

## Advance only after finding a real disagreement

The state at length zero is $`(i,a)=(0,0)`$. Here $a$ is the first length assigned to the current index. At each length $N$ use the frozen predicate of the currently assigned index. After the length has been assigned, perform the following update.

1. If $N$ is not a power of two, keep the state.
2. At $`N=2^j`$, give a fixed deterministic search, started from scratch on $`(i,a)`$, just $j$ steps. It considers all tested words of the frozen predicate from length $a$ onwards in length order. It computes $U$ by exhaustive bounded search and simulates $`D_{h_i}`$ on the tested word itself, with exactly that word's clock. If it finishes a comparison and observes an error at length $`a\le n\le N`$, change to $`(i+1,N+1)`$ for the next length. Otherwise keep the state.

The search reads a whole candidate before reporting any discrepancy. The step limit $j$ is on the process **observing** an error. Failure to finish inside that limit is never treated as a timeout of the opposing decider. All individual frozen comparisons halt even when one simulated program is itself a tester for a proposed diagonal. The search is one fixed computation on finite codes and has no access to an uncomputed future verdict.

Given $N$ in binary we can replay just the updates with $`2^j\lt N`$. There are $`O(\log(N+2))`$ of them. The index is at most their number, the starting length has $`O(\log(N+2))`$ bits, and each bounded replay takes polynomial time in that bit length. Exact integer roots here are computable by binary search and multiplication capped at $N+1$. For the running maximum, take also the root at the last length of each earlier interval since the root is nondecreasing while its index is unchanged. These costs are polynomial in the binary length, irrespective of the growing exponents in the search.

On the actual input a multitape machine obtains $N$ by scanning once, maintaining a little-endian counter with amortized constant time per increment including head return. Reconstruct the state as above. Check the header and zero positions by sequential scans, for example first mark off the last $m$ cells from the right, then check the zero gap and the header. Counting out $m$ cells even in $`O(m\log(N+2))`$ time fits $`O(N+1)`$ since $`m\le N^{1/(d+2)}`$. So does verifying $U$ on just those cells, since $`m^d\le N`$. This proves the linear verification and certificate bounds, including on rejected inputs.

## Exactly where progress could stop

If every index is eventually left, the error causing each change is permanent. Its length was already assigned that index and can never be reassigned. Repetition gives errors at unbounded lengths for every header. No deterministic polynomial algorithm decides $V$, since putting that algorithm in a header with sufficiently generous polynomial clock would preclude its own error. For any fixed $q$, eventually $`e_i\ge q`$ and $`m_i(N)^q\le N`$. All earlier payloads have a fixed finite maximum, also eventually bounded by $`N^{1/q}`$. This proves the asserted bound on the running maximum. Apply it also with $dq$ for the certificate cost, absorbing constants by increasing the tested power.

Otherwise there is a last state $`(i,a)`$. If any tested word of length at least $a$ in that frozen column had a discrepancy, the fixed search from $`(i,a)`$ would find one in finite time. At some later power of two its budget would suffice. Thus every such test agrees. On an arbitrary input $y$ of length $m$ to $U$, choose

```math
N=m^{e_i}.
```

For all sufficiently large $m$ the header and payload fit, the length is at least $a$ and the root is exactly $m$. Build the indicated word and run $`D_{h_i}`$. Both $k$ and $`e_i`$ are now constants, so this is polynomial time in $m$. Include the finitely many small exceptions directly. It follows that $`\mathrm P=\mathrm{NP}`$. Moreover $`m_i(N)^{e_i+1}\gt N`$ along those perfect powers for $`m\ge2`$. Thus the running maximum in this case does not satisfy the small-power bounds.

The unknown in CLOCK is now unbounded growth of this particular index. The time hierarchy does not justify that growth. It gives no error against each individual program on the corresponding frozen problem at its **full** input length.

## Checks and scope

[OneFixedClockVerifier.lean](../lean/OneFixedClockVerifier.lean), signed at `b670d159d`, proves three precise parts. In `HeaderDelay.Trial.own_error` the index of the recorded word is exactly the intended index and it lies in the tested subset. In `progress_or_stopped` a bounded process has a permanent final interval with agreement on every tested word. In `envelope` unbounded progress is equivalent to the stated small-power bounds even for all earlier payloads. The abstract assumptions are reliability of reported errors and eventual detection of a frozen error if the assignment is held fixed. The replay, time charges and complete problem above are hand arguments. The three declarations passed a clean signed replay with standard axioms.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/OneFixedClockVerifier.lean
```

The [finite delayed test](../experiments/check_adaptive_padded_column_bounds.py) at `61a641719` uses an easier twofold observation delay and a finite row predicate. It recorded the seven earlier errors at lengths 10, 26, 57, 118, 239, 485 and 976 without changing their assigned indices. Its eighth row agrees. This checks the retention convention. The scale of the actual observation delay makes such a short replay unsuitable for deciding unbounded advancement.
