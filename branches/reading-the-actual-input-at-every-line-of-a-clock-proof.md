# Reading the actual input at every line of a clock proof

The [uncited-bit argument](which-input-bits-a-proof-of-rejection-must-use.md#what-one-proof-buys) would fail if a proof could look at different physical bits every time it prints a line. One proposal can cite **every bit** and pass all checks on many individual masks without being legal on any positive-dimensional subcube. For example, test equality within each disjoint pair of mask bits on its own line. Both constant masks pass, yet changing even one bit makes the test fail.

There is a quantitative replacement. A proof can now use $w$ adaptive reads **at each line**. Choose one family of actual inputs with a mask of length $`L=\Theta(bw)`$, where $b$ is the description budget in bits. If the opposing program survives, at most a fraction $`2^{-\Omega(L/w)}`$ of the masks can have a short proof of **any** signed exclusion for the corresponding group of outputs. Under a hypothetical permanent column elsewhere, an ordinary program accurate on its entire frozen predicate attains $`2^{-O(L/w)}`$. A small enough constant in the length $`\Theta(bw)`$ would even permit proofs on half the masks in this comparison.

The experiment uses no new verifier. As before, forcing many proofs or a separate reason for errors for every ordinary opponent is open.

## Actual inputs and timing

Use the same header, index and notation as the [fixed test](which-input-bits-a-proof-of-rejection-must-use.md#the-test-on-the-original-clock). In particular $`C=(i+8)k`$ prices the opponent's **full** clock at a given raw length. Fix positive rationals $`\delta,\eta`$ with $`(\delta+\eta)C\lt1`$. Set

```math
b=\lfloor m^\delta\rfloor,\qquad w=\lfloor m^\eta\rfloor,\qquad
W=4w+1,\qquad n=\lfloor\sqrt b\rfloor .
```

For each mask $`x\in\{0,1\}^L`$ the $n$ main words at physical length $`m^{i+8}`$ have the common mask in the inner input of the fixed nondeterministic program $G$. It is written first in pairs $00$ and $11$, followed by the delimiter $10$ and then the fixed fields, including the label, binary $m$ and text. A binary linear map $g$ produces a single $b$-bit proposal $`c=g(x)`$. Reserve first bit zero as malformed, with completion zero. The first row of the map is all ones. A deterministic initial scan can reject immediately at the delimiter if total parity is zero.

A proposal includes its fixed signed pattern, a description and advice for a line generator, and the format information, including index width and final index. Use the [signed proof rules](which-signed-response-patterns-a-frozen-program-must-hide.md#same-inputs-and-proof-budget). Outputs of the generator are ordinary explicit lines and parent pointers, independent of the outcome of any later validity check. One printed line has at most $b$ bits. One can instead use any fixed quasilinear concrete layout with its cost included. Use a fixed deterministic multitape interpreter allowing $`L\log^d(m+2)`$ ticks and $w$ queries to individual bits of $x$ per invocation. The exponent $d$ is fixed large enough for the index arithmetic and the scans below. Program and advice together fit the description. The interpreter may receive the common public parameters, fixed texts and line index. It gets **no mask-dependent parameter** besides the individual answers it reads. A timeout or probe excess is a defect.

The same one smaller question asks for a defect at $`(x,c)`$. Its verifier need not check how $c$ was chosen. It runs at most four invocations for a local check, one for the chosen line and at most three for its parents. Guess mask replies as needed and check the entire list at the end by sorting the address records together with the actual mask. The address requests can be adaptive, since successful verification forces all previous replies to be the genuine ones. A failed Boolean implication uses an ordinary guessed assignment to the referenced names. All of this fits in an auxiliary raw length $`L\log^{O(1)}m`$. The full shorter call costs $`m^{(\delta+\eta)C+o(1)}=o(m)`$. The common mask and remaining data cost $`o(m)`$. The universal verifier and its exponent six are unchanged.

If the shorter prediction rejects, the main program emits the candidate's completed pattern, one requested bit per main word. Otherwise it emits zero. A malformed proposal with completion zero can simply be skipped. If $x$ validates $`g(x)`$, then a positive lower prediction is a real error, and on a negative lower prediction at least one main bit is wrong by soundness.

**Bounded width.** Fix the proposal $c$, allowing it to be chosen with complete knowledge of the mask in the final application. Its validity function $`V_c(x)`$ is a CNF of width at most $W$. Indeed each possible line check depends on at most $`4w+1`$ bits adaptively, allowing one extra bit to test a printed initial axiom. After these replies even the test of semantic implication has a definite answer. This width argument has no computational time limit. Forbid each path ending in failure by its own clause. The global syntax is fixed and the last-line check is included. Take the conjunction over indices. The number of clauses is unrestricted. In particular there is no factor counting the number of lines in the estimate below.

## A code stable on random free positions

Use a $`b\times L`$ binary matrix whose first row is all ones and with every nonzero row combination of weight at least $`L/8`$. Require

```math
32768\, bW\ \le L=O(bW).
```

Here is an elementary uniform construction with the requisite time bound.

* Choose $a$ least positive with $`a2^a\ge 2(b-1)`$ and put $`A=2^a`$. Pack $`b-1`$ bits into coefficients over the field of order $A$. Evaluate at all $A$ points, using degree less than $`\lceil (b-1)/a\rceil\le A/2`$.
* Encode one field element by $`64a`$ binary dot products, using the same list each time. To choose the list greedily minimize the sum, over nonzero elements, of two to the number of ones plus two to the number of zeros seen so far. The average multiplier for the next form is $`3/2`$. At the end $`2(A-1)(3/2)^{64a}\lt 2^{48a}`$. Hence every nonzero symbol contributes between one quarter and three quarters ones.
* Every nonzero message therefore produces between one eighth and three quarters ones. Add the first bit by XOR with the constant word. This also gives the required distance for complementary messages. Repeat the whole matrix horizontally just enough times to reach the displayed length. The unrepeated length $`64Aa`$ is $`O(b)`$ by minimality.
* Use this matrix as $g$ by multiplying it by the mask column. Trial division for the extension field, inner minimization and explicit row generation can be done with $`O(L^3\log^{O(1)}m)`$ multitape cost. For example there are at most $`A^2`$ polynomial trials and $`64a A^2`$ form and symbol pairs, with counters of logarithmic length. Evaluation can stream one row at a time against the mask. Even an extra scan of $L$ bits per elementary operation within one row fits the bound. Since $`C\ge8`$, the cost fits the same payload allowance.

## The simultaneous count

Write $P$ for the number of masks admitting any valid proposal. Write $B$ for the number of masks with an actual discrepancy on the group of main words or the corresponding selected lower question. Use

```math
p=\frac1{20W},\qquad h=\left\lceil\frac{pL}{32}\right\rceil .
```

Here $p$ is a probability and $h$ a depth. Independently leave each position free with probability $p$ and fix the others by fair bits.

1. For each nonzero row combination the mean number of surviving ones is at least $`pL/8`$. The lower-tail Chernoff bound gives probability at most $`\exp(-pL/64)`$ of retaining fewer than $`pL/16`$. A union bound costs $`2^b`$. Outside this exception, even deletion of fewer than $h$ more positions leaves every nonzero combination nonzero.
2. For fixed $c$ apply [Håstad's switching lemma, Cohen, Ganor and Raz, Lemma 17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol028-approx-random2014/LIPIcs.APPROX-RANDOM.2014.618/LIPIcs.APPROX-RANDOM.2014.618.pdf#page=12) to $`V_c`$. The chance that its restricted decision depth is at least $h$ is at most $`(5pW)^h=4^{-h}`$. The lemma uses independent choices of free positions and uniform values at the others.
3. Outside the two exceptions, every satisfying leaf retains a full-rank matrix. Within that leaf choose $b$ independent columns and fix all remaining positions in all possible ways. Each resulting cell has $`2^b`$ masks, all valid for $c$, and exactly one of them selects $c$. That mask gives a genuine error by the program rule. For fixed free positions do this separately on every assignment of the fixed bits and for each proposal. The charged mask identifies $c$ by the selector and then lies in a unique cell of that partition. Use singleton cells for bad restrictions or rejecting leaves.

Average over free positions. Fixing those positions first and counting uniform whole masks is exactly the stated restriction distribution on the other bits. Even with overlapping sets of valid masks for different descriptions, we get

```math
\begin{aligned}
P &\le 2^L\left(2^b e^{-pL/64}+2^b4^{-h}\right)+2^b B\\[0pt]
  &\le 2^{L+1-pL/128}+2^b B .
\end{aligned}
```

The first exception concerns the common matrix, so it is counted just once. For the second inequality use $`pL/128\ge b`$ and $`2h\ge pL/16`$. The same bound also follows by charging the matrix exception separately for every proposal and using $`pL/128\ge2b`$. Thus the [finite averaging lemma](../lean/AdaptiveFrozenFaces.lean), which allows this extra charge, suffices. In that lemma a uniform seed is enough because each free flag can be produced by a digit uniform in $`\{1,\ldots,20W\}`$.

If $`B=0`$, this proves the claimed exponential saving. For a direct forcing criterion, any set of valid masks larger than the first summand implies a discrepancy, even when the corresponding proposals use completely different read strategies. This does not suppose that the lower calls are reliable.

## A limit from the physical scanner

Assume a permanent interval somewhere. Use its polynomial algorithm for $U$ and the [ordinary initial scanner implementation](which-input-bits-a-proof-of-rejection-must-use.md#why-exceptional-masks-matter) at the first occurrence of a new header. Change just the scanner convention. For the inner programs recognized by the shortcut, check in the transition list that the initial scan accumulates the parity of the doubled symbols, counting one value per pair and rejecting at $10$ on parity zero. Check the deterministic moves for the relevant input symbols and the other tapes still blank. On this input path an earlier timeout also rejects. Otherwise invoke the universal solver. Use precisely this prefix in $G$, which can reject on parity zero since its first proposal bit is then malformed. The ordinary program is accurate on its entire frozen predicate for all sufficiently large sizes.

Let $`d=\lfloor w/4\rfloor`$ here, and divide the $L$ positions into consecutive blocks of at most $d$ bits, all but possibly the last of size $d$. Take all masks for which every block has even parity. On this set a **single** indexed proof can exclude a one at the first main output.

Use the previous explicit schedule for counting length, decoding and checking the fixed program text. In the scanning phase, print the current parity by reading the prefix of just the current block, assuming the parity entering it was zero. At a boundary print the next entry parity as zero. Refer to actual input values by querying their positions. For example a transition can be printed using the two incident blocks and the current bit. The set of pointers and time slots is fixed independently of the data. Read-scan gates use a known head location. The line cannot need the entire tape. One can keep gate facts as individual bit assertions, deriving the next control or read from those inputs which need actual values, with at most three premises by using intermediate gates. Each line uses at most $w$ probes. The time allowance per invocation includes the indexing overhead. The checks at the block boundaries are legitimate on every mask in this set. No requirement says the proof must be legitimate on masks outside the set.

There are exactly $`2^{L-\lceil L/d\rceil}`$ such masks. The interval program has no errors at these lengths. This establishes the order of the exponent for the adaptive access variant under the stated hypothesis. It also explains the cost of supplying explicit additional advice. For the same test with a shorter mask, if $`L\le bw/16`$ and $w$ is large, an arbitrary even mask can give the parity entering each block as literal advice within $b$ bits. The other syntax and index routines take $`o(b)`$ bits. This proves the exclusion on at least half the masks. For this shortened comparison one may keep the first selector row all ones and use the same code construction with fewer repetitions whenever it fits. The probabilistic guarantee above required the larger length.

## Verification and remaining issue

* [AdaptiveFrozenFaces](../lean/AdaptiveFrozenFaces.lean) at `ffb5f8180` checks `perSeed` and `average` with explicit hypotheses on cell size, selection inside valid cells, and errors. Clean Lean 4.19.0 with mathlib `c44e0c8ee`, `--trust=0 -DwarningAsError=true` reported only standard axioms. The switching lemma is external. The validity width, probabilities, matrix, program compilation and clocks are hand arguments.
* The [replay](../experiments/check_adaptive_clock_proof_faces.py) at `347ccb11b` passed in a clean signed archive. On 256 masks 169 admitted a proposal and 48 selected one. It checked 6,561 restrictions, four proposal codes, 1,747 usable leaves and 4,768 individual charges. On 12 bits 5,441 block-aligned histories passed while 10,943 even histories failed at an intermediate position over the tested block sizes. It checked all row combinations at 13 message lengths. After 205 and 359 adverse deletions on masks of $`1{,}703{,}936`$ and $`3{,}899{,}904`$ positions it attained every one of 16 and 128 targets. The finite gate, restriction and scanner controls do not instantiate an arbitrary opposing program or the hypothetical universal solver.

The result does not give the needed proof on a large set of masks for a general program. In particular the fact that most true vectors in the agreement case must be zero does not give an indexed proof of their value.
