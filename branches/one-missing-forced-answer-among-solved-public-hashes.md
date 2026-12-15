# One missing forced answer among solved public hashes

December 15, 2026 · Family 947 · Protected investigation `MISS`, board `r1853`.

**Result.** There is a uniform family of proper signed sources, one per size. Each source has a known witness count and an efficient bijection from consecutive ranks to all its witnesses. An activated history uses $m$ disjoint pairs of raw names, one fixed marked name and the exact count width. Give the public algorithm the full source, the two numbered trial arrays and the pair supports. Allow arbitrary deterministic polynomial-time preprocessing.

* At every **nonzero** right side $y$, there are one or two old witnesses, all computable in polynomial time. The chosen bit is forced. The entire function of these forced answers is the same for all programs at that size, including the positions of its zeros and ones. A common witness at each $y$ works for all programs.
* At **zero**, an algorithm correct whenever exactly one trial is feasible exists for all programs if and only if $`P=NP`$. This equivalence survives supplying the above algorithms, including full witnesses at every other right side, charged per call. It also survives [mixing the marked bit with the entire row space](#which-other-affine-questions-have-an-easy-answer) in any polynomial number of adaptive choice questions within the scope below.

The earlier [nearby construction](solving-every-nearby-right-side-of-a-signed-hash.md) preserves the original cross and programs only the right side. Here we add uniquely determined old variables to the cross and let the **supports** specify the program. The printed supports reveal it. The new quantifier is over every other right side for those supports. Neither construction forces an unrestricted reader error. In particular, agreement of forced answers at other positions does not imply equality of printed inputs.

## What the chart represents

Use the [same definition of public choice](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive) and the [two activated trials](one-witness-from-the-average-over-forced-histories.md#one-activated-input). The mathematical content of the paired rows is an affine equation over the binary field. The marker sign $z$ complements the bit to be returned when $`z=1`$. Both answers are allowed when both trials are feasible or when neither is feasible. A live trial can be completed and checked from its old witness using the registered gate computation. There is no average-history claim.

Let $`V(u,w)`$ be any uniform polynomial-time verifier on $`\ell`$ program bits and $d$ witness bits, with $`\ell,d\ge1`$. For SAT use a fixed verifier per length, with the formula, prefix and next position encoded in $u$. It tests satisfaction and the prefix after putting witness bit one in the requested position by a specified permutation. Indexing here starts at one. Reject invalid programs. The remaining bits occupy their old relative order. This verifier is implemented inside the **source**. The requested program $a$ occurs later, in the choice of two-name tests.

Take the old cross from [the signed center reader](which-word-survives-the-mixed-public-hash.md#the-signed-input-and-the-reader) with $k$ trits. Set
```math
f=\lfloor\log_2(3^k)\rfloor,\qquad
M=3^k+2^f-1,\qquad m=f+1 .
```
The count is $M$ because the binary and trit arms meet at one word. Rank the binary arm by its raw integer and the rest by base three, skipping the common trit word. Both directions cost polynomial time. Select $k$ large enough that
```math
m\ge 1+(\ell+1)(d+1),\qquad
3^k/2^f\ge 5/4 .
```
After first reaching the width, if the ratio fails, increment $k$ once. The ratio increases by a factor $`3/2`$ with no wrap. Thus $`k=O((\ell+1)(d+1))`$ and
```math
2^m\le M\lt 2^m + 2^{m-1},\qquad
M-(2^m-1)\ge 2^{m-3}\ge 2^{\ell+d}.
```
In particular $`m=\lfloor\log_2 M\rfloor`$.

A label $Y$ has one reserve bit $R$, a binary matrix with $`\ell+1`$ rows and $`d+1`$ columns, and the remaining bits as padding. Column zero is distinguished. The next column refers to witness bit one. Define
```math
g(Y)=(1-R)\,\bigvee_i Y_{i1}.
```
Use the following three rank ranges.

1. For the first $`2^m-1`$ ranks, use the nonzero labels in increasing integer order. A regular rank emits its label for every $a$, and its marker is $`g(Y)`$.
2. For the next $`2^{\ell+d}`$ ranks, decode the pair $`(u,w)`$ in order. Its marker is $`w_1`$. Reserve and padding bits are zero. The matrix is the outer product
```math
Y_a(u,w)=(u+a,\,1-V(u,w))^{\mathsf T}(1,w)
```
over the binary field.
3. Map the remaining $`L=M-(2^m-1)-2^{\ell+d}`$ ranks injectively to the first $L$ labels with reserve bit one. These spare ranks have marker zero.

The outer product has a leading column equal to its left factor. It vanishes precisely when $`u=a`$ and $`V(a,w)=1`$. Otherwise every nonzero row is $`(1,w)`$, so that any such row gives back $w$ and the first column gives back $u$. These observations also show that the marker agrees with $g$ at every nonzero candidate label. Spare labels cannot collide with candidates. This proves both the common answer and the two-witness cap. To enumerate, always return the regular rank. Then test the spare range or reconstruct and re-evaluate the unique possible candidate, checking padding and every bit of the label. When zero is dead, a cap of one for all other labels would contradict the count $M$.

## Actual public pairs and signed gates

Compute the rank, chart and marker on the source word with fixed polynomial-size gates. To emit the labels later, the source computes $`Y_0`$ and a payload. In a program row $i$ of a candidate, the payload is $`(1,w)`$. It is zero on all other ranks and all non-program rows. Choose separate old names $`D_s,Z_s,T_s`$ for each used coordinate $s$ with the indicated values
```math
D_s=(Y_0)_s+Z_s,\qquad T_s=\mathrm{payload}_s+Z_s .
```
The $`Z_s`$ are fixed deterministic bits, for example zeros. Omit unused $`T_s`$. All names are distinct across positions, and the marker has a separate name. Use $`D_s+T_s`$ at a program position in row $i$ if $`a_i=1`$, and $`D_s+Z_s`$ otherwise. Thus the selected pairs have disjoint supports of size two and the marker adds an independent raw coordinate. Constants in the affine rows impose the requested right side $y$.

A uniform Boolean circuit with bounded fan-in suffices. For each gate impose the truth table by forbidding the inconsistent rows, simplifying coincidences and deleting tautologies. Pad each short clause to three distinct names by conjoining both signs of an existing unused-in-that-clause name, repeating as needed. This introduces no free choice. The source has exactly one extension per cross word and the count stays $M$. Existing core clauses remain. The registered history has room for $m$ rows because the number of source names exceeds $m$. Use the ordinary width selectors $`(m,4)`$, fill inactive rows by zero and use the field tag position of the marker as unit mask. The initial constant of the tag precedes the raw bits. These choices cost polynomial time in the instance length even when printing both numbered arrays.

On the zero right side the exact feasibility identity is
```math
\mathrm{feasible}(a,0,z,b)
\quad\Longleftrightarrow\quad
\exists w\quad V(a,w)=1\ \land\ (z+w_1=b).
```
An exact reader on forced queries therefore extends a satisfiable prefix. On a flexible prefix both extensions work. Repeating and verifying at the end decides SAT even on NO inputs, since the clock is total. This uses the [standard exclusive choice reduction](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive). Conversely the `EXACT` SAT algorithm can simply test feasibility of a pinned trial on the public input. The reduction still needs a proof that **every** deterministic polynomial algorithm fails somewhere to establish `MISS`.

## Which other affine questions have an easy answer

At a fixed public program let $t$ denote the actual marked bit. Consider any affine system defining a set $`S\subseteq\mathbb F_2^{m+1}`$ of labels $`(Y,t)`$. Ask for the value of **any** affine function of those labels on a satisfying old word, with an arbitrary answer allowed on a dead query. A correct choice is uniformly computable in polynomial time on every such set except possibly
```math
H=\{(0,0),(0,1)\}.
```
On $H$ a probe with zero coefficient on $t$ is constant. The other probes are equivalent to the original missing choice or its complement. This classifies affine **solution sets**, so row operations or redundant presentations of the original query do not evade the exception.

First seek a regular label. The predicate $`Y\ne0,\ t=g(Y)`$ is a union of polynomially many affine tests. Split by reserve bit. With reserve zero, all tested column bits zero gives marker zero, and any specified tested column bit one gives marker one. Require some specified coordinate of $Y$ to be one, trying all positions. With reserve one the marker is always zero. Solve each resulting linear system by elimination. A hit yields the regular old word, which even allows an unrelated probe. This includes any consistent system on $Y$ alone of rank below $m$.

If the search fails, only points of $`S\cap H`$ could be live. Test the two points for membership in $S$. Zero possibilities means dead. A single possibility determines the requested affine bit whenever live. If both are present, the difference of the two points toggles $t$ and preserves $S$. Any point with a nonzero $Y$ would therefore put its regular label in $S$ too. Thus $`S=H`$.

The coefficients in this argument are public. With the stated raw pairs an arbitrary combination can also be read directly from their $D$ names and the marked coordinate, checking the partner columns. The extra questions use only those linear forms. The choice procedure need not supply a witness or test liveness in the single-possibility case. For example the singleton $`(0,1)`$ would then reveal the full satisfiability of a verifier requiring a leading one. At any particular **nonzero** $y$, complete enumeration separately supports all probes of the full old word. Repeating either polynomial procedure on polynomially many adaptive calls incurs polynomial cost. A reader can still inspect the printed gates, construct another formula or otherwise leave these classes of questions.

For comparison, the usual [autoreductions of padded decision languages](https://drops.dagstuhl.de/storage/00lipics/lipics-vol047-stacs2016/LIPIcs.STACS.2016.42/LIPIcs.STACS.2016.42.pdf#page=1) allow a different input encoding of the same underlying problem. Here one could change an ignored program bit and keep asking at zero. That calls the exceptional question for the new program. Agreement on other right sides supplies no such oracle.

## The price of combining answers

In the table of forced answers at the nonzero right sides there is **no** program dependence. In the table of their multiplicities there can be a precise signal. Set
```math
B=2^{\ell+d-1},\qquad
N_b=\#\{w:V(a,w)=1,\ w_1=b\}.
```
Let $`D_b`$ now count nonzero labels having two old witnesses and unsigned marker $b$. Each candidate outside the zero fiber occupies a unique such position, and each spare occupies a different one at marker zero. Hence
```math
D_b=B-N_b+[b=0]L,\qquad D_0-L-D_1=N_1-N_0 .
```
Exact aggregation would solve the forced case by sign, even at a one-unit difference. The local duplicate predicate is polynomial. Summing it gives a $`\#P`$ function. A fixed verifier requiring a leading one and testing the remaining bits against a supplied CNF gives its solution count by subtracting $`D_1`$ from $B$. This is a one-call counting reduction with arithmetic postprocessing. The pointwise grant does not supply this sum. Nothing here forces a polynomial reader to compute counts.

There is a simple unconditional failure test for low-degree prediction across right sides. At sign zero fix a program forcing one at zero, for example one explicitly fixing the marked bit and permitting a witness. On the entire cube a correct reader's output is
```math
g(y)+\prod_{s=1}^m(1-y_s).
```
The two terms have disjoint supports. The multilinear degree of $g$ is at most $`\ell+2\lt m`$, by writing OR as one minus a product. The degree of the sum is exactly $m$ over both the reals and the binary field, by uniqueness on the Boolean cube. So degree below $m$ fails at a forced position even with arbitrary preprocessing of all the other data. An explicit test for $`y=0`$ in ordinary polynomial time has exactly the required top degree. This example rules out extending the degree argument to the unrestricted clock.

## Evidence and checks

The [signed archive checker](../experiments/answering_every_other_right_side_of_a_public_choice.py) includes three different scales.

* At $`k=3,\ \ell=d=1`$ use $`V(u,w)=[u=w]`$. Use a permuted ranking with the binary arm at ranks 15 through 30. The core has 39 clauses on 13 names. Testing all 8,192 old strings, then propagating each of the 42 solutions through the 313-clause extension on 31 names, verified uniqueness and every pair and probe value. The first five $Z$ names are computed letter-pair flags. The mask selects name 31. At zero the two programs force opposite bits. Both signs agree with the predicted complementation. Away from zero both programs force the same answers at all 31 right sides. The counts $`(D_0,D_1)`$ are $`(8,2)`$ and $`(9,1)`$ with $`L=7`$. The top real coefficients on this slice are zero and minus one.
* The numbered body has 160,915 names, 632,720 active clauses and 2,798 history positions. The script recovered the signed source, read the original paired masks and checked 128 paired histories, both trial returns per surviving word and all 212,593,920 active clause tests on the 336 complete returns. It reused the fixed numbered suffix after checking all its slots, with four scalar original verifier calls as a cross-check. There were 2,451 nonempty affine subsets of the five label bits. Only the singleton zero lacks a regular label. On adding the marked bit, all 26,387 nonempty affine sets were checked. Of these, 24,655 had a regular label, 1,441 had no possible label, 290 had one possible zero label and one was $H$. Both programs and all 64 linear readouts were tested on the regular and single-possibility sets. The small program is directly readable. These are tests of the transfer and of access, with no computational hardness on that input.
* At $`k=4`$ the chart has 144 ranks and seven bits. All four statuses occur at zero. At $`k=10`$ there are 91,816 ranks and 16 bits. Sixteen truth tables on two witness bits covered 1,048,560 nonzero labels with one dead, three forced each way and nine flexible zero queries. The signed count differences from minus two through two occurred with frequencies 1, 4, 6, 4, 1. These larger checks use the chart, without printing their full gates.

The [Lean source](../lean/PublicMissingSyndrome.lean) checks the row selection `active_pair`, blank-label condition `blank_iff`, recovery `recover`, fiber cap `at_most_one_more`, both signs of `exact_missing` and `every_other`, the candidate identity `duplicate_mass` and the toggle argument `exceptional_slice`. For the latter the toggle property is a hypothesis, derived above by linearity. The rank allocation, affine algorithms, CNF implementation, numerical counts, public complexity implications and low-degree comparison are handwritten. The signed archive passed the Python run and the following command in the sibling math workspace.

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicMissingSyndrome.lean
```

Lean 4.19.0 reported `propext` and `Quot.sound` for `active_pair` and `blank_iff`, plus `Classical.choice` for the other named checks. The first open step remains the same. A reader sees **which program** the pairs request. To force a mistake one must exclude a polynomial method of computing the missing answer with that access, including direct branch tests.
