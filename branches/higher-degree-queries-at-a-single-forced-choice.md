# Higher-degree queries at a single forced choice

One quadratic reply can bypass the [two-group obstruction](four-stopping-costs-for-one-forced-public-bit.md). Give a third group its own public permissions. **Even arbitrary adaptive quadratic replies now cost at least order $`(n-h)^{3/2}`$ in expectation on each of four distributions** for success at least two thirds. Here $n$ counts names and $h$ preceding fixed bits. The two forced signs, a flexible input and a dead input all have separate charges. Even the complete joint histograms on any two of the three groups, supplied separately on each short block, can be fixed in advance.

On the same inputs one deterministic cubic reply suffices. Evaluating it from the individual permission bits costs a scan. Both costs are polynomial. The construction below also works with more groups.

## Input and answer

Use the [two public matrices](one-uniform-pair-for-all-clause-activations.md#the-public-positions). For every signed triple on three different names there is a bit deciding whether to require its clause. Call the complement its permission. Among $`8\binom n3`$ ordered activation positions each bit changes one ternary right side by a known nonzero difference. The quinary offset for that slot stays fixed. All other variation between trial zero and trial one is in the queried pin. Give the receiver the public matrices, placement, parameters, history and both ordered trials. It gets no assignment or activation-dependent index.

For the access count one classical query returns one bit, any polynomial over $`\mathbb F_2`$ of degree at most $`k-1`$ in the activations. Choose it afresh after each reply with unrestricted computation. Binary encodings of offsets computed separately at each slot add only unary functions, so substitution still respects the bound. The count charges preprocessing that sees the unknown activations. It allows arbitrary input-independent advice, public coins and the specific constant histograms defined below. Coherent superposition access or free summaries computed jointly from the bits require a different argument.

An algorithm must always stop and answer one bit. When exactly one trial extends it must choose that trial with probability at least $`p\gt 1/2`$, on every such input. The other two cases have no accuracy requirement. The theorem needs only this restricted promise on the layouts below. A uniform search algorithm on all inputs with this access faces the same examples.

## A proper clause for every permission

Take integers $`k\ge 2`$, $`a\ge 1`$, $`r\ge 2`$. Put

```math
\ell=ar^2,\qquad n=h+(2k+2)a+4r-5 .
```

After the given prefix put the queried name, then three lists of flags of lengths $`2a,r,r`$, then $`k-1`$ extra copies of the first list. Force equality to the originals. Force exactly one flag per original list. On a list of length $s$, start with the first flag. At each intermediate flag forbid its conjunction with the previous prefix and form the next prefix as the OR of the two. Require opposite values on the final prefix and last flag. This costs $`s-2`$ fresh names. Require each first-list flag to imply the queried bit is its half, zero on the first $a$ and one on the second $a$. Expand binary clauses using both signs of the first spare name. This preserves every assignment and creates no additional choices.

One address consists of a half $b$, an index in its $a$ positions and a choice on each list of length $r$. There are $`\ell`$ addresses per half. For each owner use a separate copy of the first list, including the original. Give it the all-negative clause on that copy's flag and the two other flags at this address. These slots are pairwise distinct. No positive-length prefix clause uses all three lists. A binary clause involving only flag or prefix names uses a spare preceding all lists. When one endpoint is the queried name, there can only be a first-list flag and one spare beside it. Thus no fixed clause occupies a private slot.

Once the prefix is fixed each address gives exactly one assignment to the remaining names. It violates precisely the $k$ private clauses at that address before activation. Consequently **a trial extends exactly when at least one address in that half has every permission**. This is a statement about the original SAT assignments. Equivalence with simultaneous coverage follows from the cited public construction.

## Keeping the counts fixed

In each half start with an independent binary matrix of $k$ rows and $m$ columns. A hit is an all-ones column. Map a column $x$ to the $k$ permissions at one address or use the following expansion. Take $`L=1`$ for the direct layout, $`L=2^k-1`$ for the expanded one, $`m=\lfloor\ell/L\rfloor\ge 1`$. In the expanded layout index $L$ consecutive addresses by the nonzero binary words $y$ of length $k$. For owner $i$ in cyclic order put

```math
v_i(x,y)=1+y_i+x_i y_{i+1}\quad\text{in }\mathbb F_2 .
```

Fill any unused addresses with zero permissions. Each bit uses only the corresponding owner's private bit. At the final index, all ones, the output column is $x$ itself.

If a bit of $x$ vanishes, the equations $`y_i=x_i y_{i+1}`$ imply $y=0$ successively around the cycle. Thus the linear part is invertible and the block contains each pattern except all ones exactly once. If $x$ is all ones, the kernel is the two constant words, and the linear image is the even subspace. Exactly one address survives. In both cases every proper subset of output rows sees a full-rank linear projection on all $y$. Removing the zero index subtracts the same one copy of the projected all-ones pattern. Thus every proper joint histogram in the block is independent of $x$. This does not hide the order of labelled positions.

**Exact cost of this extra condition.** Suppose a deterministic substitution acts separately on each source column, each owner's output string depends only on its own bit, each proper joint histogram is fixed, and a hit gives one or more surviving positions while a nonhit gives none. For any two nonhits the full histograms agree. Start at the all-ones cell of multiplicity zero. At an unknown cell with a zero bit, the marginal omitting that bit gives its sum with a cell having fewer zero bits. Induct. Now choose a position surviving on a hit. Each row there has output one at input one and must give zero at input zero by changing just that row. This one position therefore attains every nonhit word as the source ranges over nonhits. Their common histogram must contain all $`2^k-1`$ of them. The cyclic construction attains this bound. The proof charges single-column ownerwise substitutions with the specified histograms.

## From a communication problem to one pair of hard laws

Use the following published comparisons with theorem numbering and links to the authors’ full versions. The prior checks covered unique intersection, missing-party protocols, minimax transcript laws and statistical randomized encodings.

* In the randomized number-on-the-forehead model each of $k$ parties sees every row except its own. Under the promise of at most one hit, distinguishing no hit from one needs worst-case communication $`\Omega(\sqrt{ m }/(2^k k))`$ at error one third by [Sherstov, Communication Lower Bounds Using Directional Derivatives, Corollary 5.3](https://web.cs.ucla.edu/~sherstov/pdf/directional.pdf#page=61). Complement the answer if necessary. This is the unique disjointness bound, with both signs of the original decision available.
* Use [Ben-David and Blais, A New Minimax Theorem for Randomized Algorithms, Theorem 4.6](https://cs.uwaterloo.ca/~eblais/assets/pdf/minimax.pdf#page=29) on an ordinary finite query problem. One pair of distributions on opposite labels controls the squared Hellinger distance between transcript distributions by 3,000 times the **smaller** of the two expected costs divided by the worst-case randomized query complexity at error one third. The theorem includes the choice of deterministic tree in the transcript. Their proof for two-party communication via query coordinates motivates the next step. Theorem 4.5 alone would charge an average and does not directly justify separate endpoint costs.

For one promised matrix form a finite table containing the value of every Boolean function expressible as an XOR of $k$ functions, one per party, each omitting its own row. This describes a query model only. No implementation enumerates this table. It identifies the original matrix since it includes single bits. Write $R$ for its bounded-error randomized query complexity for the hit predicate. Communicate one bit per party to answer a table query on the common blackboard. A public random choice and the answers determine the next query and final output. Therefore

```math
R=\Omega\left(\frac{\sqrt{ m }}{2^k k^2}\right).
```

Conversely, fix all bits of the other half. In a degree at most $`k-1`$ query on the public masks, substitute each varying slot by its unary function in one row. Every monomial omits some row. Assign it to the first party whose row it omits and take the XOR in each part. The probe is one table coordinate. This works independently at every vertex of an adaptive tree, even for dense mixed monomials involving both halves.

Apply Theorem 4.6 to this single finite table problem. Obtain distributions $`\mu_0,\mu_1`$ on no hit and one hit respectively. For $`i,j\in\{0,1\}`$ push the product $`\mu_i\times\mu_j`$ to the two halves of the public trials. These are existential laws, with no efficient sampling assertion. At 10 only bit zero works, at 01 only bit one works, at 00 neither, and at 11 both.

For neighboring corners $X,Y$ of this square, generate the unchanged half from its common independent law. A table algorithm simulates the original receiver without revealing that half. Include its sampling in the seed for the analysis. Conditional on the seed this is a deterministic table tree. The distance bound applies also to transcripts retaining the original probe names and seed. Equivalently, average the deterministic squared Hellinger bounds over the common seed, using disjoint seed labels and the inequality that the average minimum is at most the minimum average. Postprocessing cannot increase the distance.

Write $`P_X`$ for the full transcript law including output and public randomness, $`c_X`$ for its expected probe count. Since total variation is at most the square root of twice squared Hellinger distance,

```math
\mathrm{TV}(P_X,P_Y)
 \le \sqrt{6000\,\min(c_X,c_Y)/R}. \qquad (1)
```

This estimate holds for every tree whether or not it answers correctly. The same pair of laws works for all success targets. For potentially unbounded stopping times first work at a finite truncation, retaining an unfinished flag. Pass to the limit by almost sure termination on the finite inputs. Repeated queries may be cached. None of these transformations needs a solver for the promise.

## Charging the starting corner

Set $`\gamma=2p-1`$ and $`d=\sqrt{6000c_X/R}`$. The forced laws give output probabilities separated by at least $`\gamma`$. From either 00 or 11 as $X$ the two forced laws are neighbors of $X$, giving $`\gamma\le 2d`$ by (1).

Now let $X$ be a forced corner, $Y$ a neighbor and $Z$ the opposite forced corner. The second edge cannot simply be priced at $X$. On the original tree stop before a query at the first prefix $s$ with

```math
P_Y(s)\gt 2P_X(s).
```

Use the same stopping rule on all inputs. It depends only on the tree, the two laws and the prefix, so in this unrestricted analysis it costs no probe. It includes the case of positive intermediate mass and zero starting mass. Write $U$ for the union of these disjoint first-stop subtrees in the original experiment. Summing their masses and using (1) on ordinary transcripts gives $`P_X(U)\le P_Y(U)-P_X(U)\le d`$. On every retained query vertex the intermediate mass is at most twice the initial mass, so the new expected cost at $Y$ is at most $`2c_X`$. Apply (1) on the stopped second edge. Its total variation is at most $`\sqrt 2\,d`$. For the event $A$ of answering the sign required at $X$, the ordinary event $`A\setminus U`$ is observable on stopped transcripts. Thus

```math
\begin{aligned}
P_X(A)&\le P_X(A\setminus U)+d\\[0pt]
 &\le P_Y(A\setminus U)+2d\\[0pt]
 &\le P_Z(A\setminus U)+(2+\sqrt 2)d\\[0pt]
 &\le P_Z(A)+4d.
\end{aligned}
```

On **each** law, including both laws where either answer is accepted, this yields

```math
c_X\ \ge\ \frac{\gamma^2R}{96000}.
```

A complementary statement bounds fast exits. Cut off after $T$ replies, distinguishing an unfinished run from either bit. For each bit compare its early output event to the forced law on which it is wrong. The two paths from any given corner to those two target corners have total length two. Their error budgets are each at most $`1-p`$. By (1),

```math
\Pr_X[\text{finished by }T]\le 2(1-p)+2\sqrt{6000T/R}.
```

The expected-cost argument avoids losing another factor of the bias from this tail estimate.

## Scale, escape and reconstruction

Take $`r=(k+1)a`$. Then $`n-h=6(k+1)a-5`$. When $`\ell\ge L`$, the four lower bounds are each at least

```math
\Omega\left(
 \frac{(2p-1)^2 (n-h)^{3/2}}{2^k k^{5/2}\sqrt L}
\right).
```

At three owners this gives the stated result for unrestricted quadratic probes. With $`k=\lfloor c\log_2 N\rfloor`$, $`a=\lfloor N/(6(k+1))\rfloor`$, the remaining number of names is of order $N$. At fixed bias the numerator after absorbing the exponential terms grows as $`N^{3/2-c}`$ directly or $`N^{3/2-3c/2}`$ with the histogram condition, over a factor of order $`(\log N)^{5/2}`$. These grow without bound for $`0\lt c\lt 3/2`$ or $`0\lt c\lt 1`$ respectively. For two owners the [direct parity result](four-stopping-costs-for-one-forced-public-bit.md) is stronger.

A single bit of degree $k$ suffices on these four distributions. Take the XOR of the products of all permissions at each address of half zero. The promise of at most one survivor in that half makes the result its live indicator. Return zero for one and one for zero. Arbitrary multiplicities can defeat that parity. For accuracy three quarters without the uniqueness promise, choose a half uniformly and a uniform subset of its addresses, test that same polynomial on the subset and predict the chosen half on one, the opposite half on zero. With just one live half, choosing the empty half always succeeds and choosing the live half succeeds half the time. In both versions, evaluating the query from raw data can charge $`k\ell`$ reads.

There is also a deterministic depth check **without** the uniqueness promise. At any dead input fix the half chosen by a correct deterministic algorithm. In the opposite half independently toggle each source column between its existing value and all ones. The toggles are $m$ fresh bits and every public slot is affine in them. The same dead leaf cannot contain any nonzero toggle vector, which would force the opposite answer. Its path indicator is the product of the query-answer tests along that path. The zero vector indicator has binary degree $m$, so depth is at least $`\lceil m/(k-1)\rceil`$. This argument would be invalid with only the single-survivor promise, since it uses all toggle vectors.

The [receiver](../experiments/read_a_forced_mark_from_many_owner_probes.py) scans the two trials, verifies their common fixed rows, removes every address with a required private clause, and produces and checks one assignment per remaining live half. This takes $`O(n^3)`$ indexed word operations on ordered sparse rows with streamed activation bits, including the decision on a dead prefix. The Python controls allow $`O(n^6\log n)`$ bit operations with large integer masks. Charge public template generation and input verification separately for the complete amplified matrices as in the [earlier receiver](reading-one-forced-bit-through-private-demand-blocks.md#public-data-clock-and-comparison). The tests use the original ordered outer projections. They do not generate the amplified arrays.

The access bound also counts individual output bits read from any randomized encoding whose bits, with the independent coins fixed, have degree at most $`k-1`$. Grant even those coins to the decoder. The [preprint on quadratic statistical randomized encodings, 2026/2817, Theorem 4.12](https://eprint.iacr.asia/2026/2817.pdf#page=3) gives polynomial output length relative to a supplied mod-two branching program and security parameter. That can be many bits. It does not give a constant number of quadratic probes for decoding an extending sign. The histogram condition here addresses only the stated unlabelled counts, with no privacy guarantee about the individual slots.

## Reproducible tests

The [checker](../experiments/compare_unrestricted_quadratics_on_private_activation_slots.py) used three owners, $`a=1`$, $`r=4`$ and empty history. It enumerated all $`2^{19}`$ assignments to the 58 common clauses. Exactly 32 survived. Each of those assignments falsifies precisely three of the 96 privately controlled clauses. The alphabet had 7,752 ordered positions. On all 4,096 pairs of two-column matrices exactly 118 positions were active, and all proper row histograms agreed within blocks. Among 3,969 promised pairs the counts in order 00, 01, 10, 11 were 2,401, 686, 686, 196. The test checked all 4,657 monomials through degree two, an XOR partition and its insensitivity to every omitted private bit. It tested all column substitutions through eight owners and 20 held-out trials through five owners, including prior histories and multiple survivors.

A sharp one-reply control freezes the second column to zero in each half. One first column is all ones, the other any of the seven nonhits. Any deterministic postprocessing of one quadratic answer remains quadratic. XOR its values on all fourteen forced inputs. They form two three-dimensional cubes with their intersection point counted twice and cancelled. The XOR vanishes, since every degree-two monomial omits a free bit on each cube. Correct predictions have odd weight seven, giving accuracy at most $`13/14`$ on the uniform law. Randomize over a half and an exceptional nonhit in that half. The sum modulo two of the hit and exception indicators is quadratic because their leading terms cancel. Predict this half on one, the other on zero. Every forced input has exactly one failure in fourteen equally likely choices, verified on private slots. This uses exact finite randomness, or arbitrary approximation with bounded fair bits.

For a check on the endpoint argument, take uniform distributions within the promised two-column classes. Test whether owner zero has no ones in the two final block positions of the first half. On 10, 00 and 01 this event has probabilities $`0,16/49,16/49`$. Make 96 additional probes only on this event. Expected costs are $`1,1585/49,1585/49`$, whereas the stopped tree uses one everywhere. This tests a zero-probability prefix. These small uniform laws are not assumed to be the asymptotic minimax distributions.

The [Lean file](../lean/PrivateActivationOwners.lean) proves `Tree.stoppedCost`, `Tree.abortedMass`, `Tree.twoEdges` and `endpoint` for the finite-tree and scalar parts. The communication and minimax theorems, simulation and histogram construction remain mathematical premises or proofs. The signed archive passed with Lean 4.19.0, trust zero and only `propext`, `Classical.choice` and `Quot.sound` reported.

```sh
python3 -B experiments/compare_unrestricted_quadratics_on_private_activation_slots.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PrivateActivationOwners.lean)
```

The central question remains finding an extending bit on arbitrary formulas. A restricted input cost of polynomial order is compatible with such an algorithm. Neither an unrestricted separation nor an implication under $P=BQP$ follows.
