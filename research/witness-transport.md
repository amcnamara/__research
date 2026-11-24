# How much can transmission increase the cost of finding a SAT witness?

Let $R(m)$ be the least raw file-size cutoff at which every program-and-timeout description of at most $m$ bits fails on some satisfiable file. Different descriptions can fail on different files. For the repository’s fixed search, Lean proves

$$R(4j+3)\le 5000(j+1)^2 2^j.$$

The earlier bound was $R(2j+1)\le 200(2^{j+1}+1)$. The new family defeats the entire catalogue through any fixed rational multiple below four of the binary digit count of the corresponding cutoff, for all sufficiently large $j$. The separation criterion requires this for arbitrarily large coefficients. The constants here describe a specified binary catalogue, signed-clause syntax and single-head guest. [New cutoff and growth proof](../PhysicalPnp/FixedSearchDotRadiusScale.lean) · [Earlier radius and separation criterion](../PhysicalPnp/FixedSearchFailureRadius.lean)

## What is the first bit worth?

Start with a line of Boolean variables. Each edge carries a sign telling whether the neighboring variables agree or differ. Pin the right endpoint to true. Every one of the $2^n$ sign strings gives a distinct positive file and exactly one assignment. To set the left endpoint, the checked search must predict whether the number of sign changes is odd. The actual first query restores a five-bit unit clause to the raw file. The proof follows the parser’s variable order and the emitted bits. [Unique assignment and first query](../PhysicalPnp/FixedSearchParityWitness.lean) · [Distinct files and native control](../PhysicalPnp/FixedSearchParityExperiment.lean)

For an adaptive classical reader, flip the first sign it has not observed. The reply, observed coordinates and values stay fixed, while parity reverses. Exactly half of the incomplete first reads are wrong. The actual tape instrumentation accounts for writes, halted states and blank cells. A reader using finite random coins that succeeds with probability at least two thirds on each input needs at least $n/3$ distinct sign reads on average over the uniform input. A mixture of a full read and two constant guesses attains this. With fewer than $n/2$ coherent raw-bit queries for that first reply, the average probability of a complete checked witness is at most one half, even if the remaining bits can use the entire input afterward. The physical assumptions concern access to the raw file and when the first bit is committed. [Tape instrumentation](../PhysicalPnp/FixedSearchParityProbe.lean) · [Classical counts and sharp mean](../PhysicalPnp/FixedSearchParityBlindWork.lean) · [Coherent witness bound](../PhysicalPnp/FixedSearchParityReadout.lean) · [Beals et al., quantum query lower bounds](https://arxiv.org/abs/quant-ph/9802049)

One ordinary single-head program recovers every witness in this family. Given a false-pin question, it keeps a cursor at the name of the variable being tested, finds that name in the edge clauses, and accumulates parity to the endpoint. On a question of $L$ bits its native clock is $4(L+2)^2$. One index paired with one polynomial timeout at each cutoff covers every chain below that cutoff. The family is a tractable instance of 2-SAT. [Executable reader and native clock](../PhysicalPnp/FixedSearchParityReaderRun.lean) · [Common cover](../PhysicalPnp/FixedSearchParityCover.lean) · [Aspvall, Plass and Tarjan, 1979](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf)

## What changes when both sides can read every bit?

Put an $n$-bit word $a$ in signed unit clauses at the left. On the right put a second word $b$ in clauses enforcing $y_{i+1}=y_i\mathbin{\mathrm{XOR}}(a_i\mathbin{\mathrm{AND}} b_i)$. Pin $y_n$ to true. The $4^n$ pairs now give distinct uniquely satisfiable files. The first false-pin reply is the parity of the positions where both words have a one. Both halves have fixed lengths independent of their contents. For the unpadded input a raw reader recovers all $2n+1$ witness bits in at most $4L+10$ charged list and counter operations. [Logical constraints](../PhysicalPnp/FixedSearchDotWitness.lean) · [Physical split and actual query](../PhysicalPnp/FixedSearchDotWitnessFiles.lean) · [Raw recovery and work units](../PhysicalPnp/FixedSearchDotWitnessMeter.lean)

With unrestricted computation on either side, $n$ communicated bits suffice for the entire witness. The left party sends $a$ and the right party combines it with $b$. Any deterministic two-way protocol sending at most $n-2$ bits gets the first reply wrong on at least a quarter of all pairs. With $n-4$ bits the error is at least three eighths. The proof uses orthogonality of the Boolean inner-product signs on the pairs that yield a given transcript. Chor and Goldreich studied this communication problem. Here the transcript fixes the first bit of a checked witness on a concrete positive file. [Dialogue bounds](../PhysicalPnp/FixedSearchDotDialogue.lean) · [Protocol on the raw halves](../PhysicalPnp/FixedSearchDotExperiment.lean) · [Chor and Goldreich](https://doi.org/10.1137/0217015)

## How do tape motions become failed witnesses?

Insert $g$ copies of $(y_0\lor\neg y_0)$ between the halves. This adds exactly $8g$ raw bits and preserves the model and its first query. At any of those cuts, record the control each time the head crosses and its one final answer. Equal records on two runs permit splicing their left and right input halves while preserving that record. Runs may halt at different times. To simulate a guest that returns a default answer at a timeout, the compiled control explicitly holds its clock. For catalogue index $i$ and timeout $u$, the padded crossing alphabet has $A=(u+1)(i+5)+4$ symbols. [Spacers in the serialized formula](../PhysicalPnp/FixedSearchDotSpacer.lean) · [Splicing proof](../PhysicalPnp/FixedSearchDotCrossingTrace.lean) · [Clock alphabet](../PhysicalPnp/FixedSearchDotCrossing.lean) · [Hennie’s original crossing sequences](https://www.eecs.tufts.edu/~aloupis/comp260/lectures/hennie-1965.pdf)

Write $P=4^n$ for the number of input pairs, $E$ for the number of complete witness failures, and $T$ for the sum of first-query native running times on those pairs. If $8A^k\le 2^n$, then

$$8g(k+1)P\ \le\ 32g(k+1)E+2T.$$

The proof allows some inputs to cross often and others to fail. Summing over spacer cuts charges each head transition at most once. If the common native clock is $u+1\le 2g(k+1)$, the inequality gives $8E\ge P$. All programs can inspect the ordinary public file, revisit either half, overwrite cells, and return a full assignment. [Partial transcript inequality](../PhysicalPnp/FixedSearchDotDialoguePartial.lean) · [Sum over tape cuts](../PhysicalPnp/FixedSearchDotCrossingWork.lean) · [Transfer to checked failures](../PhysicalPnp/FixedSearchDotDelay.lean)

## Which programs does the construction defeat?

Take $m=4j+3$, $s=2^{j+1}$, $g=k=s$ and $n=(4j+6)s+3$. The binary pairing of index and timeout implies $u<s^2$ for every eligible word of at most $m$ bits. Its crossing alphabet fits the $n$-bit requirement above. Ineligible words already fail on every file. Thus every description in the full catalogue misses at least one eighth of the same explicit population. The exact file cutoff used in the proof is

$$N_j=1+\bigl(2\operatorname{size}(2n+1)+3\bigr)(24n+5)+8s,$$

where $\operatorname{size}$ counts binary digits. At most $8(m+1)$ positive files from this population suffice to expose every candidate. Lean establishes the existence of that finite list and supplies an executable checker. The small census exercises the machinery directly. Two transmitted bits followed by a perfect continuation missed 96 of 256 distinct four-coordinate inputs of length 614 bits each. [Population, description clock and finite certificate](../PhysicalPnp/FixedSearchDotRadius.lean) · [Executable checks](../scripts/CheckWitnessCommunication.lean)

| Description budget $m$ | Binary digits of $N_j+1$ | Ratio |
| ---: | ---: | ---: |
| 259 | 85 | 3.05 |
| 1,027 | 281 | 3.65 |
| 4,099 | 1,053 | 3.89 |

These are upper cutoffs. The actual first failure can be much shorter. [Digit counts proved in Lean](../PhysicalPnp/FixedSearchDotRadiusScale.lean)

The same fraction applies to distinct padded file spellings and to the calibrated physical apparatus. An eligible setting that finds a witness on the whole population needs at least $2^{4j+4}$ installed data ports in this compiler. Every cheaper setting misses at least one eighth of the files, with independent choices of admissible faults on each. This counts allocated binary port positions. Inferring a thermodynamic entropy from the count would require a separate estimate of independently distinguishable configurations. [Distinct files, allowed faults and installed ports](../PhysicalPnp/FixedSearchDotRadiusPorts.lean)

A raw decoder can remove the middle tautologies without being told $g$ or $n$. The trailing variable directory survives byte for byte, including on the zero-variable-pair case with its single terminal node. It returns the entire verified assignment within $9L+26$ charged list and cursor operations. A separate fixed, single-head program computes the first reply on every spaced file within $4(Q+2)^2$ native transitions on a question of length $Q$. [Full output and cursor meter](../PhysicalPnp/FixedSearchDotSpacerReader.lean) · [Native first answer](../PhysicalPnp/FixedSearchDotFirstReaderQuery.lean)

## What would have to change to get past four?

The two sufficient inequalities for this spacer proof require $4(u+1)\le L(L+1)$ on a file of length at most $L$. At every cutoff there is already an eligible word of length at most $4\operatorname{size}(L+1)$ with a clock outside these inequalities for **every** spacer file through $L$. That word can still fail for other reasons. Enlarging this same spacer and reapplying the inequalities cannot certify its failure. [Ceiling for this proof method](../PhysicalPnp/FixedSearchDotRadiusCeiling.lean)

A separate local-wire experiment helps interpret this ceiling. Put one input bit at each of $L$ consecutive sites and forward one bit per wire per tick. In $L$ ticks a receiver at the end has seen the whole word. The total traffic over all cuts is exactly $L(L+1)/2$ bits, and each cut attains its minimum for lossless gathering. This accounting leaves the receiver’s storage and subsequent computation unrestricted. A candidate route beyond the quadratic transport cost must therefore charge some further operation, such as the computation that remains once all input bits have arrived. [Wire rule, received word and optimal traffic](../PhysicalPnp/TransmissionGather.lean)
