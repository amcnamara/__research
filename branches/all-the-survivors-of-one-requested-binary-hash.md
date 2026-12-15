# Listing all the survivors of one requested binary hash

A decoder that weakly recovers a planted word at **one fixed width** suffices to list every survivor with high probability on the same distribution of binary equations. This includes requests with no words and those with several words. No solution or privileged coordinate is given to the listing algorithm.

Use the signed exact-one product, public activation matrices and two probability laws of [recovery at the requested width](recovering-in-the-requested-one-hot-bucket.md). There are $`n=3k`$ bits, $`M=3^k`$ words $W$ and $B$ active rows. Write the equations as $`Ax=d`$ and put $`\lambda=M2^{-B}`$. The uniform law has independent uniform $A$ and $d$. The planted law has independent uniform $A$ and $`y\in W`$, with $`d=Ay`$. Count words before the mask test. The final signed response can be filled in after finding each word.

Suppose a fresh callable procedure, on this fixed signed source and width, returns at most one word and hits the **actual plant** with average probability at least $`\epsilon\gt0`$. There are no restrictions on how it distributes its success. It may depend on the entire public input. Other public pins used inside it can be sampled internally. Charge a bounded running time on all calls, for instance by using the parent's already capped extractor. If a known mean clock is available only on the planted law, capping at twice that mean divided by $`\epsilon`$ retains at least half the success, to use in place of $`\epsilon`$.

For any $`0\lt\eta\le1`$, all survivors can be listed with probability at least $`1-\eta`$ under **each** input law. A sufficient number of decoder calls is

```math
O\left(\frac{\sqrt{1+\lambda}}{\eta\,\epsilon^{3/2}}
  \log\frac{2(1+\lambda)}{\eta^2}\right).
```

There is polynomial work per call and per printed answer. In particular a weak aggregate reader on these signed sources gives polynomial-time listing throughout the parent's logarithmic band for inverse-polynomial error. Composing with the parent permits its internal changes of width. The amplification itself uses only the designated width. An arbitrary survivor at planted probability $a$ in place of the actual word is enough at $`\epsilon=a^2/(1+\lambda)`$, by (1) and Cauchy in the parent.

The output is always a verified subset. The success probability concerns equality with the full requested list on a random instance, including the algorithm's randomness. It does not certify completeness on an individual input, give a worst-case reduction or promise all right sides simultaneously. In particular the algorithm is allowed to fail on unusually large lists. When $`\lambda`$ is exponentially large, printing even a typical list may itself require exponential time.

## Comparison with earlier amplification arguments

[Agrawal et al., version three, Section 5.1.2 and Theorem 5.17](https://arxiv.org/pdf/2304.01787v3#page=43) permute and resample entries for planted sums, with a factor of $`(k/\gamma^2)^k`$ in their vector result at success $`\gamma`$. Here there are growing numbers of triples and a fixed partition, with inverse-polynomial success allowed. [Aggarwal, Gupta and Zeyong, version two, Section 4](https://arxiv.org/pdf/2605.10056v2#page=13) combine learning problems, with different dimensions and noise. [Kim et al., Theorem 2](https://arxiv.org/pdf/2610.29175v1#page=23) study direct binary regular decoding by guesses and linearization. We use the symmetry of the planted word, then a walk on the matrix keeping the width and every block fixed.

Grant the rank-one graph of [Barak, Kothari and Steurer, page 3](https://arxiv.org/pdf/1804.08662v1#page=3). The walk below also permits zero increments. We give its elementary Fourier calculation to track the probability cost of preserving a plant. No small-set expansion conjecture is assumed. These comparisons leave priority open.

## Preserve each possible plant by guessing its extra right sides

Write $f$ for the vector of negations on the source bits. Thus $`x+f`$ has one unit per block. Apply a cyclic permutation independently in each block, with block diagonal permutation $P$. The corresponding map of words is

```math
x'=Px+\Delta,\qquad \Delta=Pf+f .
```

Uniform cyclic choices act transitively on $W$. On input $`(A,Ay)`$ this transforms the plant to $`y'=Py+\Delta`$, the coefficient matrix to $`AP^{-1}`$, and the right side to $`Ay+AP^{-1}\Delta`$. For each fixed $y$, let $`f_y(A)`$ denote the probability, over ideal uniform rotations and one fresh decoder execution, that inverting this change returns $y$. Since the rotated matrix is uniform for every rotation when $A$ is uniform,

```math
\mathbb E_A f_y(A)=\mu\ge\epsilon
```

for every $y$, with one common $`\mu`$. The proof does not require computing $`f_y`$. The algorithm uses both this rotation and a matrix change **before** that rotation.

In one pass draw independently uniform binary matrices $`C\in\mathbb F_2^{B\times L}`$ and $`R\in\mathbb F_2^{L\times n}`$. Replace the original equations by

```math
(A+CR)x=d+Cg
```

for each of the $`2^L`$ choices of $`g\in\mathbb F_2^L`$. For every choice apply the rotation, run the decoder afresh, check its candidate on the changed instance, undo the rotation and verify against the **original** source and equations. Keep all distinct verified answers, continuing even after a successful guess. The same rotation within a pass suffices. For any fixed actual survivor $y$, the guess $`g=Ry`$ preserves $y$. Wrong guesses with $`C(g+Ry)=0`$ may also preserve it. Nothing in this protocol assumes that the correct guess can be recognized.

For ideal rotations the true-guess success as a function of the starting matrix is

```math
G_y(A)=\mathbb E_{C,R} f_y(A+CR).
```

For any binary coefficient array $H$ use the character with exponent the binary entrywise dot product with $H$. Its multiplier under the change is the expected sign of that dot product with $`CR`$. Conditioning on $C$ and averaging over $R$ gives the indicator of $`C^\top H=0`$. This has probability $`2^{-L\,\mathrm{rank}(H)}`$, since each column of $C$ must independently annihilate the column space of $H$. Thus for **uniform starting matrices**, Parseval gives

```math
\mathbb E_A(G_y(A)-\mu)^2
\le 4^{-L}\mathrm{Var}_A(f_y)
\le 4^{-L}\mu .
```

Sampling the actual rotation by drawing $`\lceil\log_2 M\rceil`$ bits and assigning unused indices to the identity includes an ideal uniform rotation with probability at least one half. Whenever $`G_y(A)\ge\mu/2`$ the actual pass hence returns $y$ with probability at least $`\epsilon/4`$. The fraction of exceptions for this $y$ is at most $`4\cdot 4^{-L}/\mu`$. Repeat $J$ passes with independent random choices and fresh decoder calls. Averaged over the planted law, the probability that the returned list misses the actual plant is bounded by

```math
F=4\cdot4^{-L}/\epsilon+\exp(-J\epsilon/4).
```

The first term is paid once. Repeating on the unchanged matrix alone does not remove an exceptional set where the decoder always fails.

## Missing one survivor suffices to fail the list

Let $X$ be the original bucket size and let $D$ count missing words. Under the uniform law, summing over individual words and their one possible right side gives

```math
\mathbb E_U D
 = 2^{-B}\sum_{y\in W}\Pr_{A,\text{coins}}[y\ \text{missed on }(A,Ay)]
 \le \lambda F .
```

The probability of an incomplete list is at most this expectation. For a planted input the density of the file relative to uniform is $`X/\lambda`$. Even when the planted word was found, another word might be missing. Cauchy and $`\mathbb E_U X^2\le\lambda+\lambda^2`$ give

```math
\Pr_P[D\gt0]^2
=\left(\mathbb E_U[(X/\lambda)\mathbf1_{\{D\gt0\}}]\right)^2
\le (1+\lambda)F .
```

With $`z=(1+\lambda)/\eta^2`$, choose the least nonnegative $L$ with $`4^L\epsilon\ge8z`$ and take $`J\ge(4/\epsilon)\log(2z)`$. Then $`F\le1/z`$, which suffices for both laws. Empty buckets are always answered correctly by verification alone. The cost is $`J2^L`$ calls, even if many guessed right sides coincide. This argument does not rely on independent success between guesses in a single pass.

### Actual public entry

Recover the proper clauses at their indexed offsets and the source partition by grouping the five forbidden patterns per triple. Exactly one translation in each block takes the allowed patterns to the three unit vectors. The original pins reveal the width and the affine rows. For the decoder interface use canonical pins at that width, with dormant rows, mask and polarity zero, and active signed source and gate rows unchanged. Only a decoder of the equations themselves is assumed here. If using the aggregate reader, invoke the parent's decoder, including its own seed and mask generation, on those equations. A reader guaranteed only for uniform masks is never required to succeed on a canonical mask.

The [listing code](../experiments/listing_one_hot_survivors_at_a_fixed_binary_width.py) constructs both public numbered arms on each call. At the end it restores every original pin including dormant rows, uses the actual supplied mask and polarity on each word, and checks the resulting marked extension on both primes. On a correct list this also answers every mask on the bucket by evaluating it on the listed words. These are fresh calls to a procedure. Independent passive examples at random matrices do not supply those calls.

### Finite comparisons

The [replay](../experiments/listed_words_on_signed_regular_decoding_rows.py) uses an adversarial decoder which only returns its fixed preferred word, only if valid and only if the first active coefficient row has even weight. Its planted success at every positive width is $`1/(2M)`$. This is a deliberately small finite stress case. It decays exponentially on growing sources.

* At one signed triple and width two, enumerate all $256$ requests, four rotation digits including one duplicate, all $32$ pairs of mixing column and extra row, and both guesses. Among $65536$ calls, $8192$ changed answers pass their own equations. Of these $3072$ fail the original equations. Another $1024$ use a wrong guess but preserve the output because the mixing column vanishes. Exact inclusion-exclusion for $64$ independent passes gives full-list failure about $0.00403738$ uniform and $0.00806859$ planted.
* At two and three triples, widths three and four, direct rank-one averaging gives the predicted multiplier on a canonical character of every rank. For an odd first row the gate becomes favorable on $128$ of $512$ and $2048$ of $8192$ increments respectively. The correct guess preserves the intended word. No wrong guess preserves it across that change. From even parity there are $64$ and $512$ redundant wrong guesses.
* A request fixing the first literal in every block except the last has three survivors. The original gate is closed on every such test. A seeded $256$ passes with one extra row per pass, both guesses and both original polarities use $1024$ numbered calls per size. Both signs recover exactly $`\{12,20,60\}`$ and $`\{20,340,404\}`$. The latter checks use $17799$ public names. Separate dead and all-live controls return zero and all $9$ or $27$ words. These are observed results at small caps. For $`\eta=1/8`$ the proven budgets in the code are $165888$ and $995328$ calls per list. The replay uses the sparse signed public rows and grants their earlier full matrix expansion.

[Lean 4.19](../lean/PlantedListTransfer.lean) checks the finite variance-to-miss bound and the planted list tilt at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The character calculation, concentration hypotheses and algorithms remain mathematical and computational arguments. No efficient weak decoder is supplied, and no class equality is inferred.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/listed_words_on_signed_regular_decoding_rows.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PlantedListTransfer.lean
```
