# One batch of replies for all pooled parity tests

The [growing-cap reduction](recovering-a-passive-parity-as-the-number-of-witnesses-grows.md) at `c37a36870` has the advertised coefficient even when the replies use every row. Its two right-side conventions can use **one stream per size and rank**. With an external independent-noise learner using at most $H$ examples on a call, a constant number of batches of $H$ ordinary observations suffices in total. The number of capped calls is $`O(K^2H)`$ for witness cap $K$. The calls may be correlated. Only their verified outputs matter.

Use the original law on a public proper signed ternary formula with $n$ names, $M$ solutions $`x_i`$ and $`1\le M\le K`$. Let $D$ be the odd-power tag length. Require decoding through the largest odd number at most $K$. A logarithmic cap fits the [original tag](one-witness-from-the-average-over-forced-histories.md). Each observation has two independent uniform indices below $`q=2^{\lceil\log_2(n+2)\rceil}`$, all $`q-1`$ independent affine rows, a uniform mask $h$ of length $D$, an independent uniform polarity $z$ and one answer $b$. The active width $m$ is the first index unless the second is below four, when it is zero. The active equations are $`Ax=a`$. The signed agreement given a nonempty bucket with a forced answer has mean at least $`c\gt0`$. Observations are independent with the same law.

## Average the spaces and keep the rank probability

Write $E$ for the tag and $J$ for insertion into its linear coordinates. Fix **all** observation data including the reply and inactive rows. In a stream indexed by $`1\le k\le K`$ and $`0\le r\lt k`$, sample an independent uniform binary $m$ by $`k-1`$ matrix $B$. At rank $r$ factor it as $`LC`$, with $C$ a normalized basis of its row space $S$ and $L$ a full column rank frame. The normalization gives $`C{\bf1}=0`$ or $`C{\bf1}=e_1`$. Eliminate by reduced rows and use the first odd row to clear the other row parities, updating $L$ inversely. At the wrong rank use a fresh uniform input of length $`D+rn`$ and an independent fair bit.

For a separate fixed right side $w$ equal to zero or the first unit vector when available, use a uniform $m$-bit selector $v$. The output on matching rank is
```math
 (h+J(A^\top v),A^\top L),\qquad\space
 b+z+a^\top v+a^\top Lw+(k+1\bmod 2).
```
At each width the joint input is uniform. Given $`L,v`$ the raw block is uniform by linear surjectivity on the unconditioned random matrix $A$, and the mask remains uniform even given $A$. There is no rejection conditioned on $A$. This uniformity is a statement about the random observations, separate from the fixed-observation identity.

Consider a frequency with tag $e$ and raw columns $Y$ of height $n$. Write $`x_*`$ for the linear block of $e$. In the expected sign of label plus inner product, change $v$ to $`v+Lw`$. The label's constant term cancels the right-side contribution, leaving an extra inner product with $`x_*w^\top`$. Thus even at a fixed observation and frame, after averaging just over $v$,
```math
 f_{k,r,w}(e,Y)=f_{k,r,0}(e,Y+x_*w^\top).
```
Wrong ranks contribute zero to both. The unshifted raw direction can lose rank, with no change to the rank of the sampled frame. This is the pooled version of [subtracting the augmented tag at a fixed width](turning-a-noisy-parity-direction-into-one-passive-answer.md#one-representative-with-no-constant-column). In particular all $`K(K+1)/2`$ streams can take $`w=0`$.

To check the weight, write $`I_T`$ for simultaneous survival of a subset $T$ of the solution indices. The corrected signed force, zero off the forced event, is
```math
 (-1)^{b+z}\sum_{T\ne\varnothing}(-1)^{k+1}2^{1-k}I_T\space
 \sum_{\substack{U\subseteq T\\ |U|\ \mathrm{odd}}}\space
 (-1)^{h\cdot E_U},\qquad k=|T|,\quad E_U=\bigoplus_{i\in U} E(x_i).
```
This is the difference between having no negative survivors and having no positive survivors, times the answer sign. For a term take $`e=E_U`$ and remove one member of $U$ from $T$. Then $`I_T`$ requires $`Ax_*=a`$ and $`A(x_i+x_*)=0`$ for each remaining member. Indeed $`x_*=\bigoplus_{i\in U}x_i`$ and the omitted equation follows by adding the others in $U$. Put the remaining differences in a matrix $X$ as columns. Test the first requirement by $v$ and all others by the independent entries of $B$. Since $`B=LC`$, the resulting raw direction is $`XC^\top`$.

For each fixed $S$, every ordered independent frame occurs exactly once in the preimage of that row space. Consequently one can use the **same** stream which keeps all frames of that rank, averaging directions over $S$ with equal weights. Rank probabilities stay inside the stream, even when some ranks never occur at a particular width. Each $T$ has $`2^{k-1}`$ odd subsets and $k$ possible ranks. The alternating sign has entered the label. The sum of positive weights is
```math
 \sum_{T\ne\varnothing}|T|=M2^{M-1}.
```
For force probability $p$ the weighted correlation is at least $`pc`$. Thus some nonzero direction, decoding at the first block, has coefficient at least
```math
 \frac{pc}{M2^{M-1}}\ge\frac{3c}{32q K2^{K-1}}
```
using [the earlier force bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). No witness or frequency is used by the sampler.

## A direct calculation for a fixed observation

[The independent checker](../experiments/testing_the_pooled_coefficients_on_visible_rows.py) computes the linear functional of each reply by subspace inversion. It uses the lexicographically first normalized basis, independently of the sampler. Sum first over $v$. This tests $`Ax_*=a`$. For the original raw direction put $`R=AY+aw^\top`$ of rank $t$. For $`r\le m`$ the remaining frame sum is
```math
 \sum_{L:\ \mathrm{rank}(L)=r}(-1)^{\langle L,R\rangle}\space
 =\sum_{j=t}^r {r-t\brack j-t}_2\space
 (-1)^j2^{j(j-1)/2}2^{m(r-j)} .
```
The brackets count binary subspaces. The sum over all maps whose kernel contains a specified subspace of dimension $j$ is nonzero precisely when the row space of $R$ is inside it. There are $`2^{m(r-j)}`$ such matrices before imposing exact rank. The inversion weights sum to zero on every nonzero kernel by expanding $`\prod_{i=0}^{h-1}(1-2^i z)`$ at $`z=1`$ for kernel dimension $h$. The same sum vanishes at impossible rank. Multiply by the number of row spaces of rank $r$ in $`k-1`$ coordinates and divide by $`2^{m(k-1)}`$ for the stream's actual coefficient multiplier. Include the fixed mask and label signs.

This count is also a special case of the rank-metric enumeration in [Ravagnani v3, Theorem 65](https://arxiv.org/pdf/1410.1333v3#page=19) for positive $t$. Reduce $R$ by changes of basis and transpose. Twice the number of full-rank matrices with zero partial trace minus the total count gives the sign sum. We keep $`t=0`$ as well. That comparison deals only with a single matrix character.

For the even plane $`W=\{0,3,5,6\}`$ the $`208`$ keys include $`54`$ with a zero raw column. The shift gives $`170`$ keys with $`18`$ strict drops in raw rank. In particular $`k=4,r=1,w=1,x_*=3`$ can take $`Y=(3)`$ to zero. The checker compares all sixteen patterns of the four tag signs, both polarities, six row lists at each width zero through seven and an answer depending on the inactive rows too. Agreement holds in all $`1536`$ cases. Summing instead of averaging across spaces fails in $`664`$.

On **this plane** every triple's simultaneous survival is equivalent to survival of all four. Move each negative fourth-order weight $`1/8`$ to one triple containing its odd subset, subtracting it from $`1/4`$. The resulting coefficients stay positive, with total rank charge
```math
 4+2\cdot6+3(4-1)=25.
```
The resulting $`68`$ keys reproduce the same observation tests. Outside this plane the claim uses the original upper bound.

[The signed run](../experiments/reusing_a_passive_batch_at_both_signs_of_the_hash.py) uses the actual conversion at `0900bab2a`. Through width two it compares every predicted character with the average over selector tapes, including zero means at rank misses. It checks $`1248`$ columns, $`6592`$ right-side pairs and $`50368`$ paired character evaluations. Through width seven a separate test takes $`512`$ accepted selector tapes and $`768`$ replacements. On $`271`$ names with $`903`$ base rows, eight of $`64`$ actual marked-word trials pass and the corresponding $`64`$ negative trials fail.

## The likelihood ratio charge

Grant [Feldman, Gopalan, Khot and Ponnuswami, SIAM version, Lemmas 1 and 2](https://cs.nyu.edu/~khot/papers/hs-parity-monomial_SIAM.pdf#page=10) **after** uniform inputs are available. Their proof of Theorem 8 uses a one-sample distance before summing errors. Keeping the unused Fourier energy relative to the target sign variance gives a smaller projection here.

Let $`f(x)`$ now be the conditional mean sign for one stream. Fix the useful direction $`s\ne0`$ and its coefficient $`a=\widehat f(s)\gt0`$ for analysis. Choose a matrix $P$ with independent uniform binary rows, with row count $`l=\lceil\log_2(64H)\rceil`$, once per trial. On each example add $`P^\top y`$ to the input and the parity of $y$ to the label for fresh uniform $y$. This preserves uniformity. The new mean $`f_P`$ keeps just the frequencies $t$ with $`Pt={\bf1}`$, by character orthogonality.

The event $`Ps={\bf1}`$ has probability $`2^{-l}`$. Given it, each other nonzero frequency survives with probability $`2^{-l}`$, while the constant is removed. Parseval and $`|f|\le1`$ give
```math
 \mathbb E_P\left[\|f_P-a\chi_s\|_2^2\mid Ps={\bf1}\right]\space
 \le 2^{-l}(1-a^2).
```
Call a matrix good if it preserves $s$ and this residual square is at most $`2^{1-l}(1-a^2)`$. Its probability is at least $`2^{-l-1}`$. If $`a=1`$, the original sign already equals $`\chi_s`$ almost surely. Every preserving projection is exact.

For $`a\lt1`$ let $Q$ be the ideal uniform input and parity with independent classification errors of sign mean $a$. Let $R$ be the one-example law at a good projection. For fixed input the second moment of the likelihood ratio under the ideal conditional sign probabilities is
```math
 \sum_{b=\pm1}\space
 \frac{((1+b f_P(x))/2)^2}{(1+b a\chi_s(x))/2}\space
 =1+\frac{(f_P(x)-a\chi_s(x))^2}{1-a^2}.
```
Averaging, the one-example chi-square divergence is at most $`2^{1-l}`$. At fixed projection the $H$ examples inside this call are independent. The second moment multiplies, hence by Cauchy–Schwarz
```math
 \mathrm{TV}(R^{\otimes H},Q^{\otimes H})\space
 \le \tfrac12\sqrt{(1+2^{1-l})^H-1}\space
 \le\tfrac12\sqrt{\exp(1/32)-1}\lt1/8.
```
[Lean](../lean/OneBatchForPassiveParity.lean) checks the two-sign identity, product moment and cancellation of the unused energy. The signed checker enumerates $`80`$ preserving projections on five conditional laws including $`16`$ noiseless cases. For the others it evaluates the two-sample moment directly.

## Why reuse is legitimate

Run a capped learner that succeeds with probability at least $`2/3`$ on every promised independent-noise law with sign mean at least the useful threshold. Fix one batch of $H$ original classical observations for all trials. Preselect $`4\cdot 2^l`$ independent projections per stream independently of that batch. Use independent conversion randomness within each trial and independent learner runs. Use a fixed order and no information from previous learners. It suffices to run everything and keep any verified solution.

On the useful stream the chance of at least one good matrix is at least $`1-e^{-2}`$. For the proof only, select the **first good matrix** in that stream. This index is a function of the true population law, the chosen analytical direction and the matrix list. It uses no observation, reply, conversion tape or learner output. Conditional on that list, its input batch has the original independent law. Therefore that call alone gives success probability at least $`2/3-1/8`$ whenever the list has a good matrix. No independence between outcomes of different calls is used. The product of these two lower bounds is a positive constant. Three independent batches suffice for success above $`2/3`$.

For $S$ streams the costs are $`O(H)`$ original observations, $`O(SH)`$ learner calls and at most $`O(SH^2)`$ processed example records. Charge each matrix, conversion and fresh coin, each learner clock including failures and all verification. One matrix has $l$ rows of length at most $`D+(K-1)n`$ in the pooled construction. Decode the first block and check the actual source clauses on any candidate. A negative source admits none. Printing the layouts costs the original $`8\binom N3`$ slots per full trial on $N$ body names. Quantum processing of classical records does not change the input distance. No coherent oracle or second answer is used.

For the [separate restricted forward reduction](turning-a-noisy-parity-direction-into-one-passive-answer.md#realizing-the-average-without-the-hidden-basis) at `1c81a2c07` grant the true-overlap cutoff. Use each width and rank with both trial signs, at most $`q(q+1)`$ streams. Width probability at least $`1/(2q)`$ and full-frame probability at least $`1/4`$ multiply its reply coefficient $`\alpha/(2B)`$ to give $`\alpha/(16qB)`$, with $`\alpha=3c/(32q)`$ and $`B=2^K`$. Wrong widths and rank misses give fresh fair pairs. Apply the same batch argument at that threshold, retaining the verified-word task and the public formula. This gives $`O(q^2H)`$ calls and $`O(H)`$ original observations there too.

The reduction remains conditional on an external learner. The logarithmic witness cap controls the inverse coefficient in the original guarantee. This does not establish a passive reply supplier, a general noiseless reduction, or a complexity class conclusion.
