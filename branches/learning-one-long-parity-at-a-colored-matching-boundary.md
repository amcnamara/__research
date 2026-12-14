# Learning one long parity at a colored matching boundary

**Any requested parity can be counted exactly, yet finding the informative parity costs exponential queries.** On the same connected linear three-cycle family, one specified record of the written ordered program decides the marker law. The distinction is between access to counts across a fixed cut and access to its interior.

Write $m$ for the number of data bits and allow $s$ independent uniform classical observations of the right boundary conditional on the live guard. For $`m\ge10`$ and $`0\le s\le m-10`$, the following worst-case query bounds are tight up to absolute constants. They hold for finding the hidden sign with error at most $1/3$ or producing the original two-name law to total variation $1/4$.

| Access in addition to the observations and public information | Exact parity-count calls |
|---|---|
| Adaptive randomized | $`\Theta(2^{m-s})`$ |
| Coherent reversible | $`\Theta(2^{(m-s)/2})`$ |
| Full ordered program or the recovered labelled graph | Zero |

With no count calls, $m+4$ live observations suffice. The difference from the [lower-order marginal example](which-color-marginals-determine-the-prism-marker.md), 314e0be2, is that arbitrary support is now allowed. One long parity sufficed on that fixed pair. Here a reader must determine which parity to ask or find the sign without identifying it.

## What the cut reveals

Take $`k=\lceil m/2\rceil`$ for $`m\ge3`$. The private parameters are $`a\in A`$, the set of binary $m$-vectors of weight at least $k$, and $`d\in\{0,1\}`$. Put $`D=|A|\ge2^{m-1}`$. The right words projected to the guard and data have the following exact multiplicities.

```math
 (g,x)=(0,0)\quad\text{once},\qquad
 (g,x)=(1,x),\quad a\cdot x=d\quad\text{once each}.
```

All dot products in the constraints are binary. The left piece has one $(0,0)$ and two $(1,0)$ words. Its guard is marked. The two sides join precisely on equality of the exposed bit strings. Thus the counts at marker zero and one are respectively $(1,2)$ if $d=0$ and $(1,0)$ if $d=1$. Both signs have the same default, total number $`1+2^{m-1}`$ on the right and, even conditional on the guard, the same right marginal on any fewer than $k$ data bits. Any prescribed $`j\lt k`$ bits on the live arm have $`2^{m-j-1}`$ completions.

Give the reader the entire left side, the labelled cut with its individual incidences, the public templates and sizes, default words, and all these small marginals for free. Each query may name any subset of the crossing colors or even any subset of their separate right incidences. It obtains both parity counts, optionally split by the guard. In the coherent model use XOR into answer registers, also on superpositions. With the guard fixed, each right occupancy is a bit, its complement or zero. Consequently every live query reduces to a publicly computable sign times one integer
```math
 W(\alpha)=\sum_{a\cdot x=d}(-1)^{\alpha\cdot x}
 =2^{m-1}\bigl([\,\alpha=0\,]+(-1)^d[\,\alpha=a\,]\bigr).
```
This follows by multiplying each character by the indicator $`(1+(-1)^{a\cdot x+d})/2`$ and summing. Every $`\alpha`$ can be asked. The off-guard contribution is known. A count is recovered from the total and signed difference. Several query names can encode the same frequency, but any one query name has just one live frequency. This model gives neither the joint table of all $x$ nor a count after arbitrary pins of selected data bits.

## Realizing the words and labels

Use the [two splits and exposed slots](which-color-marginals-determine-the-prism-marker.md#exposing-a-port-without-losing-the-tag-multiplicity) with $m$ data rails. Keep the left unchanged. On the right, retain every dedicated row, every guard constraint and all $m-1$ XOR steps. At an input absent from the support, substitute the fixed true name $T$ for the complement of that data bit **only at its input to the XOR chain**. The original variable still ranges freely on the live arm.

Explicitly, $E$ means an exact-one constraint. Start with $`E(\bar s,s,F)`$ for $`s=g,x_1,\ldots,x_m`$, then $E(T,F,F)$ and $`E(\bar g,x_i,r_i)`$ for every data bit. The latter forces zero when the guard is off. For each XOR step use fresh $u,v,w$ with
```math
 E(\bar b,u,v),\qquad E(\bar c,v,w),\qquad E(\overline{b+c},u,w).
```
At most one helper is true. Their four legal patterns give the four input pairs and unique outputs. Use the complement of zero, $T$, in every suppressed input slot, and use $T$ or $`\bar g`$ as the final output complement according as $d=0$ or $1$. The default true names stay in first slots throughout. Neither total row count nor the order of guard and data rails changes. In particular no list of participating input positions is exposed.

Duplicate the right list, split by occurrences, order the rows by the three classes with default entries first, then split by class. Only the first slot of certain inner rows has changed its name. The old spacing argument still applies. For the first split each occurrence cycle covers both copies, and only $F$ is repeated within one row, with its slots separated in occurrence order. In the second split each cycle visits three different classes. The omitted third checks are at slots $9i+1$ for the dedicated rows $`i=0,\ldots,m`$. Their cycles each contain just one exposed slot and meet each block in at most one slot over all these cycles. The [private odd-color argument](../lean/PrismColorMarginals.lean) recovers those checks. Thus every root assignment has exactly one extension to each piece. At each exposure the right triple has occupancies $(s,1-s,0)$, split across the two crossing colors. The actual labels are fixed too. The successor from each exposed first-class slot goes into a second-class row determined by the old pure indicator, independent of how third-class rows are permuted. The two local tag labels depend only on the slot. The switched contact pairs enforce equality of the left and right bits.

The two occurrence lists have $2m+3$ and $5m-1$ rows before duplication. The resulting quotient has $L=162(7m+2)$ labelled edges and $2(m+1)$ crossing colors. The last split produces $L$ blocks in prescribed three-cycle order with source number four marked. Every piece is connected. The original rows are linked through $F$, the guard and the XOR chain, and the left has the fixed guard and test rows. Within a split, the first two classes connect all positions of a block. Successor links between blocks follow the occurrence cycles, preserving connectedness. Removing each exposed color deletes only one link on its three-cycle. The remaining path keeps its endpoints connected. Crossing colors link the sides, and the final split preserves connectedness again. Linearity and equal lift counts follow from the same construction as the preceding test.

## Why classical samples change the exponent

The search comparison uses [Bennett, Bernstein, Brassard and Vazirani](https://arxiv.org/abs/quant-ph/9701001) and [Grover](https://arxiv.org/abs/quant-ph/9605043). [Kearns, Theorem 5](https://homepages.math.uic.edu/~lreyzin/papers/kearns98.pdf#page=17) gives the statistical-query parity lower bound with tolerance. Here replies have zero tolerance, the query family is restricted, and the output can be just one bit. We must price the side information carried by actual sample values.

Give all $s$ independent live data rows $X$ at the start. This covers interleaving up to that many classical samples and keeping arbitrary work. For each sign separately take the support uniform in $A$. Relative to independent fair bits $U$ for the whole $s$ by $m$ array, its likelihood is
```math
 L_d(X)=\frac{2^s}{D}\sum_{a\in A}[Xa=d{\bf1}].
```
Each summand before averaging, $`2^s[Xa=d{\bf1}]`$, has mean one and second moment $2^s$. Distinct nonzero binary supports give independent forms under $U$, so the pair cross moments are one. Hence
```math
 \mathbb E_U(L_d-1)^2=(2^s-1)/D .
```
By Cauchy–Schwarz and the triangle inequality the two sample laws have total variation at most $`\sqrt{(2^s-1)/D}`$.

Now erase only the exceptional answer at $`\alpha=a`$ in a reference oracle. For each fixed sample array and each call of the reference algorithm let $`w_a(X)`$ be the probability of a query name with frequency $a$. For coherent calls it is the squared norm in that subspace, including all auxiliary registers. Since these spaces are disjoint, the sum over $a$ is at most one. Under the **actual joint draw** of support and samples,
```math
 \mathbb E_{a,X\mid d}w_a(X)
 =\frac{2^s}{D}\mathbb E_U\sum_a[Xa=d{\bf1}]w_a(X)
 \le p,\qquad p=2^s/D .
```
This step allows choices to depend arbitrarily on the measured sample file. Treating the hidden support as uniform after fixing $X$ would generally be incorrect.

In a classical reference run the probability of ever hitting the exception is at most $qp$ for $q$ calls, by coupling the coins and applying the union bound. In a purified coherent computation replace calls one at a time, with the reference prefix first. The discrepancy from a single replacement is at most $`2\sqrt{w_a(X)}`$ in state norm. Later unitary gates preserve it. Averaging, using Cauchy–Schwarz, bounds total variation of any output from its reference version by $`2q\sqrt p`$. Calls controlled off can be left unchanged. Reversing a count call is the same call. Even coherent aliases of a frequency have already been charged together. By data processing on the reference runs the two real sign mixtures have output variation at most
```math
 \sqrt{(2^s-1)/D}
 +\begin{cases}
    2qp & \text{classical},\\[0pt]
    4q\sqrt p & \text{coherent}.
  \end{cases}
```
Sign decision requires at least $1/3$. The physical sample target below requires more than $1/7$. Since $`p\le1/512`$, either requirement yields the stated bounds. Giving the guard-conditioned draws also covers $s$ independent unconditioned boundary draws, since they can be generated with known chances of substituting the default. The samples consist of the cut values only. Giving a named internal matching or coherent preparation of an entire sample state would give a different oracle.

## Algorithms at the same cut

Use elimination on $`Xb={\bf1}`$. The sample rows are independent as vectors except with probability less than $`2^{s-m+1}`$ by exposing them in order. At step $j$ starting from zero, at most $2^j$ of the $`2^{m-1}`$ legal rows are in the previous span. On dependence the procedure may output zero. Otherwise the affine set has size $`M=2^{m-s}`$. Its candidates can be indexed by their free bits in polynomial time, including reversibly. Under sign one exactly one member has $`W(b)<0`$. Under sign zero none does. Thus an adaptive classical reader can scan $M$ candidates. Every probe uses an actual subset of right incidences.

For the coherent reader start uniform on the free coordinates. Query, kick a minus sign for negative answer, then unquery and undo the indexing. This uses two count calls per reflection about the marked complement. Reflect about the uniform superposition and repeat for $`\lfloor\sqrt M/2\rfloor`$ iterations. Check the returned address with one more query. For one marked item the success probability is
```math
 \sin^2\left((2\lfloor\sqrt M/2\rfloor+1)\arcsin(1/\sqrt M)\right).
```
For $`M\ge16`$ the angle lies between $3/4$ and $`5/\sqrt{15}<\pi/2`$, hence success exceeds $2/5$. The angle bounds use $`x\le\arcsin x\le x/\sqrt{1-x^2}`$. Eight independent attempts suffice for error below $1/32$ including rank failure in the stated range. With no marked item verification never accepts. Answer length, reflections and name construction cost polynomial work in $m$ per query. The bounds count the supplied oracle calls. No efficient implementation of such counts on general inputs is assumed.

Without any queries, test consistency of $`Xb={\bf1}`$ on $m+4$ observations. Sign one always passes. Under sign zero, $b=0,a$ cannot pass and each other candidate passes with probability $`2^{-(m+4)}`$. Union bounding gives error at most $1/16$. With unconditioned samples the guard can be used to discard defaults, with constant expected overhead and an exponentially small tail after a constant factor more trials. The lower bound already gives necessity of $m-O(1)$ samples for this direct decision at constant advantage.

For comparison, if a coherent uniform superposition of **just the live data words** with clean work were available, applying Hadamards would give $`(|0\rangle+(-1)^d|a\rangle)/\sqrt2`$. One measurement finds $a$ half the time. An independent measured live row then gives its sign. This calculation keeps the state preparation cost visible as an extra premise.

## The physical two-name law

By the [original lift](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#physical-weights-and-the-conditional-consequence), every completed matching has the same factor $`2^V3^{U+3}2^{29N-r}`$ for $V=9L$ sources, $U$ spare edges, $N$ free bundles and lane rank $r$. At the floor the XOR-one probabilities are $2/3$ and zero. Given the XOR, either of the two ordered name settings is fair. At the registered repetition $2N+31$ and $`0\lt w<2^{-7}`$ the mass outside the floor is at most $`2^N w^{2N+31}<2^{-217}`$. Thus even an algorithm with variation error $1/4$ on every input leaves separation at least $`2/3-1/2-2^{-216}>1/7`$ in the mean output XOR between signs.

Conversely a sign decision with error at most $1/16$ suffices. Use XOR zero if the estimated sign is one. Otherwise set XOR one on two of three equally probable trits. Use an independent fair bit as the first name and complete the second. Rejection from two bits supplies the fair trit in constant expected time. A cap of four tries and an arbitrary fallback adds at most $1/256$ to variation. This gives a worst-case clock to the requested accuracy. Only the two unobserved names are returned. Uniform sampling of internal matchings is a separate problem.

## The written-input escape

Use zero-based indices for this paragraph. Put $B=2(5m-1)$ for the duplicated right row count, $C=54(2m+3)$ for the number of left rows per class, and $L=162(7m+2)$ as above. Let $p(i)$ be the previous occurrence, in cyclic list order, of the true slot in right row $i$. All true slots have index zero within their source triple. The numbered quotient edge $3C+27i$ has third color
```math
 C+18B+9p(i).
```
To check this, the first split's true pure position of original row $i$ is in third row $3p(i)$. The first-class pure row has index $3i$. In the second split the occurrence in the third class sits first in row $6B+3p(i)$, hence at slot $18B+9p(i)$. It points to the first occurrence in row $3i$, slot $9i$, whose pure indicator has edge number $27i$ on that side. This third row is outside the exposed slots. Adding the left offsets gives the formula.

In particular $p(0)=B-1$ if and only if the sign is one. The first true slot is $`\bar g`$ and the last true slot is $`\bar g`$ or $T$ according to the final complement. One color read therefore gives $d$. To find all of $a$ as well, read the $B$ colors and form the cycles of $p$. Compare the first occurrence of each input complement with its XOR input position. The two slots are on the same cycle precisely when this data bit was retained.

This read also works in the [ordered three-cycle service](../experiments/linear_positive_triples_on_a_programmable_prism.py). The first right edge is default true and sits first in both its first and second class rows. Its occurrence at $3C$ therefore points to slot $q=L+3C$. For successor array $`\sigma`$ the third color is $`\lfloor(\sigma(q)-2L)/3\rfloor`$. One successor read suffices. In the actual [ordered prism links](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py), read link
```math
 2+27L+3q .
```
The first two links calibrate the shore. There are $V$ source links and $6V$ links for the first two classes. The required service uses source number $`3\sigma(q)`$ in zero-based order. The third occurrence uses its second source edge. Subtract the old ladder vertex count from the first endpoint and divide by twelve rounding down. This gives edge number $`4+6\sigma(q)`$. In the default layout the ladder vertex count is $`4\lceil(3+27L)/6\rceil`$. These are reads in the stated numbered arrays. A single unidentified physical pair in a shuffled measurement list has no such address guarantee.

For the calibrated unordered physical encoding, the [published receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) obtains $`\sigma`$ and the indexed triples in polynomial time, preserving even the ordered first occurrence used above. The class promise here includes this particular numbered layout. Thus the lower bound cannot be applied to the explicit SAT transfer. It charges a reader which has replaced a whole side by the given messages. This also differs from the [separate-proposal lower bound](separate-proposals-on-a-colored-matching-ring.md) for drawing a complete word. A lower bound against the written sampler would have to survive reading individual connections. This family fails that test.

## Replays

* [Constructor and readers](../experiments/hidden_walsh_query_on_the_colored_matched_prism.py) and [parity checker](../experiments/check_hidden_walsh_queries_at_prism_colors.py), ae0d45b6. Run with Python 3, Z3 4.15.4, NumPy and NetworkX. At $m=3$ all four allowed supports and both signs were tested. At $m=4$ the masks 5, 11 and 15 were tested on both signs. The independent row enumerator of the [earlier test](../experiments/check_high_order_marker_marginals_on_linear_prism_colors.py) checked private odd colors and endpoints directly to exhaustion, without separately verified UNSAT certificates. Across 94 right words and 282 joins, 28 lifts and inversions passed. Public snapshots agreed, including all edge triples incident to cut colors. The 688,128 counts test all right incidence parity masks unconditionally and for each guard value. The signed archive also passed the earlier checker at widths two through five.
* At $m=4$ the two sample moments were computed from all 8,738 signed sample-array cases with zero through three rows and all eleven eligible masks. Integer amplitudes give the correct sign probability in the full-rank branches. At $m=120$ and 110 fixed linearly independent rows per sign, the remaining 1,024 addresses took 1,024 and 991 classical reads. One simulated coherent attempt took 33 oracle calls, including verification. This is an oracle count for the simulated circuit. Its array-based checker explicitly evaluates all amplitudes. A separate direct-sample test used 8,192 outcomes.
* [Single-link checker](../experiments/check_one_numbered_prism_link_for_a_hidden_parity_sign.py), 6ff4dfa5. Both signs on the $m=2,3$ layouts use the actual lists of 93,314 and 134,138 prism links. Link 81,164 reads source 598,813 or 604,640. Link 116,156 reads 858,332 or 869,996. The partner, target and tap agree within each pair. The six equally weighted trit and bit choices give the predicted pair multiplicities. The earlier longer reader recovers the full support and sign using 98 edges or 196 successors on the 11,664-edge instance. These checks stop at the actual logical links. The unordering, physical lift and thermal comparison use the prior results.
* [HiddenColorParityQueries.lean](../lean/HiddenColorParityQueries.lean), bfb38645. Build `ShortParityBoundary.lean` and `FiniteAffineProjectionFourier.lean` first, then the new file with Lean 4.19 at `--trust=0 -DwarningAsError=true`. The signed build reports only `propext`, `Classical.choice` and `Quot.sound` for `mean`, `parityResponse` and `pairSample`. These prove the single-row normalization, exceptional frequency and diagonal and off-diagonal likelihood products for any sample count. Graph realization, the hybrid argument, search and time bounds are separate.
