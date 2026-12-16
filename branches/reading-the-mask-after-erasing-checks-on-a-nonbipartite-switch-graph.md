# Reading the mask after erasing checks on a nonbipartite switch graph

December 16, 2026. QBIAS, family 947. The [recorded movement bound](moving-the-public-word-while-checking-one-clause-at-a-time.md) allows perfect erasure to avoid the loss, even with local moves. Try orienting the [four-site reader](when-four-site-switches-carry-the-entire-forced-sign-problem.md) by the independent-set mixer on the graph **read from the print**. No tests need persist. No restriction on the distance of a move on the original sites is imposed.

* On actual repeated singleton tables, preparing the parity query by spectral processing of either standard mixer gives exponentially small conditional signed mean, even at unlimited times with arbitrary final decoding. This is a test of a **single mask phase** after this preparation. There need be no final word, and the phases being paired can come from two different partial choices.
* Add the ability to alternate a common occupation phase with the mixer. A uniform polynomial pulse construction gives a positive constant conditional mean on the very same inputs and on a connected extension. Its construction never computes the chosen records to set the pulses. A classical scan for six independent neighbors also suffices here.
* The missing operation on general FOUR is still open. In particular the first bound imposes no cost on a decoder that can use the mask unrestrictedly after the phase. The Fourier test below still identifies a necessary condition for such a decoder.

## The graph, the seed and the mask coordinates

Take the proper clause $`(1,2,3)`$ and the two supplied affine rows fixing the first two variables to zero. The [consistency graph](when-four-site-switches-carry-the-entire-forced-sign-problem.md#the-old-rows-determine-a-public-graph) has three two-entry tables, one seven-entry table and two pins. There are $`15`$ vertices, $`55`$ edges, and respectively
```math
 1,\ 15,\ 50,\ 68,\ 41,\ 11,\ 1
```
independent sets at sizes zero through six. Write $T$ for the unique largest one. Take $r$ copies on disjoint variables, with these rows on each copy. This is an actual old singleton at a possible old history. No claim that these particular rows are frequent on the old input is needed. The new print itself must be handled under **its full public law**.

Use the parent rings on this graph with $`M=15r`$ vertices and $`3M`$ rewards per vertex. Permute site names and clauses arbitrarily. Keep both constant satisfying words. The [public graph parser](moving-the-public-word-while-checking-one-clause-at-a-time.md#matching-upper-from-the-public-clauses) works on the rings too. Internal hubs have four-cycle links, external hubs have the additional diagonal, pair sites have forests, and private rewards have one edge. The long simple rings prevent repeated internal neighbors. Propagate the idle parities from the rewards. This reads the graph and the physical equalities for **any given** independent set. On the stated prints this computation uses no solution. Cap all loops and reject malformed parses on other inputs.

For each graph vertex choose one recovered port pair $`(a_i,b_i)`$. On a word of the print the bit $`x_{a_i}\oplus x_{b_i}`$ records that vertex's membership. In the actual mask $h$ use the directions putting ones at $`a_i,b_i`$ in the first power block $x$ of the [odd power-sum tag](one-witness-from-the-average-over-forced-histories.md#one-activated-input). The leading constant has index zero. Change coordinates to write
```math
 h=h_0+\sum_i s_i(e_{a_i}+e_{b_i}),\qquad (h_0)_{a_i}=0.
```
The $`s_i`$ are independent fair bits independent of the remaining data, including $`h_0`$, both width draws, every affine row, and the polarity $z$. Write $U$ for the union of the $r$ true sets $T$.

Except with conditional probability $`O(M2^{-M})`$, every survivor on a forced history is in the product for $U$. Indeed take the band of widths within $M$ of its dimension. The [parent calculation](when-four-site-switches-carry-the-entire-forced-sign-problem.md#forcing-exceptional-words-and-a-change-of-width) bounds scaled forced mass outside by $`60\cdot2^{-M}`$, and scaled probability of any outside-product survivor within by $`(2M+1)2^{-M}`$. The scale is the new width alphabet size and the total scaled forced mass is at least $`3/32`$. No cutoff on the number of inside survivors is needed. On the remaining histories, at fixed other data either every $s$ forces or none does. The forced sign is a fixed sign times $`(-1)^{s\cdot U}`$. This step would be false for arbitrary changes of a mask bit conditioned on forcing.

## A test that does not require a word at the output

At fixed other data purify the response before its final measurement over the shift $s$, treating any copies actually made as work. Take the Walsh expansion of the resulting unit vectors,
```math
 |\psi_s\rangle=\sum_I(-1)^{s\cdot I}|\psi_I^\wedge\rangle,
 \qquad p_I=\|\psi_I^\wedge\|^2,\qquad \sum_I p_I=1 .
```
The immutable classical input $s$ itself is external. Put any use of it by the measurement inside the computation, so the final signed observable $O$ is a fixed contraction. Controls and discarded work are allowed. Orthogonality, then Cauchy and weighted arithmetic-geometric mean, give
```math
 \left|\mathbb E_s(-1)^{s\cdot U}\langle\psi_s|O|\psi_s\rangle\right|
 \le \sum_I\sqrt{p_Ip_{I\oplus U}}
 \le \sum_I w(I)p_I,\qquad w(I)>0,\quad w(I)w(I\oplus U)\ge1 . \qquad (1)
```
The middle expression is the exact optimum over final observables if the occupied branches are mutually orthogonal. Pair their normalized vectors by a swap, with the absent partners contributing zero. Realizing this optimum may itself require the unknown $U$. With nonorthogonal branches (1) is just an upper bound. The test makes sense without any modal register in the actual reader.

For independent labels $`I,I\oplus U`$, both must be subsets of $U$. An outside vertex in $I$ would belong to both, and has a neighbor in $U$ by maximality. That neighbor belongs to one of the two labels. Thus it is insufficient to bound the probability on the top label alone. Also, a reader with unrestricted mask access can put mass on nonindependent labels.

## Two fixed mixers

The restricted preparation starts in the empty independent set on each copy, with arbitrary auxiliary work. On one copy take $A$ to be adjacency of the graph of independent sets joined by a single insertion or removal. Write $`H=\mathrm{diag}(A\mathbf{1})-A`$ for its Laplacian. Grant [Tsvelikhovskiy, Bach and Safro, preprint v1, Proposition III.7](https://arxiv.org/pdf/2609.18209v1#page=10) for these two choices, up to signs and scalar shifts. They are the flip-or-void and flip-or-stay mixers.

Select a fixed one of the two per copy. Allow operations before the query preserving the **joint distribution** of all the selected local eigenvalues. This includes arbitrarily many controlled uses of the sum, either time direction, functions of the joint spectrum, and work controlled on it. The reader receives no initial advice about the true set. All processing except the query may know everything but $s$. This distinction applies also if the input was copied or encoded before processing. Use one phase $`(-1)^{s\cdot I}`$ on the resulting mode register. Any common subsequent evolution or measurement is allowed, including the entire inverse preparation. All local computation, including tests of availability of a move, may be uncomputed.

Let $c$ be $`4095/4096`$ for $A$ and $`63/64`$ for $H$. Then the absolute conditional signed mean is at most
```math
 \prod_{j=1}^r c_j+O(M2^{-M}). \qquad (2)
```
The test allows unlimited computation in this model. It therefore also covers exact polynomial implementations. An implementation approximating the final state to norm error $`\epsilon`$ on every history adds at most $`2\epsilon`$. Precision chosen to preserve an intended inverse-polynomial gain must make this error smaller than that gain.

### Exact certificate

For one copy set $`b=400`$ for adjacency and $`b=50`$ for the Laplacian. On independent labels take the positive diagonal
```math
 w(I)=
 \begin{cases}
 (1+1/b)^{|I|-3},& I\subseteq T,\\[0pt]
 1/4096,& I\not\subseteq T .
 \end{cases}
```
Set $`w=4096`$ on nonindependent labels. Complementation by $T$ satisfies the hypothesis of (1) in all cases. For each copy there is a positive matrix $G$ on independent sets satisfying
```math
 G\ \succeq\ \mathrm{diag}(w),\qquad G_{\varnothing,\varnothing}=c .
```
It is a polynomial in the selected mixer. For the Laplacian use $`(78\mathrm{Id}-H)/64`$. For adjacency use
```math
 G=\frac{4095}{4096}\mathrm{Id}+
 \frac{f(A)-f(A)_{\varnothing,\varnothing}\mathrm{Id}}{100},
 \qquad
 f(x)=\frac1{10000}\sum_{j=1}^{46} c'_j T_{2j}(x/7).
```
Here $`T_i`$ denotes a Chebyshev polynomial of the first kind. The [certificate](../experiments/interfering_on_the_mask_of_the_public_four_site_product.py) specifies all $`46`$ integers in `COEFF`. Their search used a numerical optimization, with no optimization result taken on trust. Compute $`7^j T_j(A/7)`$ by the integer recursion with successive coefficients $`2A,-49`$. After clearing denominators, certify positivity on the entire $`187`$-dimensional space by positive scalar pivots. At a Schur step with remaining dimension $u$, round entries down to integers and subtract $u$ from every remaining diagonal. This is a matrix lower bound because the symmetric rounding error has operator norm at most $u$. The final positive pivot therefore certifies all earlier tests by induction.

Tensor the diagonal comparisons using positivity. The physical pre-query state has expected product of the $G$'s equal to $`\prod_j c_j`$ by joint spectral preservation. Its measured mode probabilities are exactly the Fourier weights for the one query. Apply (1), retaining the physical state until the diagonal comparison. Copying the mode index and then assuming spectral preservation of its dephased marginal would be unjustified. This proves (2).

A coherent control that skips the entire query on an orthogonal branch need not preserve the original Fourier weight at the empty label. Its cross terms in (1) can add at most $`2\sqrt{\prod_j c_j}`$, since they pair only with the top label, of probability at most $`\prod_j c_j`$. The conclusion remains exponential. Repeated uses of the shift need a new argument. For example, an operation that reads the individual $`s_i`$ directly is outside the one-query comparison.

### Scope of the comparison

Grant the character decomposition in [Zhandry, v1, Theorem 4.1](https://arxiv.org/pdf/1510.08352v1#page=10) for group oracle classification. There the optimal query state is free to depend on the chosen homomorphism. The two spectral preparations here have an actual initial state. [Godsil, v2, Lemma 5.1](https://arxiv.org/pdf/1011.0231v2#page=7) rules out perfect transfer between noncospectral vertices. Neither perfect transfer nor even substantial amplitude on a single vertex is required by a signed reply. An adiabatic minimum-gap comparison such as [Cain et al., v2](https://arxiv.org/pdf/2306.13123v2) also imposes a different restriction on the evolution. The numerical solver for the certificate and the proof about its use have separate roles.

## Orienting the same inputs without a starting sign

Allow a common occupation phase in alternation with $A$ or $H$. [Theorem V.5 and Remark V.6 of the same preprint](https://arxiv.org/pdf/2609.18209v1#page=17) already give finite-depth exact reachability from the empty set. Grant that result. It does not bound the depth or construct the parameters. Here is a uniform polynomial construction for the printed family, including a connected version. It uses no search for angles.

On independent sets of the whole recovered graph, $D$ is the number operator and $R$ inserts each feasible vertex with unit coefficient. Set $`L=R^*`$. Thus
```math
 A=R+L,\qquad [D,A]=R-L .
```
In this section use the whole-graph operators. For the Laplacian, $`-[D,[D,H]]=A`$. Consequently all the formal letters below are available in the complex Lie algebra generated by the two skew-Hermitian controls.

### A cancellation for every graph

For an independent $I$ let $`C(I)`$ be the vertices that can be inserted. Suppose every open neighborhood has independence number at most $k$, where $`k\ge2`$. Denote the open neighborhood of $v$ by $`N(v)`$. The repeated bracket $`\mathrm{ad}_R(X)=[R,X]`$ gives
```math
 B=-\frac{\mathrm{ad}_R^{k+1}(L)}{(k+1)!},
 \qquad
 B|I\rangle=
 \sum_{v\in C(I)}\,
 \sum_{\substack{S\subseteq N(v)\cap C(I)\\ |S|=k,\ S\ \mathrm{independent}}}
 |I\cup S\rangle . \qquad (3)
```
To check the coefficient of $`x^{k+1}`$ in $`\exp(xR)L\exp(-xR)`$, note that the factorials cancel all orders of inserting a specified set. If the removed $v$ was inserted in this operation, the endpoint is $`I\cup S`$ with $k$ additions. Any subset of $`S\setminus(N(v)\cup\{v\})`$ can be made before the removal besides $v$. Their alternating sum vanishes unless this difference is empty. An independent $S$ of size at least two then excludes $v$, so $`S\subseteq N(v)`$, with coefficient $`-1`$. If $v$ was originally present, use $`I\setminus\{v\}`$ as base and $`k+1`$ additions, possibly restoring $v$. The same cancellation would require all $`k+1`$ to be independent neighbors of $v$, impossible. This proves (3).

For one copy take $`k=6`$. There is only one independent six-set. A vertex adjacent to all six must be the clause record opposite to the old assignment in all three coordinates, since it must disagree with the three chosen unary records. That record passes the clause and conflicts also with both pins and the true clause record. Each other neighborhood therefore has independence number at most five. Equation (3) now gives $`B=|T\rangle\langle\varnothing|`$, since no additional vertex can be included with $T$.

For disjoint copies the brackets sum since different copies commute. In the connected version join successive copies by an edge between the two unary records setting the **first** old bit to one. This construction of test inputs uses known false records. No such labels are given to the reader. The graph still has exactly one maximum, since each copy supplies at most six vertices, and the old maximum survives. Each altered vertex formerly had neighborhood independence at most three. Its neighbors came from the opposite unary choice, the pin and the clause table. It gains at most two. All other neighborhoods can only lose independent sets among their old vertices. Thus exactly the same six-leaf choices survive.

On the subspace indexed by unions of whole true six-sets, $B$ inserts any one missing six-set and $`B^*`$ deletes any one present six-set. Indeed each corresponding center is insertible whenever its copy is empty on this subspace, and no other six-set is available. The subspace is invariant for both operators, including in the connected case. Hence
```math
 \exp\big((\pi/2)(B-B^*)\big)|\varnothing\rangle=|U\rangle .
```
This equality uses a simultaneous rotation on $r$ independent two-level systems. On the connected graph the separate one-vertex mixers need not preserve this subspace.

### Producing the pulse list

The skew part $`B-B^*`$ is a **fixed** real Lie polynomial in the two skew-Hermitian generators. Expand the complex polynomial given by (3) and the displayed identities. Each bracket word in the skew generators is skew-Hermitian, so subtraction of the adjoint takes twice the real part of each coefficient. In particular there is no assumption of a physical exponential of $R$ alone.

Use the [group commutator of Childs and Wiebe, v2, Lemma 1](https://arxiv.org/pdf/1211.4945v2#page=2). For clarity, a word of length $j$ has a fixed product with leading terms $`\mathrm{Id}+t^j W`$. For letters use their exponentials, and for brackets use the two products, then their inverses in the same order. Subtracting the two orders of multiplication establishes the leading term. For each fixed product all higher terms at $`t\le 1/(cM)`$ have summed norm $`O((cMt)^{j+1})`$, by bounding the exponential series with the sum of letter norms times the absolute pulse lengths. A sufficiently large fixed $c$ works since the letter norms are $`O(M)`$. For a coefficient $`\alpha`$ including the desired duration, take $`t=(|\alpha|/P)^{1/j}`$ with the inverse product for a negative coefficient. Concatenate these products and repeat $P$ times. With $`j_*`$ the largest fixed length, telescoping unitaries gives error at most
```math
 O\big((c'M)^{j_*+1} P^{-1/j_*}\big)
```
for sufficiently large $P$ so the series estimates apply. Here the $`O(P^{-2})`$ terms per step from taking the product instead of the exponential of the sum are bounded by a polynomial in $M$ times $`P^{-2}`$. Thus a sufficiently large fixed power of $`M/\epsilon`$ suffices for norm error $`\epsilon`$.

Occupations are single-site phases. Simulate adjacency by summing single flips controlled on all neighbors empty, and the Laplacian by adding local diagonals. Each term has bounded norm. The first-order product formula on a pulse of duration $t$ with $J$ subdivisions costs error $`O(M^2 t^2/J)`$ for subdivisions short enough, by the same exponential-series comparison. Compute the controls by a polynomial scan of the recovered graph, and uncompute. Allocate the desired inverse-polynomial error across pulses, arithmetic and elementary rotations, also in the controlled circuit. This gives a polynomial gate list and the reverse list. The exponent obtained this way is large and **depends on the bracket order**.

## Actual signed use and costs

Read the graph, run the rotation, and compute the signed chart on the resulting modes. For an inconsistent parse or invalid modes use a failure bit. On a valid chart solve the supplied affine rows on the switch coordinates, and verify the word against the original clauses and rows. This computation needs no mask. On verification, compute the sign with $`h_0,z`$, then apply the phase for $s$ on the occupied vertices. On failure use a fair sign. One may also apply the phase on failure, since a separate fair sign is still fair after multiplication. Make this a signed response by a controlled interference test against the identity. The unused arm can have empty modes for the phase. Undo the chart, work and mode preparation in the active arm. The two arms have the desired real overlap. A bit in the Hadamard basis reads it. This charges both arms and uses at most one query to the distinguished shifts. A final controlled sign and reversal of this **whole response** give the required clean entry.

At width one above the true product dimension the expected occupancy there is $`1/2`$, and the singleton probability is at least $`1/4`$ by the second factorial moment. Any exceptional survivor there has exponentially small probability. The width has mass at least $`1/(2Q)`$, with $Q$ the public width alphabet size. Total forced mass is at most $`18/Q`$. The ideal conditional mean is therefore at least $`1/144-o(1)`$. Other forced trials cannot reduce it, since the sign was verified or randomized. A sufficiently small inverse-polynomial synthesis error preserves a positive constant.

Count the [activation cost](one-witness-from-the-average-over-forced-histories.md#construction-cost) at the actual new length. Prepare both trial layouts with the same full public history and the two values of the queried bit. Include the $`Q-1`$ rows even when inactive, every tag bit, the polarity, and generation of the fixed matrix pair. Any unused layout copies depending on $s$ can be returned before the modal computation. The one-phase restriction concerns functional access during the preparation and response, not an exemption from paying for printing. For a nonpromised input pad all bounded procedures to the same polynomial clock, retaining failure and random records through inversion. A classical alternative examines every six-subset in every neighborhood. Taking the union of those that are independent gives the same active modes on this class.

## Evidence and remaining test

The [integer and mask check](../experiments/interfering_on_the_mask_of_the_public_four_site_product.py) at `1658d4a1d` reproduced from a clean archive of `14d097924` with Python 3 and `--tags`. The scrambled one-copy print has $`3085`$ sites and $`8180`$ signed rows. At widths $`1056,1055,1052`$ the idle chart missed all three draws and the bracket chart missed the first and hit the last two. On the first hit the full $`585729`$-bit tag passed all $`65536`$ shift and polarity comparisons. The integer bracket has one nonzero entry $`-5040`$. The connected three-copy print on $`25469`$ sites has exactly three six-leaf choices. These checks evaluate the intended operators and actual clauses, without expanding the much larger gate list or the fixed matrix pair.

At time $`0.76`$ the two fixed mixers give one-copy top probabilities $`0.006942`$ and $`0.002957`$ but paired envelopes $`0.193508`$ and $`0.221513`$ respectively. The numerical check attains the envelopes with a decoder given the pairs and also tests a contraction mixing other labels. The uniform upper uses the integer inequalities, independent of these floating point results. [Lean 4.19](../lean/MaskPairsOnSwitches.lean) at `14d097924` checks `score`, `paired`, `tiltedPair` and `tensor` at trust zero with the standard three axioms, given orthogonality and the indicated scalar bounds. The operator inequalities are checked by the separate integer program. The pulse and public-law arguments are handwritten. Priority is open.

For a general graph with a unique maximum of size $K$, order $`K+1`$ in (3) can already require a vertex adjacent to the entire maximum for a nonzero result. One could adjoin a universal vertex for $`K\ge2`$. The bounded-order cost argument would then still fail as $K$ grows. The next issue is whether partial insertion levels permit a polynomial implementation without such a vertex. Neither FOUR nor QBIAS is solved.
