# Linear coupling between recovered quadratic SAT factors

Working record for family 001, December 13 UTC. Input and restoration are those of the [signed boundary reader](hidden-quadratic-factors-in-a-shared-sat-sign.md). The new test applies when linear terms prevent its full direct decomposition. The [executable](../experiments/linear_couplings_of_hidden_quadratic_sat_factors.py) recovers polar factors and scores the original labeled clauses. [Finite checks](../experiments/check_linear_couplings_of_hidden_quadratic_sat_factors.py)

## Two directions at every cut

Take the primitive projections of the **polar alone** by omitting the covariance test with the full quadratic map. Retain the idempotence test. In the resulting direct sum coordinates write the residual on site $i$ as
```math
             f_i(x_i)+\sum_{j\ne i}K_{ij}x_j=0,\qquad f_i:V_i\to W_i.
```
Project the original map, including its constant, on the input supported at $i$ to obtain $`f_i`$. The remaining terms come from other sites. They are linear because different sites have zero cross polar, and the polar on $`V_j`$ lands entirely in $`W_j`$. Basis evaluations determine them. Thus even unknown input and equation mixing preserves the site data up to local bases and relabeling. Translation changes only the local linear and constant terms.

For a node with leaf set $S$, store a table with arguments
```math
 u\in\mathop{\mathrm{im}}\nolimits K[S,\bar S],\qquad
 v\in\mathop{\mathrm{im}}\nolimits K[\bar S,S].
```
These are incoming and outgoing **values**, in their ambient output coordinates with zeros on the opposite side. The entry counts assignments on $S$ satisfying its equations with incoming value $u$ and sending exactly $v$. The root count uses $(0,0)$.

At a leaf impose the outgoing linear equations and the shifted local quadratic target. The earlier affine reduction and quadratic Gauss sum cost at most $`2^{s_i}\mathop{\mathrm{poly}}\nolimits(L)`$ for $`s_i=\dim W_i`$, including prefix counts for unranking. No enumerative factor depending exponentially on the input dimension is required. At children $A,B$ with union $S$, fix parent input $u$ and child outputs $a,b$. Multiply the entries
```math
 T_A((u+b)|_A,a)\ T_B((u+a)|_B,b)
```
and add to $`T_S(u,(a+b)|_{\bar S})`$. The assignments of both children determine their outputs uniquely, including on feedback cycles. Each product enforces exactly the original internal equations. Storing the positive summands allows mixed-radix unranking with no rejection. Undo the coordinate change, radical restorations and private linear sections.

For $`w=\max_S(\mathop{\mathrm{rank}}\nolimits K[S,\bar S]+\mathop{\mathrm{rank}}\nolimits K[\bar S,S])`$ the bit cost of a count and one indexed original word is at most
```math
       \mathop{\mathrm{poly}}\nolimits(L)\left(2^{3w}+\sum_i2^{w+s_i}\right).
```
All table integers have at most one plus the number of input bits being counted in binary length. Restoration includes the old free multiplicities. Intermediate entries are exact, including zeros. Thus logarithmic $`w,\max s_i`$ suffice on a checked tree for the parent's finite $1/8$-additive sign estimate. General sign estimation is open.

The [normalized private-matrix argument](reading-private-fibers-across-low-rank-cuts.md#a-normalization-outside-the-boolean-cube) already acquires the two-way width. Its proof also applies to this rectangular $K$. In the input dual space take, per site, the span of all its coordinate vectors and its output rows of $K$. The intersection of the two sums at a cut is the direct sum of the opposite cross-row spaces because own-side entries can be canceled by the coordinate vectors. [Jeong–Kim–Oum, Theorem 1.1](https://arxiv.org/pdf/1711.01381#page=2) gives polynomial tree recognition at each fixed $w$. The earlier determinant routine counted isolated private words modulo two. Here local quadratic counts and the two directed messages give ordinary integer multiplicities. The implementation accepts and checks a binary tree or reads the following paths directly. It measures the returned width even on other inputs, without implementing the general recognition theorem or guaranteeing a logarithmic optimum there.

## Tests from mixed signed triples

The compiler gives the left block affine output copies of the input. The right one adds an invertibly mixed vector of the specified constraints on an invertible change of input coordinates. Auxiliary XOR and product wires are unique, and only the common labels and signed blocks reach the reader. Input and output bases, clause order and label order are mixed. Each witness is evaluated on every clause. With $n$ constant-size sites, the construction uses $O(n^2)$ sites and clauses.

* **Scalar controls.** The uncoupled pair has nine zeros. The coupled pair $(ab,cd+a)$ has seven. The path $`a_i b_i=a_{i-1}`$, with initial predecessor zero, has $`2^{n+1}-1`$ solutions by conditioning on the first one in the $a$ string. A separate control sends the global XOR of the $`a_i`$ to all but the first output. Guessing that bit and checking the total directly already gives the count.
* **Dense staircase.** Set $`a_i b_i=\sum_{j\lt i} a_j+\sum_{j>i} b_j+\sigma_i`$. For $`n\ge2`$ the off-diagonal map has rank $n$, since all proper suffix and prefix sums of a row dependence vanish. The site graph is complete and the earlier full quadratic projection test has a single factor. Each polar pair is indecomposable, and every nonzero inter-site map forces its ends to stay together. At an alternating cut the map from odd to even sites has rank $`\lfloor n/2\rfloor`$ by the triangular submatrix on earlier odd $`a`$'s. The reverse map has at least that rank by later even $`b`$'s. These cross terms survive arbitrary local diagonal corrections, excluding a summary in which all cross terms factor through a single low-dimensional linear aggregate.
* To find a good order, each interior source has one outgoing form to all earlier sites and a different form to all later sites. Output dimension one makes these comparisons invariant. An endpoint sends only one form. From a chosen endpoint, the multiplicity of the matching form at each other source gives its position, up to reversal. Prefix cuts have width two, singletons at most three. With at most three sites the ordinary path or cycle walk suffices. At $n=18$ the two targets on 4,404 triples gave 6,625,109 and 4,351,731 words. A separate transfer checked the counts using prefix XOR of $a$ and suffix XOR of $b$.
* All two-input scalar sites with arbitrary linear coupling already admit a witness by the [Schur choice](quadratic-pair-dichotomy.md#odd-fibers-and-deterministic-construction-on-the-nonzero-side). In recovered pair bases the system on $b$ has matrix $`H+\mathop{\mathrm{diag}}\nolimits(a)`$. Exactly one choice of each successive $`a_i`$ keeps its leading block invertible by cofactor expansion. The signed reader verified that word before building count tables. The additional dense guarantee concerns counts and unranking.
* **Global obstruction.** On a cycle set $`a_i c_i=1`$ and impose $`a_i b_i=b_i c_i=b_{i-1}+\sigma_i`$. All leaves have two states, but global consistency requires even total sign. The measured width is two. Nine sites gave two words or zero at a single target change on 2,992 clauses. The previous factor dimension was 27.

## Full-row coupling with a missing target

For $`n\ge2`$ each site receives a pair and sends a pair. The first $n-1$ sites require input $f(a,b,c)=(ab,(1+a)c)$ and send $(a,a+c)$. The last requires $`f(a,b,c)+(0,\delta)`$ and sends $(a+b+c,b)$ back to the first. The undirected support gives the cyclic order, up to reversal and rotation. Every proper prefix and singleton has width four. Each outgoing matrix has independent rows. Thus the aggregate off-diagonal rank equals the full $2n$ and a cut isolating alternating sites has a direction of rank at least $`2\lfloor n/2\rfloor`$. Each polar component is indecomposable because two nonzero radical-free alternating summands require at least four inputs. The connected coupling forces the earlier method to retain a single factor of dimension $2n$. The wedge of the two output forms vanishes. Unrestricted affine coupling of this same local map is [NP-complete](quadratic-pair-dichotomy.md#the-zero-side-has-a-one-block-obstruction).

In order $00,10,01,11$, enumerate the eight local assignments into input rows and output columns. The ordinary matrix has rows $(2,1,0,1),(0,1,0,1),(0,0,2,0),(0,0,0,0)$. Its positive power $k$ replaces each 2 by $2^k$ and both ones of the first row by $2^k-1$. Closing with the last matrix gives trace $`3\cdot 2^{n-1}`$ at $`\delta=0`$, zero at $`\delta=1`$. This includes every local multiplicity, including states with two preimages. The signed source changes one XOR target. The largest check used ten sites, 2,808 clauses and 1,536 versus zero witnesses. [Lean](../lean/CoupledQuadraticPairCycle.lean) derives the two traces from the Boolean gate definitions by induction on the matrix product. The correspondence to the signed clauses and width argument are separate.

The signed source `92df3419`, trace `78630609` and scalar comparator `5dbdec3e` were replayed at the latter revision. Run `python3 -Bu experiments/check_linear_couplings_of_hidden_quadratic_sat_factors.py`, `python3 -Bu experiments/check_centroid_factors_of_refactored_sat_joins.py` and Lean 4.19.0 `lean -t0 lean/CoupledQuadraticPairCycle.lean`. Direct evaluation on partial inputs matched all 2,340 nonempty entries and the empty entries on 375 cuts in 75 further random basis changes. All 675 roots were unranked. The three printed Lean dependencies are subsets of propext and Quot.sound.
