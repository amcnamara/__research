# Tiny shifts on the planted public activation rows

**Even on promised forced choices**, a common linear feasibility test that activates zero faces needs exponential size in the square root of the number of names if it keeps the total false loss above the corresponding exponentially small threshold. Here the false loss is measured on the [normalized activation coordinates](decision-faces-for-the-public-clause-activations.md). The test may choose a smaller gap. Arbitrary Boolean processing of the right sides and unrestricted witness finding remain open.

The main estimate is a nonnegative rank lower bound. An adaptive exposure argument controls a common planting for all the column factors. Only cuts of the residual graph can contribute to the separating functional. Preserving that fact at *every* partial assignment is what gives the square root scale.

## Statement and public input

Use a connected cubic bipartite graph, with edge expansion at least $`1/16`$. Subdivide one edge. Call the resulting graph $G$, its edge count $m$ and its vertex count $v$. Its new vertex is called the root. There are no bridges. In the cubic graph a cut of size one would give a shore imbalance of one between multiples of three. Subdivision preserves bridgelessness. The smaller of the two sides of any cut loses at most one vertex in going back to the cubic graph, counting the smaller side again. Its boundary cannot increase on suppressing the new vertex. Thus $G$ has edge expansion at least $`h=1/32`$, using bridgelessness also on singletons.

Such sizes occur within a constant factor of every sufficiently large size. [Marcus, Spielman and Srivastava, Theorem 5.5](https://arxiv.org/pdf/1304.4132#page=9) supplies bipartite Ramanujan graphs by successive two-lifts from the complete bipartite graph on three plus three vertices. Their cubic edge expansion is at least $`(3-2\sqrt 2)/2`$ by applying the Laplacian to a centered set indicator. Existence suffices below.

Fix one public trial bit. Plant the $m$ edge variables by **all injections** $\phi$ into $N$ free names. Require even parity at each ordinary vertex and odd parity at the root. At the root include the trial bit as a third variable with the right side chosen to impose this odd request on the fixed trial. Use four proper signed clauses per predicate, losing exactly one for a failed predicate. The scopes are distinct. The opposite trial admits all edge bits zero. The fixed trial is impossible because summing the edge equations cancels every edge and leaves odd charge. Each row is therefore one false arm of an actually forced choice.

Write $`H_{\phi,x}`$ for the count of violations when $`x\in\{-1,1\}^N`$, with minus representing bit one. With $J$ the all-ones matrix, the bound is

```math
\begin{aligned}
 &m\ge 2^{19},\qquad z\ge 1,\qquad L=mz,\qquad N\ge m^2\,2^{2^{25}z},\\[0pt]
 &2^{-6L}\le\epsilon\le1
 \quad\Longrightarrow\quad
 \mathrm{rank}_+(H-\epsilon J)\gt2^L .
\end{aligned}\qquad (1)
```

Take $z$ integral. The constants make the argument easy to check and give no useful finite size threshold. At $`z=1`$ one may take $`m=\Theta(\sqrt N)`$ for every sufficiently large $N$. At $`m=N^{a+o(1)}`$ for fixed $`0\lt a\lt1/2`$, take $`z=\Theta(\log N)`$. This gives rank $`N^{\Omega(m)}`$ for shifts as small as $`N^{-\Omega(m)}`$ with the constants as in (1).

At the public entrance supply just the [fixed pair and offsets](one-uniform-pair-for-all-clause-activations.md), or the activation vector with the public query. The bridge to (1) only needs the following decisions.

* For each $x$, activate **all** proper clauses satisfied by the full word consisting of the fixed trial and $x$. This forces that particular word since every alternative differs on a triple. The trial must be accepted.
* For each planted row the trial must be rejected. The sibling is satisfiable as above.

Hence the entire [normalization and Farkas argument](decision-faces-for-the-public-clause-activations.md#the-input-and-the-real-comparison) still works on these columns and rows even if both-flexible and both-empty cases receive arbitrary replies. In a common body with $s$ inequalities and $`b=8\binom{N+1}{3}`$ slots, if the normalized total loss on every planted row is at least $\epsilon$, then $`s+3b+1\gt2^L`$. No objective needs to be returned to the caller. The lower bound is conditional on the **guaranteed margin** of the representation. If integer standard-form data for the normalized system have basic determinants bounded by $`2^{6L}`$, the condition holds by minimizing the integer-coefficient total loss. General polynomial-bit systems can have larger determinants. The bound also holds if the body was selected nonuniformly from knowledge of the whole public pair before the activations. Selecting a different body after seeing the activations is outside the restriction.

## Prior bounds and the changed step

[Part, arXiv version 1, Proposition 4.4, Theorem 4.6 and Section 5 item 4](https://arxiv.org/pdf/2611.01055v1#page=50) identify the small-shift issue for planted rows. For satisfied fraction $`I_\phi(x)`$, the present entry is exactly $`v(1-\epsilon/v-I_\phi(x))`$. The same counting matrix sits in the valid-selector submatrix of the planted DNF of his Proposition 4.5 after fixing the trial. Its predicates are now ternary and one binary. The shift range in (1) goes beyond the inverse-polynomial scale of the sampling estimate in that proof.

One can also use binary addresses for Part's flattening. Take $N$ a power of two. Give each role a $`\log_2 N`$ bit selector. Use one term for each collision of two roles at a specified location. For each predicate, each ordered placement of its incident roles at distinct locations and each falsifying local word, use one term fixing those selectors and bits. This is a tautology of polynomially many terms since arity is at most three. On valid selector rows just one term fires per violated predicate. Thus the flattening of its number of true terms, shifted down by $\epsilon$, contains our matrix. At $`K=N+m\log_2 N`$ variables and $`m=\Theta(\sqrt N)`$ as in (1), it has rank $`2^{\Omega(\sqrt K)}`$ in the nonnegative sense down to a shift of $`2^{-\Omega(\sqrt K)}`$. This is a statement about the small-shift range. An algebraic monotone calculus proof may choose a still smaller shift.

Grant the relative low-frequency estimate of [Kothari, Meka and Raghavendra, version 4, Lemmas 4.2 and 4.3](https://arxiv.org/pdf/1610.02704v4#page=14). Their stronger-than-needed remainder is important. Even without the proof below, their approximate conjunction lemma yields a related small-shift argument with a large alphabet. To see the comparison, allocate a separate table of $`2^w`$ ambient bits per edge. The row chooses a position in each table. Restrict the columns of each table to the truth tables of their inner-product gadget as one input varies. The resulting submatrix is exactly their pattern matrix. Normalize the count minus shift by its mean, $`v/2-\epsilon`$. Their Lemma 2.3 at $`w=C\log_2 m`$, rounded up with $C$ sufficiently large, gives a convex submixture of normalized conjunctions of width $d$ times decaying functions plus a remainder of mean at most $`2^{-wd/\alpha_1}`$, if rank is below $`2^{wd/(2\alpha_1)}`$. Take $d$ a sufficiently small fixed fraction of $m$. Under the functional below each conjunction times its decaying perturbation costs at worst $`2^{2m}(m 2^{-w/2})^{d}`$ on the high terms when $`2d\le D`$. This follows by summing the Fourier tail beyond $d$ and using the functional's norm. The low terms have nonnegative total by the relative estimate. The raw remainder costs at most $`2^m 2^{-wd/\alpha_1}`$. This already leaves room for shifts $`2^{-\Omega(wd)}`$ at the cost of the large table. Here and below a fixed enlargement of $C$ absorbs constant factors. We give a direct proof for a single ambient set, with the explicit smaller length in (1).

The [Kothari–Lin preprint, revision 4, Theorem 1.10](https://eccc.weizmann.ac.il/report/2026/355/revision/4/download/#page=4) concerns positive semidefinite rank under noise. For this odd instance smoothing with correlation $\rho$ gives the separating functional a positive cost of at least $`(1-\rho^2)/2`$ on the unshifted normalized violated fraction. Keeping it negative requires $`1-\rho^2\lt 2\epsilon/v`$, which also shrinks the factor $`\log(1/\rho)`$ in that theorem. Its fixed-gap consequence does not give (1). The present argument uses nonnegative factors.

## Local tests and conditioning

Use the Boolean cube with uniform background and characters $`\chi_T`$. Put $`D=\lfloor m/256\rfloor`$. After deleting at most $D$ edges there is a component with more than half the vertices. Otherwise summing expansion on the components gives $`hv\le2D`$, impossible since $`v\ge2m/3`$. On any such set of queried edges, take the marginal of a uniform solution with the odd defect moved to a vertex of the large component. This means flipping one vertex request so that the system is consistent. Moving the flip within that component by a path gives a bijection preserving every queried edge. Nested sets have nested large components, giving consistency. In a star query the central vertex is isolated, so the local law satisfies the request there. This is the [moving-charge construction](consistent-laws-on-three-visible-demand-blocks.md).

Let $\Lambda$ act on characters of degree at most $D$ by these moments and give it zero coefficients above $D$. It evaluates every nonnegative function depending on at most $D$ variables nonnegatively. It evaluates the planted count minus shift, divided by $v$, to $`-\epsilon/v`$. Its signed density has sup norm at most $`2^m`$, since all its moments have magnitude at most one. It vanishes on every noncut character. Indeed a noncut meets some cycle oddly, and flipping the cycle preserves the uniform solution law.

Expose edge set $B$ with answer $a$ and write $`C=2^{|B|}1_{x_B=a}`$. For a set $T$ disjoint from $B$ we use three facts.

1. Unless $T$ is a cut in the graph with $B$ removed, $`\Lambda(C\chi_T)=0`$. Each term of the cylinder expansion would have to complete $T$ to an original cut by adding edges of $B$.
2. For $`|B|+|T|\le D`$, positivity on the union gives $`|\Lambda(C\chi_T)|\le\Lambda(C)`$. In particular this part vanishes at zero mass.
3. In general use $`|\Lambda(C\chi_T)|\le2^m`$, since the cylinder has mean one. Higher terms can survive at zero mass.

Suppose the conditional density $q$ on the unexposed bits has mean one. Define $`R=2^{2^{14}z}`$. If $`|B|\le D/2`$ and

```math
 \sum_{\substack{T\ne\varnothing\\[0pt] T\ \mathrm{residual\ cut}}}
 R^{|T|}|\widehat q(T)|\le1 ,
 \qquad (2)
```

then $`\Lambda(Cq)\ge-2^m R^{-D/2}\ge-2^{-15L}`$. Indeed the constant term absorbs all low terms by fact 2. The high terms have total absolute coefficient at most $`R^{-D/2}`$. Here $`D/2\ge m/1024`$. The proof also applies to the density on the whole ambient set of unexposed bits followed by marginalization to the unexposed planted roles.

## Keep the residual cut count small

After exposing a cut, also prune the graph by the following deterministic rule. While a nonempty vertex set $U$ in the remaining graph of size at most $`v/2`$ has boundary at most one or smaller than $`h|U|/4`$, expose every remaining edge touching it and delete those vertices. Use a fixed order to settle ties. All tests have to work on **every** answer to the additional queries. Only edges exposed in the chosen cuts count towards the counter $u$.

At every node before $`u\ge l=\lfloor m/2^{18}\rfloor`$, the total exposed edge count is at most $`194u\le D/2`$. To see this, let $W$ be the union of deleted vertices, $r$ its size and $`d(W)`$ its original degree sum. The number of newly exposed edges in a deletion of $U$ is at most the original internal count plus its present boundary. The original boundary is at least two, so this costs at most $`d(U)/2+h|U|/4`$. On the other hand all original edges touching $W$ are exposed. Thus

```math
 \frac{d(W)+h\min(r,v-r)}2\le |B|
 \le u+\frac{d(W)}2+\frac{hr}4 .
```

While $`r\le v/2`$ this gives $`r\le4u/h=128u`$. At a first crossing we would have $`v/2\lt r\le v/2+4u/h`$, whence $`4u\ge hv/8`$, impossible at the stated cutoff. The claimed bound follows from $`d(W)\le3r`$.

In the pruned graph every nonempty cut of size $t$ has a smaller vertex side with at most $`128t`$ vertices and at most $`t/2`$ connected components. Count such sides by ordered lists of component sizes, one starting vertex per component, and a depth-first walk of a spanning tree starting there. There are at most $`2^{128t}`$ lists, $`m^{t/2}`$ choices of starts, and $`3^{256t}`$ walks given the starts and sizes. In particular the number of cut choices is at most

```math
 (2^{536}\sqrt m)^t .\qquad (3)
```

All quantities in (3) concern graph roles, before their ambient positions are assigned.

## One injection for all factors

Suppose the normalized matrix in (1), divided by $v$, has nonnegative rank at most $`2^L`$. Discard zero factors and write its rows as

```math
 \sum_i \lambda_i(\phi) q_i(x),\qquad
 \lambda_i(\phi)\ge0,\quad \mathbb E q_i=1,\quad
 q_i\ge0,\quad \sum_i\lambda_i(\phi)\le1 .
```

For factors with $`\|q_i\|_\infty\gt 2^{12L}`$ each coefficient is below $`2^{-12L}`$ because entries are at most one. Their total cost under $\Lambda$, after averaging away unused bits, is at most $`2^{L+m-12L}\le2^{-10L}`$. Keep all other densities fixed **before** choosing the injection.

For a retained density expose answers to the roles in $B$. Stop on events of probability below $`2^{-12L}`$ under this density. Otherwise the conditional density on the ambient complement has sup norm at most $`2^{24L}`$. At an ordinary node use as weight for a nonempty residual cut $T$

```math
 w(T)= R^{|T|}\left|\widehat q(\phi(T))\right|
```

where $q$ is this conditional density. Stop if the sum of weights is at most one. Otherwise choose a positive-weight cut, query it and perform the pruning above. Reaching $`u\ge l`$ counts as a failure before further pruning.

We bound the total weight of **all** paths reaching failure. Weight a path by the product of its successive weights. Expand at every potential node below the cutoff, even when the sum is already at most one. Give moves at rare events zero weight. This removes any dependence of the decision to expand on future images. If this total is below one then some choice at each heavy node works for all answers. Indeed if every positive-weight move had a failing answer with continuation cost at least one, the sum of the move weights alone would already exceed one. Apply backward induction, charging cost one to the first cutoff. The extra branches only increase the bound.

Fix a path prefix, its revealed images and answers. Use a uniform random injection. For any **specified next role set** of size $t$, its image is a uniform $t$-set of at least $`N-m`$ free positions. We have not conditioned on a chosen maximum, a failed stopping rule or any weight based on future images. By [Boolean hypercontractivity, the two-norm bound](https://arxiv.org/pdf/2105.10386#page=261), with $`\theta^2=t/(48L)`$,

```math
 \sum_{|S|=t}|\widehat q(S)|^2
 \le \theta^{-2t}\|q\|_{1+\theta^2}^{2}
 \le (48L/t)^t 2^t .
```

The last step uses mean one and the conditional cap. Dividing by $`\binom{N-|B|}{t}\ge (N/(2t))^t`$ and taking square roots gives a conditional mean absolute coefficient at most $`(18\sqrt{L/N})^t`$. By (3) the expected sum of weights over the next cuts of that size is at most

```math
 \left(2^{541}R\sqrt{mL/N}\right)^t
 \le 2^{-2^{23}zt} .
```

To justify multiplying these estimates, prescribe a composition of the final charge and a full string of answers in role order. Sum over every possible cut of the next specified size. Its weight only uses the images so far together with the images of this cut. Then reveal the extra pruning images, and use the uniform continuation estimate for the remaining composition. Induction bounds the expectation by the product. All paths are included since extra answers can be extended to full strings. This argument allows arbitrary dependence on earlier answers and previously revealed labels.

There are at most $`2^m`$ compositions of positive total at most $m$, and $`2^m`$ strings. Since $`l\ge m/2^{19}`$, the expected sum of cutoff weights over all retained factors is at most

```math
 2^{L+2m-2^{23}zl}\le2^{-8L}.
```

Consequently there is one injection where every retained density admits a successful tree. The trees can be different for the different factors.

Average away all other ambient variables. A marginal along a tree is the sum over leaves of the actual leaf probability times the normalized cylinder times its conditional density. This identity uses ordinary nonnegative probabilities, independently of the signed functional. Rare leaves have combined absolute contribution at most $`2^{2m-12L}\le2^{-10L}`$ per density since there are at most $`2^m`$ leaves. All other leaves together cost at most $`2^{-15L}`$ by (2). Weighting by the row coefficients and restoring the omitted factors gives a value at least $`-3\cdot 2^{-10L}`$. But the target value is $`-\epsilon/v\le-2^{-7L}`$, a contradiction. This proves (1).

### A version for other local laws

If no residual cut restriction is available, use all nonempty subsets, omit pruning and replace (3) by $`m^t`$. With $`N\ge m^3 2^{2^{25} z}`$ the same estimates apply to any degree-$D$ consistent local laws with perfect value, zero moments chosen above $D$, and between one and $m$ predicates whose simultaneous satisfaction is impossible. Each predicate is assumed to have at most $D$ inputs, to be Boolean and to contribute unit loss when false. The matrix is their total count of violations over all injections. If some shift exceeds the optimum loss the matrix is no longer nonnegative, so only the positive shifts at most one are used. This variant concerns an abstract planted matrix unless an input-preserving placement into the public slots is given.

## Controls and scope

[Cut and path program](../experiments/weighted_cut_paths_in_a_planted_tseitin_test.py) and [public comparison](../experiments/check_tiny_shifts_on_planted_public_activations.py), signed `a50c68117`.

* On the four-vertex complete graph, the normalized cylinder fixing the three incident bits at the odd vertex to zero has zero local mass. Multiplying by the parity of the two remaining incident edges at any other vertex gives value one at degree three. Taking the normalized cylinder times $`1-2^{-80}\chi_T`$ for one such pair $T$ gives $`-2^{-80}`$. Dropping the tail on a zero-mass leaf would be unsound.
* The density in the path test biases the first star. Its sign then selects one of two different pairs on the residual triangle. On all 5,040 injections at seven names the total cutoff charge is 24,576. At ten names the total drops to 61,440 on 151,200 injections with 1,296 failures. These are small artificial cutoffs testing the induction.
* All 8,192 charged subsets on a cube with one edge subdivided were closed. Of them 8,029 originally had a one-edge residual cut. None retained one. All 26,213 nonempty residual cuts on distinct closures passed the component checks.
* For the four-vertex graph with an edge subdivided, both marker signs gave 2,520 distinct forced rows in total. All 322,560 wrong counts agree with the public clauses. The true siblings have a zero edge word. All 256 full-word maximal masks pass the outer affine projections and are distinct. Use the [deterministic block theorem](one-uniform-pair-for-all-clause-activations.md) for the growing print. The finite checks are below the asymptotic constants and do not certify them.

[Lean](../lean/WeightedExposureOfACut.lean) at `1cdcb7684` verifies the choice of a successful move for every answer and of one common injection given the summed budget. The analytic estimate, graph pruning and transfer are mathematical. The signed archive passed with Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and axioms `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/check_tiny_shifts_on_planted_public_activations.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/WeightedExposureOfACut.lean)
```

The prior search covered planted CSPs, approximate conjunctions, nonnegative degree lifting and noisy pattern matrices. In the first minute the relative estimate in the Kothari–Meka–Raghavendra proof removed that part as a target. The supervisor selected the common planting, quantitative shift and actual public row comparison. About three active minutes went to sources. Priority beyond the comparisons above is open.

The tool is a lower bound with simultaneous control of rank and shift. For the main proof this rules out a range of promised activated-face tests, even with advice. A polynomial bit budget can still permit much smaller shifts. A general first-bit solver need not use these faces or a linear program at all.
