# How many adaptive edits can repair an independent XOR proposal?

On the connected Margulis XOR family with $n=s^2$ free vertex bits, a proposal may inspect the whole formula, draw a word independently across a balanced cut, inspect the whole draw and change up to $`\lfloor n/100\rfloor`$ of its vertex and edge-output bits. Even a mixture using $R$ such cuts has full physical importance second moment
```math
                    C(\pi,q)\ \ge\ \frac{2^{n/2^{42}}}{16R}.
```
The selector and spin completion is arbitrary. The repairs can be randomized, share all the sampled information and edit either side. Each initial product may have arbitrary dependence within each side. The target is the full positive ring law with the original fixed parameters. Polynomial $R$ gives superpolynomial cost in the indexed input length $`O(n\log n)`$. The proof uses a sharp edit threshold on the common bits decoded from a crossing matching. [Source, balanced cuts and physical compiler](sampler-counterexamples.md#globally-clause-dependent-proposals-with-a-small-interface)

## The independent-label problem

Let $U,V$ be independent random words in $`\{0,1\}^k`$ with arbitrary laws. An editor outputs $U',V'$ with $`d(U,U')+d(V,V')\le r`$ on every draw, where $d$ is Hamming distance. Write $Q$ for the resulting law, $D$ for the uniform diagonal $(Z,Z)$, and $`h=H(D,Q)=2^{-k/2}\sum_z\sqrt{Q(z,z)}`$. Put $`c=\sqrt2-1`$.

For every fixed $`\epsilon>0`$, $`r/k\le c-\epsilon`$ implies $`h\le2^{-\Omega_\epsilon(k)}`$. At $`r=\lceil ck\rceil`$ an explicit mixture of two edited products has $`C(D,Q)\le2(k+1)`$. Every fixed positive fractional slack above $c$ gives bounded cost. Thus $c$ is the limiting edit fraction for polynomial cost in this decoded problem. The matching argument below transfers a specific lower bound to the printed physical model.

**One bit.** For independent bits $A,B$ and any jointly coupled fair bit $Z$, the expected cost $`[A\ne Z]+[B\ne Z]`$ is at least $c$. Write $`a=\Pr(00)`$ and $`b=\Pr(11)`$. The mixed inputs cost one. Of the equal inputs, at least $`(a-1/2)_+`$ and $`(b-1/2)_+`$ must flip both bits. The minimum is therefore
```math
                 1-a-b+2(a-1/2)_++2(b-1/2)_+ .
```
Assign $Z$ first to retain the equal inputs, then distribute the mixed inputs to achieve fairness, flipping equal pairs only when their mass exceeds one half. Independence gives $`\sqrt a+\sqrt b\le1`$ by Cauchy–Schwarz. Suppose $`a\ge b`$ by relabeling. For $`a\le1/4`$ the cost is at least $1/2$. For $`1/4\le a\le1/2`$, $`a+b\le a+(1-\sqrt a)^2\le 2-\sqrt2`$ by monotonicity on that interval. For $`a>1/2`$ the cost is $`a-b\ge2\sqrt a-1\ge c`$. Equality occurs when each input has probability $`1-1/\sqrt2`$ of one and $`Z=A\lor B`$.

**A converse for correlated coordinates.** Assume $`h>0`$, use base-two entropies, and set $`d_0=-2\log_2 h`$. On the diagonal tilt the output to $`\widetilde P(Z=z)=2^{-k/2}\sqrt{Q(z,z)}/h`$. Retain the proposal's conditional distribution of the initial words and repair given this output. Under the tilted law,
```math
                  k-H(Z)\le d_0,\qquad I(U;V)\le d_0 .
```
Indeed the divergence of $`\widetilde P_Z`$ from the fair word plus the divergence of the full tilted experiment from the proposal experiment is exactly $`d_0`$. This follows by adding the two log likelihood ratios at each diagonal atom. Marginalizing the second divergence to $U,V$ bounds their mutual information since the original input law is a product. The tilted experiment always satisfies $`d(U,Z)+d(V,Z)\le r`$.

Fix $`\tau>0`$. If a coordinate pair has mutual information exceeding $`\tau`$ under the current conditional law, reveal both its bits and repeat. Choose the first eligible coordinate deterministically from the preceding transcript. For local coordinates $A=f(U)$ and $B=g(V)$ the chain rule gives
```math
 I(U;V)=I(A;B)+I(U;B\mid A)+I(A;V\mid B)+I(U;V\mid A,B).
```
Thus each reveal consumes at least $`\tau`$ of remaining mutual information in conditional expectation. A coordinate is queried at most once. The transcript $T$ has at most $`d_0/\tau`$ reveals in expectation and $`H(T)\le2d_0/\tau`$, since the tree records only two bits per reveal and its leaves are prefix-free. At each leaf every coordinate pair has mutual information at most $`\tau`$. Moreover
```math
 \sum_i \mathbb E_T[1-H(Z_i\mid T=t)]\le k-H(Z\mid T)\le d_0(1+2/\tau).
```
This conditioning argument is related to wringing arguments for multiple-access channels. The entropy charged here is that of the adaptive two-bit transcript under the diagonal tilt. [Kosut, *A Second-Order Converse Bound for the Multiple-Access Channel via Wringing Dependence*](https://par.nsf.gov/servlets/purl/10358329)

At a leaf and a coordinate, couple the input pair to an independent pair with the same marginals, and couple the target bit to a fair bit. Maximal coupling changes the pair and the target with probabilities equal to their respective total variation distances. Both couplings can be drawn conditionally on the original triple. Each change costs at most two units. Applying the one-bit result to the new triple, then Pinsker's inequality and Cauchy–Schwarz over the coordinates and leaves, gives the explicit bound
```math
 \frac rk\ \ge\ c-\sqrt{2\ln(2)\,\tau}
       -\sqrt{2\ln(2)\,(1+2/\tau)d_0/k}.
```
First taking $`\tau`$ a small fixed multiple of $`\epsilon^2`$ gives $`d_0=\Omega_\epsilon(k)`$ if $`r/k\le c-\epsilon`$. For explicit constants put $`\tau=2^{-15}`$. If $`d_0/k\le2^{-36}`$, the two errors sum to less than $`1/128+1/512<1/100`$. In particular $`r/k\le39/100`$ implies $`h^2\le2^{-k/2^{36}}`$.

**Attainment on the diagonal.** Start with independent coordinates on both sides, each bit one with probability $`p=1-1/\sqrt2`$. The coordinatewise OR is a uniform word. Set both sides to that word when the two input words disagree on at most $r$ bits. Otherwise output the input. Conditional on an OR word of weight $m$, the edit count is binomial with parameters $m$ and $2c$. Mix this procedure equally with its bitwise complement. For every diagonal word there is an orientation with $`m\le k/2`$. At $`r=\lceil ck\rceil`$, the budget includes a binomial mode, since $`\lfloor(m+1)2c\rfloor\le\lceil2cm\rceil`$. That mode has mass at least $1/(m+1)$. The mixture therefore dominates $`D/[2(k+1)]`$ pointwise on its support. For $`r\ge(c+\epsilon)k`$, Markov's inequality gives success at least $`\epsilon/(c+\epsilon)`$ in the chosen orientation. This construction edits the two decoded labels directly.

## Disjoint reads on the printed graph

For a component's vertex partition, the crossing multigraph is bipartite, has degree at most eight and has at least $`(8-5\sqrt2)2n/9`$ edges. Its edges split into eight matchings. One proof adds isolated vertices to balance the sides, fills deficits with edges until the graph is 8-regular, and successively removes perfect matchings using Hall's condition. Removing the added edges leaves a matching of original edges of size
```math
                     k\ge(8-5\sqrt2)n/36>n/39
```
in one of the eight classes. On every matched edge, one side reads its vertex bit and the other reads the XOR of its own vertex and the edge output to recover the same bit on a clean word. The matched triples are disjoint, so a single printed edit changes at most one decoded bit on one side. Under the uniform clean source $`\mu`$ the $k$ decoded labels are independent fair bits and agree across the cut. Before repair the two label words are independent. Hidden details used by the editor induce an allowed randomized edit kernel on these labels after conditioning on their initial values.

If $`r\le n/100`$, each component therefore has affinity with $`\mu`$ at most $`2^{-k/(2\cdot2^{36})}`$ by local decoding and the converse. The cuts may vary because the bound applies before forming the mixture. Subadditivity of the square root charges a factor at most $`\sqrt R`$ in affinity. The physical source marginal dominates $`\alpha\mu`$ pointwise for $`\alpha\ge[4(1+2^{-95})^{276n}]^{-1}`$. Grouping the physical completions and applying Jensen gives $`C(\pi,q)\ge\alpha^2/H(\mu,Q_{\rm mix})^2`$. The exponent follows from $`1/(39\cdot2^{36})-1104\cdot2^{-95}>2^{-42}`$. [Clean physical weight and moment transfer](sampler-counterexamples.md#transferring-the-uniform-code-to-the-physical-ring)

There is also a direct control on actual source bits. At a fixed vertex cut, draw fair vertices, compute all internal outputs on their own side and guess all $b$ crossing outputs independently fairly. Conditional on the vertices, the number of wrong guesses is $`\mathrm{Bin}(b,1/2)`$. Correct them all when their number is at most $r$ and otherwise retain the draw. The resulting clean second moment is exactly $`2^b/\sum_{i=0}^{\min(b,r)}\binom bi`$. Both upper bounds concern clean targets. The full-ring lower bound above includes the physical completions.

Run the following from the repository root.

    python3 -B experiments/sparse_repair_xor_expander.py

Direct one-bit optimization agrees with the formula on 1,089 rational parameter pairs. Integer counts verify the OR construction through $k=7$. At $k=7,r=3$ its clean diagonal second moment is approximately $1.495239026$. All 1,536 balanced side-two allocations pass the disjoint-read and uniform-label checks, and all 420 balanced vertex cuts at side three pass the matching bound. At the four-edge side-two crossing the actual source repair has clean moments $16,16/5,16/11,16/15,1$ as the radius increases from zero to four. [Reproducer](../experiments/sparse_repair_xor_expander.py)
