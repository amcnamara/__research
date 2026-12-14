# A removable logarithmic-squared addition forces superpolynomial sampling cost

There is an explicit bounded-occurrence gap reduction from arbitrary SAT on which every YES output has the following property. Suppose the proposal begins with a smooth decomposable nonnegative probability circuit of $S$ gates. It may then inspect all its random output, the entire instance and private randomness, and change up to $n/100$ of the source bits. Here $`n=\lceil\log_2(M+2)\rceil^2`$ and $M$ is the number of clauses in the connected gap source before the addition. The full fixed-strength physical target $`\pi`$ and the completed proposal $q$ satisfy
```math
                  C(\pi,q)\ \ge\ \frac{2^{n/2^{42}}}{2S}.
```
Without edits the bound improves to $`2^{n/40}/(2S)`$. For polynomial $S$ the cost is superpolynomial in the printed input length. Mixtures may use the sum of their circuit sizes for $S$. The addition uses $O(n)$ clauses and preserves the old minimum number of violations exactly. All work needed to locate and remove these clauses is explicit in the reduction.

## The connected source and the sampler

Start from a perfect-completeness bounded-occurrence gap-3SAT reduction. Remove unused variables and handle constant-size exceptions directly. If necessary, connect its clause-incidence components in a chain by a four-clause XOR packet on representatives of each successive pair, with a fresh output. Four clauses implement one output-first XOR truth table. Choose one representative variable per component. Each representative gains at most eight occurrences. For every old word all connecting packets have one correct filling. The minimum number of failures is preserved, and at most $4(m-1)$ clauses are added to an $m$-clause input. This gives a connected bounded-occurrence source with a fixed gap.

Let $M$ now be its clause count. Use the loopless Margulis multigraph on $n=s^2$ fresh vertices, keeping parallel edges, with $`s=\lceil\log_2(M+2)\rceil`$. Print one four-clause XOR packet on each edge, and one more from a fixed old variable to a fixed new vertex. Each has its own output. Write $e$ for the number of packets, so $`e\le4n+1`$. Every assignment to the connected old source and new vertices has unique correct outputs. Every new constraint can thus be filled without changing the old loss, and the combined incidence graph is connected. The width and occurrence bounds are constant. The new clause count is $`M'=M+4e=M+O(\log^2 M)`$. A fixed gap for all lengths also follows from $`n\le9M`$, using $`\log_2(M+2)\le2\sqrt M`$ for $`M\ge1`$. Choose the physical compiler constants once for the resulting gap. Its fixed-size factors give indexed length $`O(M'\log M')`$. [Ordered XOR packet and original gap postcomposition](sampler-counterexamples.md#every-yes-output-of-an-explicit-gap-reduction)

The actual source sites measured below are the new vertices and the internal edge outputs. An arbitrary completion on all other sites is allowed. More generally the proof applies to any initial marginal on these sites that is a mixture of $S$ products across cuts balancing the new vertices. A smooth decomposable nonnegative circuit on the whole output has such a marginal, even for a cut structure selected from the input. Sum out unmeasured variables in their unary tables. In the remaining circuit count only new vertices, expand sums, and at each binary product follow the child with the larger count. At the first gate with count at most $2n/3$, the count is greater than $n/3$. The outside factors are on its complement by decomposability. Grouping by stopping gate gives at most $S$ nonnegative products. Equally scoped sums ensure their scopes are preserved. Conditioning the editor on the initial measured marginal gives a randomized edit kernel supported at the same radius, which can be applied to this mathematical mixture. [Weighted balanced-cut decomposition](sampler-counterexamples.md#which-globally-informed-samplers-this-covers) · [de Colnet and Mengel](https://proceedings.kr.org/2021/20/kr2021-0020-de-colnet-et-al.pdf)

## Activating only the selectors used by the new packets

In the fixed IS compiler let $U$ contain the selectors for the $n+e$ new source-variable pin clauses and the $4e$ new clause gates. Thus $`|U|\le n+5e`$. On YES the probability of an active majority is at least $31/32$. Conditional on that majority, all selectors in $U$ are active with probability at least
```math
          (1+\xi)^{-|U|},\qquad
          \xi=\frac{\zeta}{1-\Delta^2\zeta},\qquad
          \zeta=\lambda^{Jh-B}\rho^{2D_1}\le 2^{-95}.
```
Here $`\Delta\le8`$ is the selector degree, $h$ its expansion, and $B$ the maximum selector work load. The compiler has $`Jh-B\ge1`$, $`\lambda\le2^{-96}`$ and $`\rho^{2D_1}\le2`$. These parameters are independent of the old source size. [Physical phase mass and single-component comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

To prove the local bound, fix all nonselector Boolean bits and integrate the physical spins. From any active-majority word remove every connected minority component touching $U$, turning it active. Flipping one such component $C$ has preimage-to-image weight ratio at most $`\zeta^{|C|}`$ by the boundary energy and the bridge comparison. Every deletion stays in the active-majority phase and leaves the other minority components intact. Assign each removed component to its least site in $U$ for a fixed ordering. Recording the removed sets and the image reconstructs the original word. At one marked root the sum of weights of possible nonempty records is at most $`\sum_{j\ge1}\Delta^{2(j-1)}\zeta^j=\xi`$, by the depth-first walk bound on rooted connected sets. Dropping compatibility requirements on these records bounds the whole preimage weight by $`(1+\xi)^{|U|}`$ times the cleaned weight. The estimate is uniform in the fixed nonselector bits, so it persists after summing them. The number of untouched selectors never enters this factor.

## Conditional weights at a fixed exterior

Fix the selectors with active majority and $U$ active. Fix all Boolean data except the new vertices, the $e$ packet outputs and the $4e$ private clause gates. This allows any old source word, old gate failures, old selector defects, reward values and probe control. For each new vertex word there is exactly one clean filling of the new outputs and gates. All clean fillings have the same full physical weight $`W_*`$ at this exterior, since they set exactly the same body and probe controls. The old root in the attachment is already fixed. The new variable pin clauses are true for all new values.

If there are $V$ new body violations in another filling, exactly $aV$ private edge controls differ from a clean reference, where $a$ is the body repetition. Deleting the bridges incident on these controls bounds its weight by $`W_* u^V`$ with $`u=\lambda\rho^{2a}\le2^{-95}`$. At fixed parents, summing the four private gates and the output of a packet at penalty $u$ gives $(1+u)^5$. Three clauses have a true tail and give $1+u$ each. The remaining clause gives $1+u^2$ on the correct output and $2u$ on the wrong output. Outputs and gates are private to distinct packets, so the entire conditional weight is at most $`W_*2^n(1+u)^{5e}`$. The clean weight is $`W_*2^n`$. This comparison retains the same exterior on both sides, including any false controls adjacent to a new edge in the physical ring. [Local bridge comparison](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring) · [Packet identity](gate-packet-spin-proposals.md#the-clause-weights-and-a-connected-circuit-proposal)

Consequently the physical measured marginal dominates $`\alpha\mu`$ pointwise, for $`\mu`$ uniform on the new expanded XOR words and
```math
 \alpha\ge\frac{31}{32}(1+\xi)^{-|U|}(1+u)^{-5e}
        \ge\frac{31}{32}(1+2^{-94})^{-45n}.
```
Indeed $`\xi\le2^{-94}`$, $`|U|\le23n`$ and $`5e\le22n`$ for $`n\ge4`$. Conditional on the cleaned event the new vertex word is uniform at every exterior, so arbitrary exterior multiplicities preserve that same $`\mu`$.

For each product component a disjoint crossing matching recovers more than $n/39$ common bits under $`\mu`$. With at most $n/100$ adaptive edits, its squared affinity with $`\mu`$ is at most $`2^{-n/(39\cdot2^{36})}`$. Without edits it is at most $`2^{-n/39}`$. Mixing costs at most $S$ in squared affinity. The physical moment is at least $`\alpha^2/H(\mu,Q)^2`$ by marginalization and Jensen. Using $`\log_2(1+x)\le2x`$ and $`1/(39\cdot2^{36})-180\cdot2^{-94}>2^{-42}`$ proves the bounds. [Matched-bit repair theorem](sparse-repair-xor-expander.md)

The same proof works for any computable square $`n=\omega(\log M)`$ with $n=o(M)$ and polynomial construction time. At $`n=O(\log M)`$ the clean added law itself is a polynomial mixture of point masses. At every size it can be sampled exactly by drawing the new vertices fairly and computing the XOR outputs. In the isolated active law, independent output flips with probability $`2\lambda/(1+\lambda)^2`$ give the exact new conditional given any old word, by the same packet row sums. This identifies a removable source of variance on a complete gap image while preserving the original decision problem.

On this same padded reduction, supplying an arbitrary old word now permits an exact draw of the full physical conditional and deterministic relative evaluation of the old word's unnormalized mass at every original strength and private-edge order. [Clamped completion](completing-the-padded-physical-ring-from-its-old-sat-word.md)

## Finite checks

    python3 -B experiments/local_clean_xor_padding.py
    python3 -B experiments/sparse_repair_xor_expander.py

On a six-site selector cycle with equality multiplicity three, penalty $1/16$ and arbitrary unary work fields the checker verifies every removal fiber for 4,032 choices of marked sites and fields. For one XOR attachment in a 341/342 ring it checks 2,048 exact integer weight comparisons over 32 settings of the exterior, including false old controls on either side of the packet. It also verifies uniform clean filling at every exterior and the per-packet partition upper bound. A side-two expander attached to one old clause gives 37 clauses. All 16,384 actual source words satisfy the violation-count identity, including extensions of the false old word. [Reproducer](../experiments/local_clean_xor_padding.py)
