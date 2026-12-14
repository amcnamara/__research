# Reading native signs from edge counts modulo three

The [isolated four-class verifier](one-relative-active-sign-of-an-isolated-native-word.md) gives a single unweighted graph of maximum degree three. In it, fixing a public mask deletes one of two nominated edges per mask bit. Its marked response can be read either from a perfect-matching count through one designated edge modulo three, or by one further deletion and testing divisibility by three. On the original incidence problem a single matching and ordinary edge frequencies carry different information. The construction uses the proper monotone formula just before the four-class copy paths. The printed classes recover this formula by contracting each zero-loss equality packet.

## An unweighted graph on the incidences

Let $F$ consist of $m$ positive ternary NAE rows on $n$ incident sites. A configuration chooses exactly one omitted site per clause, with the number of omissions at each site congruent to its occurrence degree modulo two. Make each clause a graph vertex. For a site of degree $`d\le3`$ create a clique on its $d$ ports. Connect each port to its own clause vertex. For $`d>3`$, take a tree of $d-2$ trivalent nodes with $d$ external incidences and replace each node by a three-port triangle. One can take the internal nodes along a path. All connections join designated ports by individual edges. The graph is simple for proper scopes and has size $O(m)$ and maximum degree three.

A perfect matching uses one incidence at each clause. A node with $`k\le3`$ ports has one internal matching when the number of unused ports is even, and otherwise has none. For prescribed external incidences, peeling the trivalent tree from the leaves uniquely sets each internal connection bit by parity. The last parity holds precisely when the number of selected external edges is congruent to $d$. This gives a bijection between the omission configurations and perfect matchings, including all restrictions on external incidence edges. [General matchgate signatures](https://arxiv.org/abs/1303.6729)

Give the three edges of clause $c$ weights $`a_{c,k}`$, with unit weights elsewhere. Write $P(a)$ for the weighted count of perfect matchings. For site signs $`s_i`$ and the other two positions $i,j$ when $k$ is omitted, character orthogonality gives the **integer** identity
```math
     2^n P(a)=\sum_s\prod_c \left(\sum_{k\in c}a_{c,k}s_i s_j\right).
```
Indeed a product survives the sign sum precisely when each site's number of retained incidences is even, the specified omission parity. For a positive NAE row its passing indicator is $`(3-s_1s_2-s_1s_3-s_2s_3)/4`$. Over $`\mathbb F_3`$ it equals $`-\sum_{i\lt j}s_i s_j`$. With all weights one the number of native perfect words $U$ therefore satisfies $`U=(-1)^m2^n P(1)\pmod3`$.

For a row $c$, let $`P_k`$ count matchings using its $`k`$th edge, let $`U_k`$ count perfect native words with minority at position $k$, and let $`B_c`$ count words which fail only $c$. Keeping just that edge in the factor gives
```math
       (-1)^m2^n P_k=-(2U_k-U+B_c)\pmod3 .
```
The words lost when the row is restored have all three signs equal and give the same contribution to every port. If every perfect word has a fixed minority there and $`3\nmid U`$, two edge residues coincide and the other gives that minority. With such fixed minorities on every row, propagation of equal and opposite pairs returns a perfect word. This applies in particular to a proper monotone formula with exactly two complementary solutions.

## One graph for every evidence mask

Use the monotone occurrence version of the NOR verifier. The probe logical row on a marked bit is $`(v,r,\neg r)`$. Its three occurrence sites are distinct, and the six-site polarity links still enforce the signs $`(s_v,s_r,-s_r)`$ **when all probe work rows are removed at once**. Other work rows enforce the computation as before. For weights $`(a_0,a_1,a_2)`$ on this probe, its signed local factor over $`\mathbb F_3`$ is exactly
```math
                a_0+(a_1-a_2)s_vs_r .
```
Weights $(1,1,0)$ or $(1,0,1)$ thus impose a desired relative sign: the local factor is two when the sign agrees and zero otherwise. Both choices are ordinary single-edge deletions in the unweighted graph. Use one such probe for each mask bit, including any prescribed zero. Keep the reference probe at unit weights if present.

For an isolated verifier, any fixed relative mask $h$ has exactly two monotone native completions before reference pinning, one per common orientation. Use the detector on its parity output $b$. Counting only matchings containing the output probe's third edge gives, after multiplication by $(-1)^m2^n$, the value $`-2^{|h|_{\rm len}+1}(-1)^{h\cdot w}`$ modulo three, where $`|h|_{\rm len}`$ is the number of mask positions. Counting through this edge is the usual endpoint-deletion minor. Alternatively impose an output sign exactly as for the mask bits, by deleting one edge. Now the scaled count is $`2^{|h|_{\rm len}+2}`$ when the proposed parity is correct and zero when it is wrong. These multipliers are units. For several witnesses the count measures their multiplicity modulo three, so the isolation hypothesis matters. One can also attach redundant probes for the input bits and omit the entire mask circuit to read all bits of an isolated witness on one graph.

A uniform algorithm whose signed response to the zero test for one fixed proposed sign has inverse-polynomial absolute correlation with the correct answer on uniform masks, on every isolated verifier, therefore gives witness recovery. Classical chosen queries suffice for $NP=RP$, and a uniform bounded-time quantum implementation suffices for SAT in BQP. The latter gives $P=NP$ under the external premise $P=BQP$. Only these unweighted, bounded-degree edge-deleted graphs need be queried. The existence of a general successful response on them is open. [Parity recovery and verification](one-relative-active-sign-of-an-isolated-native-word.md)

## Subclasses with a computable sign correction

For example, a supplied Pfaffian orientation on the whole graph has a common sign for all perfect matchings in the skew-matrix expansion. Deleting any set of mask and probe edges preserves that property on its remaining matchings. Evaluate one Pfaffian modulo three and test it for zero. Knowing the common sign is unnecessary for the zero test. A bounded-genus surface presentation gives a sum of $4^g$ Pfaffians with known corrections, polynomial at logarithmic genus. [Cimasoni and Reshetikhin](https://arxiv.org/abs/math-ph/0608070)

A directly checkable alternative uses a vertex order. For a bit per edge let $Q(x)$ count modulo two the interleaving pairs of disjoint edges with $`x_e=x_f=1`$ in that order. The Pfaffian contribution of a matching with upper-triangular edge weights one has sign $`(-1)^{Q(x)}`$, by the permutation sign formula. On the binary affine space of all incidence patterns with odd parity at each graph vertex, restrict $Q$ to free coordinates. One may first add arbitrary multiples of products $`x_ex_f`$ of different incident edges: these vanish on every matching. If the affine space is empty, there are no matchings. Compute the rank $r$ of the polar form of the resulting quadratic on the direction space. Binary symplectic elimination writes the quadratic as an affine linear form plus $r/2$ products of linear coordinate pairs. For each pair,
```math
(-1)^{uv}=(1+(-1)^u+(-1)^v-(-1)^{u+v})/2 .
```
Expanding costs $2^r$ linear sign characters. Extend each affine character from the parity space to all edge variables by linear algebra. Thus $`(-1)^{Q(x)}`$ on every matching equals a weighted sum of $2^r$ multiplicative edge signings, with coefficients in $`\mathbb F_3`$. Multiplying the Pfaffian sign by this same correction recovers the unweighted count modulo three with $2^r$ Pfaffians. It works on every subset left by evidence deletions. A supplied order with $`r=O(\log m)`$ gives polynomial-time extraction for an isolated instance. One may try polynomially many candidate orders or local corrections and verify the actual word. A universally successful low-rank presentation would itself be a further theorem. [Exact count checks](../experiments/reading_native_signs_from_matching_counts_modulo_three.py)
