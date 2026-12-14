# Uniform SAT witnesses from raw or gated native switch words

A single compilation of a proper ternary CNF with $m$ clauses gives each satisfying source assignment exactly $16^m$ raw satisfying extensions and $64^m$ gated compatible extensions. Every unsatisfying assignment has zero extensions of either kind. The deterministic [count-preserving high-girth lift](count-preserving-high-girth-switch-lift.md) multiplies both numbers by the same public power of two. Thus sampling uniform full words for either predicate on these bounded-degree, growing-girth systems gives uniform SAT witnesses by reading the original variables. There is also an efficient reversible map between the positive-amplitude uniform states.

## An oriented triangle

For three literal truth bits $`\ell_0,\ell_1,\ell_2`$, introduce three private right bits $`x_0,x_1,x_2`$. Native block $i$ has signed literal bits
```math
              (1-\ell_i,\ x_i,\ 1-x_{i+1})
```
with subscripts modulo three. A gated block requires equal right literals if its left literal is true. A raw block rejects exactly two true literals. Put $`s=\sum_i\ell_i`$. The right extension counts are

| $s$ | Gated | Raw |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 2 | 2 |
| 2 | 4 | 2 |
| 3 | 8 | 2 |

When $`\ell_i=0`$, either predicate requires $`x_{i+1}=1-x_i`$. Three active flips around the triangle are inconsistent. Removing $`s>0`$ of its edges for the gated predicate leaves a forest with $s$ components, each with a free root bit. For the raw predicate, an inactive edge requires $`x_i\le x_{i+1}`$. In the order $0,1$, the active and inactive transfer matrices are
```math
 X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 U=\begin{pmatrix}1&1\\0&1\end{pmatrix}.
```
The trace of their product counts cyclic words. The four cyclic types have traces $`\mathop{\mathrm{tr}}\nolimits X^3=0`$, $`\mathop{\mathrm{tr}}\nolimits(UX^2)=2`$, $`\mathop{\mathrm{tr}}\nolimits(U^2X)=2`$ and $`\mathop{\mathrm{tr}}\nolimits U^3=2`$. In the unsatisfying case $s=0$, one can satisfy two flips, so the minimum number of failed blocks is one for both predicates.

## Simultaneous normalization

Use one triangle on each genuine clause. For each of its three literals $`\ell`$, add a disjoint private triangle controlled by $`(\ell,1-\ell,1-\ell)`$. It always has two raw extensions. It has two gated extensions when $`\ell=1`$ and four when $`\ell=0`$. Consequently a satisfied source clause with $s$ true literals has
```math
              2^4=16\quad\text{raw extensions},\qquad
              2^s2^s4^{3-s}=64\quad\text{gated extensions}.
```
Once the original variables have been fixed, all clause gadgets are independent, proving the claimed products. Moreover the exact minimum number of failing native blocks over the right bits is the number of violated source clauses, for either predicate. A false source clause costs one failure on its genuine triangle and all auxiliary triangles can pass. There are 12 native blocks per source clause and three forbidden-corner clauses per raw block. A raw loss of $`\gamma`$ measured as a fraction of violated source clauses becomes $`\gamma/36`$ at the optimum in the normalized native raw-clause score.

Each native block has one left site and two distinct right sites. If a source variable occurs at most $d$ times, it appears at most $4d$ times here, and each right site occurs twice. The auxiliary triangle can repeat a left site across its different blocks. The faithful lift produces linear scopes even from this base.

## A linear base with distinct guards on each triangle

One can also impose linear scopes before the lift. Use private left bits $u,v,b$ for each source clause. For clarity, each ternary clause in the following description denotes one oriented triangle of native blocks. Keep the genuine clause, add $`(\neg\ell_i\lor u\lor\neg v)`$ for each of its three literals, and add the four clauses
```math
  (\neg u\lor v\lor b),\quad(\neg u\lor v\lor\neg b),\quad
  (u\lor\neg v\lor b),\quad(u\lor\neg v\lor\neg b).
```
The last four clauses enforce $u=v$, leaving four choices for $(u,v,b)$. On these choices, the number of true literals in the genuine clause and its three padding clauses is exactly six. Each pair $`\ell_i,\neg\ell_i`$ contributes one, and each padding pair $`u,\neg v`$ contributes one. The equality clauses supply another six, one from the $u,v$ literals in each clause and two from the four occurrences of $`b,\neg b`$. Every satisfying setting of the private left bits therefore gives $`2^{12}`$ gated and $2^8$ raw right extensions. Summing over the four private settings, the full counts per satisfied source clause are $`2^{14}`$ gated and $`2^{10}`$ raw. A false clause again has minimum loss of one native block at fixed source bits. Choose $u=v$ to achieve it.

This base has 24 native blocks per source clause. Distinct triangles have disjoint right sites and two blocks of one triangle have different left sites. Hence two blocks intersect in at most one site. The maximum occurrence is at most $`\max(2d,7)`$, counting the genuine source sites, the three new left sites and the private degree-two right sites.

## Lift, counting and sampling

Use the deterministic lift on either base. It has $`O(m\sqrt{\log(m+2)})`$ blocks at fixed occurrence bound and block-site incidence girth $`\Omega(\log\log\log m)`$. If $`n_L`$ is the number of used base left sites and $t$ the number of private rigid cores in the lift, every complete base word receives $`2^{n_L+t}`$ extensions under the same predicate. Thus on the compact base the lifted totals are
```math
   Z_{\rm raw}=2^{n_L+t+4m}\,\#\mathrm{SAT}(F),\qquad
   Z_{\rm gated}=2^{n_L+t+6m}\,\#\mathrm{SAT}(F).
```
The linear base replaces $4m,6m$ by $10m,14m$. The integer exponents are computable from the construction. These equations give exact counting reductions by division and preserve relative approximation on positive counts. Total variation distance cannot increase when a sampled word is projected to its source bits. [Lift and fiber proof](count-preserving-high-girth-switch-lift.md#synchronize-both-types-of-sites)

For a proper 3-CNF with unbounded occurrences, one can first copy a variable of degree $`d\ge2`$ into $d$ occurrence variables and impose a directed cycle of implications. Write each implication $`A\lor B`$ as the two clauses $`A\lor B\lor z`$ and $`A\lor B\lor\neg z`$ with a fresh $z$. Every satisfying assignment forces the copies equal and allows both values of each $z$. Every copy occurs at most five times. Degree-one variables can be retained as they stand. This preprocessing multiplies every satisfying fiber by $2^I$ for the public number $I$ of implication links. Unused input variables, if declared, can be factored out and sampled as independent fair bits. Thus the counting and sampling reductions also apply to proper 3-CNF of arbitrary degree. The approximation claim about the raw loss above concerns the base before this degree reduction.

In particular, both native full-word counting problems are $`\#\mathrm P`$-complete under polynomial-time metric reductions even on this growing-girth image. For the starting hardness, encode a Boolean witness verifier by a fan-in-two Boolean circuit with AND and NOT gates and a required true output. Clauses enforcing each gate equivalence have width at most three, and every accepted witness has a unique assignment to all gate values. Simplify repeated literals and tautologies. Pad a short clause to width three with fresh variables, printing all sign choices of the padding. Each satisfying word then has all padding bits free and the multiplier is a known power of two. Apply the bounded-occurrence preprocessing and the lift. Division by the product of the public factors recovers the original witness count. Membership follows by guessing all native labels and testing the blocks.

There is an explicit reversible indexing, including the high-girth auxiliaries. For each satisfied source clause and fixed private left setting, list the at most eight allowed right triples on each triangle by testing its three blocks. Their mixed-radix product indexes all right words for that clause. The clause product is a fixed power of two independent of the source assignment. In the linear base include the two free bits $u,b$ in the index. For each old left site of the lift, one private right-cloud bit is free and the other is its XOR with the old left bit. One further free bit chooses the constant right word of each rigid core. All clone labels and remaining auxiliary bits are determined. Both the index and its inverse are computable in polynomial time on valid words.

Consequently the joint uniform superposition on exact words is unitarily interconvertible, on its valid subspace, with the positive-amplitude uniform superposition on SAT witnesses tensored with fair index qubits. Reversibly compute the decoding and erase the old registers by the forward encoding, then apply Hadamards to the index qubits to reset them. This works in either direction given the corresponding input state. Equal classical probabilities alone would allow fiber-dependent phases or private states to affect a coherent readout. The explicit indexing supplies the coherent conversion here. Preparing either state from scratch on all satisfiable inputs remains open.

In particular, direct rejection of a uniform gated word by the raw predicate succeeds with probability $`4^{-m}`$ on a satisfiable compact instance, since every raw word is compatible. Reindexing gives a deterministic reversible conversion on the same instance. Split a gated index into the appropriate-length raw index and $2m$ extra bits, and use raw unranking at the recovered source assignment. The result is a bijection from gated words to pairs of a raw word and an extra bit string. It preserves every original variable, works after the lift, and takes polynomial time even when direct rejection takes exponentially many expected trials. The linear variant has $4m$ extra bits.

The [finite checker](../experiments/uniform_witness_fibers_for_native_switches.py) scores all $`8\cdot2^{12}`$ compact words for each predicate, verifies minimum failures, and checks reversible indexing on all 114,688 gated and 7,168 raw extensions across the eight source settings of the linear gadget. It also checks an overlapping three-clause formula with ten satisfying assignments.
