# Five-count cancellation on split-prime graphs

**PC-DEPTH.** There are explicit pairs of full-rank three-readout systems on the same $n$-vertex ordinary graph, one accepting and one rejecting, for which **all five counts equal zero modulo eight after any fewer than $(n-1)/24$ ordinary principal-support pins**. A pin may require a vertex present or absent. The graph is split-prime, twin-free, has vertex connectivity $n-O(1)$ and binary rank-width $`\Omega(n)`$. The claim concerns the modular observables as functions of those pins. The two input label arrays themselves are explicit and distinguishable, and the yes/no decision in this family has a simple direct proof. No general decision lower bound follows.

### The cyclic factor

Take any fixed labelled ordinary graph and adjoin a set $B$ on which a cyclic group of order eight acts, with its involution acting without fixed vertices on $B$. The action fixes all other vertices, preserves adjacency and labels, and there are no pins in $B$. Let
```math
       M(B)=\#\{S\subseteq B:A[S]\text{ is nonsingular over }\mathbb F_2\},
```
including the empty set. Modulo eight, the five counts on the full graph with arbitrary ordinary pins outside $B$ equal $M(B)$ times the five counts on the graph with $B$ deleted and the same outside pins.

For each of the four finite quaternary matrices and the matrix at infinity, partition ordinary subsets into group orbits. The extra apex and both infinity terminals are fixed. Full orbits contribute zero modulo eight. Every smaller orbit consists of subsets stable under the involution, so its chosen part in $B$ is a union of pairs, with even cardinality. The required parity extension by the extra apex is therefore determined by the outside set alone. In the Pfaffian matching expansion on such a set, non-invariant matchings cancel in involution pairs over the field of characteristic two. In an invariant matching a fixed vertex can only be matched to another fixed vertex. Consequently the Pfaffian factors over the two parts, without any requirement that the edges between them vanish.

On a stable chosen moving set, its internal binary adjacency and its finite-pencil matrix have the paired form $`\left(\begin{smallmatrix}K&L\\L&K\end{smallmatrix}\right)`$. Its determinant is $`\det(K+L)^2`$, by block addition in characteristic two. The terminal-label corrections to the ordinary block are sums of outer products of invariant vectors. Every row of each correction is equal on the two members of each moving pair, hence the quotient $K+L$ is **unchanged**. The infinity matrix has the same ordinary block as the finite denominator and fixed forced borders. Thus the moving factor's nonsingularity is exactly the binary test for $`A[S\cap B]`$, independently of the pencil direction. Summing first over all invariant moving subsets for fixed outside choices, or equivalently omitting full orbits on both sides, gives the claimed congruence. In particular even the edges from $B$ to an arbitrary pinned outside graph need only respect the cyclic symmetry. [Five-count convention](quaternary-descent.md) · [Field pencil](terminal-pfaffian-minors.md)

### A block with zero factor

Use $`B=\overline{C_{24}}`$ and rotate by three cycle steps. For any even subset $S$ of a complement cycle, expand the Pfaffian as that of a clique plus the cycle edges, over the binary field. Choosing a matching of the cycle-induced edges leaves an even clique, whose perfect-matching count is odd, including when empty. Thus the Pfaffian is the parity of the number of all matchings in $`C_{24}[S]`$. For a proper subset the components are runs of selected vertices. A run of length $j$ has Fibonacci number $`F_{j+1}`$ of matchings, which is even exactly at $`j\equiv2\bmod3`$. For the full cycle the number of matchings is $`F_{23}+F_{25}`$, even by the same recurrence.

Count cyclic bit strings whose runs avoid length two modulo three using states giving the current run length modulo three. A one advances the state. A zero is allowed from states zero or one and resets the state to zero. The resulting transition matrix is
```math
 T=\begin{pmatrix}1&1&0\\1&0&1\\1&0&0\end{pmatrix}.
```
Every string containing a zero has a unique accepting cyclic state assignment when its runs are permitted. The all-ones string gives three assignments for length 24, whereas the full set is singular. Odd-weight strings can be included in this computation modulo eight since all their orbits under rotation by three have size eight. Direct matrix multiplication gives
```math
 T^8\equiv\begin{pmatrix}1&4&0\\4&5&4\\4&0&5\end{pmatrix}\pmod8,
 \qquad T^{16}\equiv I\pmod8.
```
Therefore $`M(B)\equiv\mathop{\mathrm{tr}}\nolimits(T^{24})-3=0\bmod 8`$. Counting the even-weight strings exactly gives $`M(B)=1{,}122{,}880`$. In the transfer calculation, weight a one first by $1$ and then by $-1$, average the two traces, and remove the three all-ones state assignments.

### Geometry and readouts

Take a connected bounded-degree graph $H$ on $t$ vertices. For every vertex $i$ make a block $`B_i=\overline{C_{24}}`$, with $`A_i`$ the eight cycle positions congruent to zero modulo three. Between different blocks use all cross edges, except omit $`A_i\times A_j`$ when $`ij\in E(H)`$. Add one universal vertex $h$. The total order is $n=24t+1$. Write $c$ for the indicator of $`\bigcup_i A_i`$. Both systems have target $(1,0,0)$, first row $`e_h`$ and third row $c$. In the yes system the second row is the indicator of all nonhub vertices. The singleton $`\{h\}`$ satisfies it. In the no system the second row is the all-ones vector. A putative word would select $h$ and have even cardinality, forcing $h$ to have odd selected degree. Both systems have three independent rows.

Fewer than $t$ pins leave an entire block untouched. Its rotation fixes every other vertex pointwise and preserves both label arrays. The preceding factor lemma and the zero scalar force each of the five residues to vanish. In particular for $`t\ge2`$ a single ordinary deletion cannot expose oddness or distinguish the full modular vectors. Deleting every nonhub vertex gives an odd discrepancy count in the yes instance, namely one, and zero in the no instance. The minimum deletion depth for exposing parity is thus linear up to a constant factor.

A nontrivial split is a cut of binary cross-adjacency rank at most one with both sides of size at least two. Each complement cycle block is split-prime. On shores of size at least three every cross row and column is nonzero because each vertex has only two cycle nonneighbors. Rank one would force every cross edge present, contradicting connectedness of the cycle crossing the partition. On a two-vertex shore the two cross rows are nonzero and unequal, since two cycle vertices have different cycle neighborhoods outside the pair for cycle length at least five. If a nontrivial split of the full graph divides a block, its restriction therefore separates a single vertex $u$ from the other 23 block vertices. On that large part $u$ has a row that is nonconstant within the residue classes. Every vertex outside the block has a nonzero row constant within the classes. Any second vertex on $`u`$'s side would give cut-rank at least two. Thus a nontrivial split can only separate whole blocks. Connectedness of $H$ then supplies a pair of separated blocks with an omitted rectangle, whose cross matrix has rank two. A shore consisting solely of $h$ is trivial. This proves primeness, and twins would give a split. If the maximum degree of $H$ is $`\Delta`$, every vertex has degree at least $`n-1-(2+8\Delta)`$. A graph of minimum degree $`\delta`$ has vertex connectivity at least $`2\delta-n+2`$: after deleting $k$ separating vertices, each of two remaining components has at least $`\delta-k+1`$ vertices. Thus the connectivity is $n-O(1)$ for bounded $`\Delta`$.

Finally choose $H$ from a bounded-degree edge-expander family. The simple bounded-degree construction used in the robust normal cores suffices. In any subcubic leaf tree for $H$ some cut has between $t/3$ and $2t/3$ leaves on either side. Edge expansion gives $`\Omega(t)`$ crossing edges there. Greedily select an induced matching in this bipartite cross graph, removing at most $`2\Delta^2`$ candidate edges per selection. Its endpoints exhibit an identity submatrix, and hence cut-rank $`\Omega(t)`$. Choose one representative in each $`A_i`$. Their induced graph in the full instance is $`\overline H`$, whose cut matrices differ by an all-ones matrix from those of $H$ and hence have rank at least the original rank minus one. Restricting any leaf tree of the full graph to the representatives yields a tree of $`\overline H`$, by pruning and suppressing degree-two vertices. Thus full ordinary rank-width is $`\Omega(t)=\Omega(n)`$. [Expander construction in the project](robust-normal-cores.md) · [Gabber and Galil, 1981, explicit bounded-degree expanders](https://doi.org/10.1016/0022-0000(81)90040-4)

### A literal eight-vertex check

The same graph $`\overline{C_8}`$ on consecutive vertices $`0,\ldots,7`$ supplies a smaller pair. Its vertex connectivity is five, it is split-prime and both systems have target $(1,0,0)$. Number coordinate bits from the least significant.

| Instance | Three readout row masks | Five exact counts in $`0,1,\omega,\omega^2,\infty`$ order | Exact discrepancies |
|---|---|---|---:|
| Yes | $(36,115,14)$ | $(184,168,208,200,168)$ | 48 |
| No | $(50,78,125)$ | $(200,128,200,144,128)$ | 0 |

The ordinary word with mask 12 is a yes witness. Every one-vertex deletion in the yes graph still leaves even discrepancy count. Deleting vertices zero and four gives 15 discrepancies, so the minimum number of deletions exposing oddness is exactly two. Discrepancies count witnessing principal supports and can outnumber admissible assignments. The checker directly computes both notions and verifies the complete five-count tables with an independent quaternary Pfaffian implementation. [Finite checker](../experiments/prime_cancellation.py)

The seven-vertex graph with adjacency row masks $(46,57,81,83,110,19,28)$ is also split-prime, with connectivity three. The yes readout rows $(65,126,46)$ give exact counts $(80,72,72,72,72)$ and twelve discrepancies. Its complete list of admissible words attaining the target consists of masks $1,11,35$. The no readout rows $(32,51,15)$ give exact counts $(96,48,96,96,48)$ and no discrepancies. Its first two equations force $`(x_5,(Ax)_5)=(1,1)`$. Every one-vertex deletion of the yes graph again leaves an even number of discrepancies.

The finite checker compared all five counts and discrepancy counts under all 768 deletion masks on these four labelled instances. It also tested 144 outside-pin patterns in cyclic examples with one or two moving orbits, and evaluated the exact transfer scalar on the 24-vertex block.
