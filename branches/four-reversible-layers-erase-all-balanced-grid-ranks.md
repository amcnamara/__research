# Four reversible layers erase a lower bound on every balanced grid cut

Two Boolean decisions on $2N$ named bits, with $N=m^2$, have uniform linear-size circuits. On the first decision **every balanced cut of the input has truth-table rank at least $`2^{m/100}`$ over every field**. The second decision is nearly balanced. Even a bounded real predictor with fixed advantage over guessing its answer on uniform inputs needs rank $`2^{\Omega(m)}`$ across every balanced cut. Four explicit layers of disjoint local controlled-NOT gates turn the first decision into equality on disjoint bit pairs and the second into the inner product modulo two on those pairs. In paired order the equality table and the signed inner-product table have maximum rank two. A bounded-degree expander variant has rank $`2^{\Omega(N)}`$ before at most seventeen layers of recoding.

Both decisions are restrictions of the ordinary 3-SAT decision function, with each varying input bit printed as the sign of a single literal and with zero or one witness on every input. The lower bounds concern fixed named coordinates, including optimization over their orders and tree cuts. They fail to transfer to the size of arbitrary Boolean circuits. This tests the proposed Boolean use of tensor ranks independently of the native sampling route. [Earlier arithmetic-to-Boolean obstruction](tensor.md)

## Two decisions on the same registers

Take the open $m$-by-$`m`$ square grid. Its vertices alternate black and white. At vertex $i$ put bits $`x_i,y_i`$. Let $`B_{uv}=1`$ when $u$ is black, $v$ white and $uv$ is a grid edge. All other entries vanish. Define $M=I+B$ over $`\mathbb F_2`$, the decision $`F=[y=Mx]`$, and the decision with bit
```math
     q(x,y)=\sum_i x_i y_i+\sum_{uv\in E}x_u x_v \pmod2 .
```
Write $S=(-1)^q$ for its signed table. A flattening across $`A\mid A^c`$ has as rows all assignments to the input sites in $A$ and as columns those on the other sites. A balanced cut has between one third and two thirds of the $2N$ sites on either side.

The recoding is
```math
              (x,y)\longmapsto (x,y'),\qquad y'=y+Bx .
```
For each edge $uv$ do $`y_u\gets y_u\mathbin{\mathrm{xor}}x_v`$. Use one layer for each of the four directions from black to white. All gates in one layer have disjoint wires. All controls stay fixed, so the operation is its own inverse. There are $2m(m-1)$ gates, with no ancillas. After the change $`F=[x=y']`$ and $`q=\sum_i x_i y'_i\bmod2`$. Both original predicates therefore have deterministic uniform Boolean circuits of size $O(N)$, bounded fan-in and logarithmic depth. Since for each nonzero $x$ the dot product is fair over uniform $y'$, the uniform acceptance probability of $q$ is $`(1-2^{-N})/2`$.

## Exact and approximate ranks before the change

For a linear relation $Hz=0$, let $`H_A,H_{A^c}`$ be the two column sets. Put
```math
       k(A)=\mathop{\mathrm{rank}}\nolimits_2 H_A+\mathop{\mathrm{rank}}\nolimits_2 H_{A^c}
                     -\mathop{\mathrm{rank}}\nolimits_2 H.
```
The two partial assignments must have the same syndrome in the intersection of the two image spaces. Each of its $`2^{k(A)}`$ syndromes has an equal number of preimages on each side. After independent row and column permutations the truth matrix consists of that many disjoint nonempty all-one rectangles and possible zero rows or columns. It has rank exactly $`2^{k(A)}`$ in any field, with the same conclusion for the coefficient tensor of the unique multilinear interpolant. Passing between values and coefficients applies an invertible two-by-two transform at each site. The span-intersection formula is also the classical minimum state dimension for a fixed cut of a linear-code trellis. [Kashyap, SIAM Journal on Discrete Mathematics (2008)](https://doi.org/10.1137/070691152) · [Earlier affine trellis application](summing-the-first-edge-on-an-affine-syndrome-trellis.md)

For $F$, use $`H=[M\mid I]`$. Define a bipartite graph with an edge $`x_j y_i`$ when $`M_{ij}=1`$. If $`X_A,Y_A`$ are the respective coordinate subsets in $A$, eliminating the identity columns gives
```math
      \mathop{\mathrm{rank}}\nolimits_2 H_A=|Y_A|+
                    \mathop{\mathrm{rank}}\nolimits_2 M_{Y_{A^c},X_A}.
```
Adding the complementary formula shows that $k(A)$ is the binary rank of the adjacency matrix across the cut in this graph. Its grid core is $`y_u`$ at black sites and $`x_v`$ at white sites. The remaining coordinate at each site is a private leaf attached to that core.

For $S$, consider instead the grid on the $`x_i`$ with leaves $`y_i`$, the same graph after swapping the two names at every black site. Let $D$ be its cut adjacency and $`r=\mathop{\mathrm{rank}}\nolimits_2 D`$. Terms of $q$ within the sides only change row or column signs. The cross term has table $`(-1)^{a^{\mathsf T}Db}`$. Its rows are the binary characters indexed by the $2^r$ distinct $`D^{\mathsf T}a`$, each with the same multiplicity. The Walsh orthogonality identity proves rank $2^r$ in every field of characteristic other than two. Over the reals all its nonzero singular values are $`2^{N-r/2}`$. These character calculations are related to the Schmidt-rank descriptions of graph states and tree tensor networks. [Van den Nest, Dür, Vidal and Briegel, Physical Review A (2007)](https://doi.org/10.1103/PhysRevA.75.012337)

If a possibly randomized predictor reports a sign with conditional expectation $`T(a,b)\in[-1,1]`$ and uniform-input error probability $`\eta<1/2`$, then
```math
  1-2\eta=\frac{\langle S,T\rangle}{2^{2N}}
       \le \frac{\|S\|_{\rm op}\sqrt{\mathop{\mathrm{rank}}\nolimits T}\|T\|_F}{2^{2N}}
       \le\sqrt{\frac{\mathop{\mathrm{rank}}\nolimits T}{2^r}} .
```
Thus $`\mathop{\mathrm{rank}}\nolimits T\ge(1-2\eta)^2 2^r`$. For the corresponding acceptance-probability matrix the rank lower bound decreases by at most one. This holds for each individual balanced cut of the same predictor.

The rank/correlation bound is attained on a single cut for ranks $2^j$ with $`0\le j\le r`$ and $r-j$ even. Row and column basis changes isolate the inner product on $r$ free labels. Keep $j$ of those labels exact. On the remaining $s=r-j$ labels use the rank-one sign predictor $g(a)g(b)$ with $`g(z)=(-1)^{\sum_{i=1}^{s/2}z_{2i-1}z_{2i}}`$. Its Walsh transform is $`2^{s/2}g`$, by taking the product of the two-bit transforms. It has correlation $`2^{-s/2}`$. Within-side signs and the repeated labels do not change the rank or correlation. This construction prices the individual cut. Its coordinate choices may depend on the cut.

## A lower bound on every balanced cut

For either labeled graph just described, let $a$ be the number of grid core sites on one side $A$, and $l$ the number of separated core/leaf pairs. Then $`\big||A|-2a\big|\le l`$. If $`l\ge m/4`$, these leaf edges alone cross the cut. Otherwise balance implies $`N/4\le a\le3N/4`$ for $`m\ge2`$. If at least $m/4$ grid rows are partial, each contributes a crossing horizontal edge. If fewer are partial, there must be both a full and an empty row, by the bounds on $a$. Every column then has a crossing vertical edge. Thus at least $m/4$ edges cross every balanced cut.

A zero-one matrix with maximum row and column weight $`\Delta`$ and $e$ ones has binary rank at least $`e/\Delta^2`$. The supports of any column basis cover all nonzero rows, of which there are at least $`e/\Delta`$. Here $`\Delta=5`$, so $`k(A),r\ge m/100`$ in their respective graphs. Every ordering has a balanced prefix, and every subcubic leaf tree has a balanced edge, by taking a centroid for the leaf weights. Hence optimizing the order or tree leaves an exponential dimension in $m$ for the exact representations. The same holds for the real error criterion on $q$. In the original paired row-major order a prefix splits at most one core/leaf pair. The grid cores on its side form a row-major prefix, with at most $m$ crossing vertical edges and one crossing horizontal edge. Thus every such rank exponent is at most $m+2$. This proves the order $`2^{\Theta(m)}`$ for the minimum maximum rank.

After recoding, a paired prefix splits at most one independent two-site factor of $`[x=y']`$ or $`(-1)^{\sum_i x_i y'_i}`$. Rank two is attained on a prefix splitting a pair. The ordinary zero-one table of the dot-product decision has real rank at most three on each such prefix, since it is $(1-S)/2$.

For a fixed vertical seam strictly inside the square, put both coordinates at each site on its own side. Exactly $m$ core edges cross and form a matching. Both original cut ranks are $2^m$ and the recoded ranks on this cut are one. Every CNOT across the seam can change a flattening rank by at most a factor two in either direction. Its input permutation splits into the sum of two side-product operators according to the control bit. Within-side bijections preserve rank. The displayed recoding crosses the seam with exactly $m$ CNOTs, achieving the minimum for reducing its rank to one by such gates with the cut held fixed. A separate result prices a total budget of two-bit gates and variation of the remaining coordinate order. [Gate-budget tradeoff](gate-budgets-for-recoding-ordered-grid-decisions.md)

## A linear exponent for general wiring

The identical construction works with any simple bounded-degree bipartite core in place of the square grid. For an explicit core with $N=2h^2$ sites, let $A$ be the integral adjacency of the degree-eight Margulis–Gabber–Galil multigraph on $h^2$ sites. Make the bipartite double with off-diagonal adjacency $I+A$, then discard parallel repeats. Before simplifying it is nine-regular. Its eigenvalues are both signs of those of $I+A$. The second largest eigenvalue is at most $`1+5\sqrt2`$: on nonconstant modes use $`-8\le\lambda_i(A)\le5\sqrt2`$, and the negative constant mode has value $-9$. This uses the established spectral bound for the specified eight generators. [Formal Margulis–Gabber–Galil construction and spectral theorem](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html) · [Jimbo and Maruoka, STOC (1985)](https://doi.org/10.1145/22145.22155)

Write $`g=8-5\sqrt2`$. For a core set of size $`a\in[N/4,3N/4]`$, the indicator-vector spectral inequality gives at least $`ga(1-a/N)\ge3gN/16`$ crossing edges with multiplicity. Each simple edge represents at most nine such edges, so at least $gN/48$ distinct edges cross. Adding one leaf at each core vertex preserves this last bound on every balanced cut of the $2N$ coordinates. Indeed either $`l\ge N/6`$, or the core set still has size in $`[N/4,3N/4]`$. The degree with leaves is at most ten, giving $`k(A),r\ge gN/4800`$. Both decisions remain linear-size, and greedily coloring the core edges needs at most $`2\cdot9-1=17`$ colors. These matching layers give the same reversible recoding with no auxiliary wires. Simplifying the multigraph before the binary construction prevents any cancellation of repeated edges over $`\mathbb F_2`$. [Executable graph and recoding](../experiments/reversible_grid_decision_ranks.py)

## Restriction of 3-SAT and the transfer to decision circuits

The input of the NP language is an ordinary list of proper signed 3-CNF clauses. For each public geometry, all formulas in the restriction have identical scopes and lengths. Use three fixed zero variables by printing seven proper clauses on those variables, one forbidding every nonzero corner. For each of the $2N$ input bits, print a clause with that bit's designated variable and two zero variables. Only the sign of the designated variable varies, and that single sign pins it to the specified value. All other literal signs in the instance are public.

Compile each shear update to a fresh output, using the four signed clauses that enforce the ternary XOR relation. For $F$, compare the resulting $`y'_i`$ with $`x_i`$ using two binary clauses each padded by a zero. For $q$, compute every $`x_i\land y'_i`$ by three ordinary gate clauses with zero padding on the binary rows. Combine the outputs by a balanced tree of XOR gates and pin its root to one. Every clause has exactly three distinct names. All gate values are uniquely forced in order once the inputs are pinned. Each of the resulting $O(N)$-clause formulas therefore has exactly one satisfying assignment on acceptance and none on rejection. The constructor, verifier and decision on this restriction all take polynomial time. A canonical word can be emitted in linear word operations on every accepting input. The checker scores it against the original signed rows and independently recovers it by Boolean propagation.

The input signs of these 3-SAT restrictions consequently have the rank bounds above. Even a uniform procedure deciding this entire promise with certainty has a linear-size Boolean circuit on the signs. Thus a universal upper bound that forces small-cut tensor rank for every polynomial-size Boolean decision in its named input coordinates is false, including for uniquely witnessed inputs and for the bounded-error signed criterion. This leaves the arithmetic grid theorem and bounds for structured representations intact. A separation of SAT from all polynomial-size Boolean circuits would imply $`\mathrm P\ne\mathrm{NP}`$, since each polynomial-time decider gives such a circuit family. To obtain that conclusion by this route requires a lower bound surviving the efficient preprocessings and compositions available to those circuits. The present construction supplies an explicit falsifier for the fixed-coordinate transfer. No class separation follows.

Run the checker from the repository root.

~~~sh
python3 -B experiments/check_reversible_grid_decision_ranks.py
~~~

On sides one, two and three the exact minimum balanced exponents are $1,1,2$, with optimum ordered maximum exponents $1,2,3$. The controls used 1,280 literal finite-field ranks, 262,404 reversible words, 60 exact vertical seams, 19 sharp correlation witnesses, and 96 expander comparisons. They exercised 904 signed grid formulas across 161,240 original rows, with a further signed decision on each of four expander sizes. [Finite control](../experiments/check_reversible_grid_decision_ranks.py)
