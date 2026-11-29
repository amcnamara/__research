# Flat native weights on Boolean matching explanations

For every Boolean AND/NAND constraint network with \(G\ge1\) gates, a deterministic compiler produces a connected, linear, tripartite source with \(s=1792G\) proper signed clauses and maximum site degree 32. It supplies an ordinary satisfying word on every input. A raw word is a *matching explanation* when its rows with an even number of true literals have pairwise disjoint sites. Its set of such rows is its error list. The distinct realizable lists are in bijection with satisfying wire valuations. Moreover, **every raw matching word has exactly the same multiplicities of zero, one, two and three true literals**:
\[
                 (4G,\ 1332G,\ 12G,\ 444G).
\]
Thus the literal-weighted law conditioned on a matching is uniform on the raw matching words, for every strictly positive clause likelihood depending only on the number of true literals. This includes the original bare and decorated native printers at every \(t>0\). Each realizable list has the same number of raw preimages. The raw and list conclusions apply whenever the matching sector is nonempty. The public ordinary satisfying word lies outside that sector for every such circuit. [Original Boolean gate compiler](boolean-gates-in-the-matching-errors-of-four-row-lifts.md) · [Five-row native normalization](sat-loss-at-five-row-private-junctions.md) · [Flat signed compiler](../experiments/flat_literal_corners_on_matching_gates.py)

## Nine-coordinate clean modules

Write \(\mathcal T=\{000,011,101,110\}\). A base group on fibers \(i,j,k\) prints four rows, at the twin addresses \(t\in\mathcal T\). A fiber's two raw bits are \(a_i,a_i+d_i\), with all bit arithmetic over \(\mathbb F_2\). A signed row forbids the raw corner whose bits indicate its negative literals. Its received parity RHS is \(b_t=1+\operatorname{parity}(\text{corner})\). The row is erroneous when its raw parity differs from \(b_t\). Any two distinct addresses in \(\mathcal T\) agree on one site, so a matching uses at most one row per group. XOR of the four raw parities is zero. A group with an even RHS table has zero errors under any matching, while an odd table has exactly one.

A clean module has three shores with coordinates in \(\mathbb Z/9\). Print all groups
\[
                  (i,j,2j-i),\qquad i\ne j,\qquad b_t=0 .
\]
There are 72 groups. At a correct group, subtracting the row at \(000\) from each other row gives equality of the three twin differences. The first two coordinate shores form a complete bipartite graph minus the diagonal, and every third coordinate occurs. Thus all twin differences are a common bit \(u\). The high bits on the three shores obey
\[
                 X(i)+Y(j)+Z(2j-i)=0\quad(i\ne j).
\]
Subtract the equations at \((i,j)\) and \((i+2,j+1)\), valid when \(j\notin\{i,i+1\}\). The result is \(X(i+2)+X(i)=Y(j+1)+Y(j)\). Any two \(i\)'s have a common admissible \(j\), so the increment of \(X\) by two is constant. Addition by two is one nine-cycle, and its nine increments sum to zero. The common bit is therefore zero. For each \(j\) at least one admissible \(i\) exists, forcing \(Y\) constant as well. Every third coordinate occurs, so \(Z\) is constant. The high bits are exactly three constants of even parity. Conversely these constants and any common \(u\) satisfy all four rows in every group. The proof uses neither primality of nine nor division by three.

## Four crossings on distinct raw sites

A gate \(z=c+xy\) has six modules with wire labels \((R,x,R,y,z,z)\), where the reference \(R\) represents the logical zero. Modules 0 and 1 export on the first shore, 2 and 3 on the second, 4 and 5 on the third. There are four crossing types \((i,j)\), using module indices \((i,2+j,4+(i+j\bmod2))\) for \(i,j\in\{0,1\}\). For each type print four copies on distinct active fibers from the same modules. Each module has eight crossing incidences and uses coordinates 0 through 7 of its active shore exactly once. All four copies of a type receive exactly the same parity table
\[
 b_{ij,t}={\bf1}_{t=p_{ij}}+c\,{\bf1}_{(i,j)=(0,0)},\qquad
 p_{00}=(1,0,1),\quad p_{01}=p_{10}=p_{11}=000 .
\]
Every one of these tables is odd. The RHS is the same in all copies, independently of their actual literal corners.

For each wire connect its module occurrences in a path, identifying coordinate 7 of the earlier module with coordinate 8 of the later one on a shore passive at both. Each identification glues a whole twin pair and uses fresh fibers at both ends. These seams never meet an active crossing fiber, including when they use coordinate 7 on a passive shore. There are \(v\) distinct wire labels counting \(R\), so the total number of fibers is \(162G-(6G-v)=156G+v\). Clean groups within one module are linear because 2 is invertible modulo nine. Different modules share at most one fiber, and any crossing shares at most one fiber with any clean group because it uses one from each of three different modules. Distinct crossing groups use disjoint fibers throughout the network. Each raw site occurs twice per incident base group. A clean fiber has eight clean incidences plus at most one crossing, and a glued passive fiber has sixteen clean incidences. This gives raw degree at most 32. Each clean module is connected, the crossing types connect all six modules of a gate, and the reference wire connects all gates.

In every matching word the four copies of each crossing type see the same raw triple at each fixed \(t\). This follows from clean-module rigidity even though the sites are distinct. Write \(d=(d_1,d_2,d_3)\) for the three active module differences, and \(\sigma=d_1+d_2+d_3\). The erroneous address in every copy is \(p_{ij}+d+\sigma(1,1,1)\). The required XOR of the active high bits is
\[
 U_{ij}=c{\bf1}_{(i,j)=(0,0)}+p_{ij}\cdot d+\sigma
                   +d_1d_2+d_1d_3+d_2d_3.
\]
These are the original four-row minority identities. On subtracting \(t\cdot d\), each odd table has one minority address and its majority is the required intercept. One may verify the formula at the eight choices of \(d\). Summing the four high equations gives exactly \(u_z+u_R=c+(u_x+u_R)(u_y+u_R)\). Indeed the quadratic part is the sum of the three pairwise products of the three module-pair contrasts, and the contrast for the two \(z\) modules is zero. The special \(p_{00}\) contributes \(u_R+u_z\). Every module occurs twice, and the four equations have exactly one dependency because their row-adjacency graph is connected. Repeating them on rigid fiber copies introduces no new high equation. A locally disjoint list can still fail this high-bit condition.

Conversely, take a satisfying logical valuation and choose either \(u_R\). The high equations have \(2^3\) solutions at each gate. Along each wire choose one passive high bit in its first module. Its other passive high follows from the module's even parity, and each subsequent module inherits one passive value from its predecessor, fixing its other value. These choices satisfy both raw sites at every seam. Their complete signed error list uses one row in each of \(16G\) crossing groups and no clean rows, hence is site-disjoint. The address at each crossing gives every pairwise difference of its three incident module bits. The four types connect all gate modules to the reference. Thus a list uniquely recovers every logical wire value and the only remaining common twin-bit choice is \(u_R\). All raw realizations arise by the construction, giving exactly \(2^{3G+v+1}\) per realizable list. This argument also excludes spurious matching words on arbitrary unsatisfied gate networks.

## Actual literal signs and the public word

Use mask bit zero for the first shore, bit one for the second and bit two for the third. At each fixed address \(t\), the four copies of a crossing type take each corner of the required parity exactly once. In copy order \(0,1,2,3\) the masks are \((0,3,5,6)\) for \(b_t=1\) and \((7,1,2,4)\) for \(b_t=0\). For every clean module assign the 72 groups to four batches of eighteen, using respectively the odd masks \(2,1,4,7\). A given group uses that same mask at all four twin addresses.

The public word sets both twins of the first-shore fiber of every crossing of copy index zero to one. All its other raw bits are zero. Each copy-zero crossing therefore reads raw mask 1 at every address and forbids only 0 or 7 there. The other three copies read 0 and forbid nonzero masks. In a module exporting on the first shore, only two of its nine first-shore coordinates are changed. Each appears in eight clean groups. Order the at most sixteen affected groups first in the batch with corner 2, and fill the batch to eighteen from the other groups. No glued passive site is changed. In every affected clean row the literal truth mask is \(1\mathbin{\mathsf{xor}}2=3\); all unaffected rows read zero and forbid an odd mask. Thus the public word has zero ordinary loss for any gate circuit. It lifts to zero in both original physical printers. Its clean projected likelihood is at least that of a matching raw word whenever \(H_2\ge H_1\): per affected row the public word replaces the all-zero pattern's one true literal by two. The uniform parity-corner batches give that all-zero pattern exactly the matching clean likelihood.

Each orbit of four corners of the same parity, tested against one fixed raw triple, gives either three truth masks of weight one and one of weight three, or one of weight zero and three of weight two. A matching's clean module gives 18 complete orbits at each of four addresses, all of the first kind. Every original crossing type gives one orbit at each address. Exactly one orbit there has even literal truth. Thus there are \(432G+12G=444G\) odd-truth orbits and \(4G\) even-truth orbits. This proves the histogram. Any matching raw word has ordinary loss exactly \(4G\), below the source verifier cutoff \(3s/32=168G\). No matching raw word is itself perfect on this print. The publicly available ordinary perfect word and a feasible matching word (when supplied on the guarded family) are distinct.

For a clause with \(j\) true literals let \(H_j\) denote the fixed-anchor private contraction before multiplying by the two choices for its closing pad. The sum over all other physical sites at fixed raw matching word and fixed value of the common anchor is therefore
\[
 2^s H_0^{4G} H_1^{1332G} H_2^{12G} H_3^{444G}.
\]
The other anchor value gives the identical mass, and summing it adds a factor of two. The formula holds separately for both printers, including at \(t=2^{-256}\). At \(t=0\) the full finite-temperature conditioning has zero mass for \(G>0\). The exact minimum over private completions at any fixed matching raw word is \(4G\) at either fixed anchor. No extra constraints or auxiliary choices of the literal signs are required.

## Reproduction

~~~sh
python3 -B experiments/check_flat_literal_corners_on_matching_gates.py
~~~

The checker eliminates the actual received equations of the nine-coordinate module, checks disjoint raw supports even for rejected wire valuations, and examines every raw matching word on one AND gate and one NAND gate. It also checks the guarded circuit's designated signed row under the actual source and scores full native best completions of the public and supplied matching words. The single-gate checks cover 2,048 raw words across eight feasible lists. The two 17,920-row guards have seven lists with six selected tags and one list with none. The checks score 3,153,920 literal printed rows in total. A one-gate polarity switch on a two-gate network changes exactly sixteen signed rows on identical raw scopes. The local verification enumerates all 147,456 private fillings of the two clause printers at both fixed anchor values and compares their exact sums at two positive temperatures. [Independent checker](../experiments/check_flat_literal_corners_on_matching_gates.py)
