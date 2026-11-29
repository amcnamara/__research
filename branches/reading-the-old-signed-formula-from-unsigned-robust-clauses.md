# Reading the old signed formula from unsigned robust clauses

On either side-thirteen robust reprint, the **unsigned microscopic clause scopes with multiplicity determine the entire original signed proper ternary formula**, up to variable renaming and clause and literal order. The inverse runs in deterministic polynomial time in the received length. All legal reference and wire routings are allowed. No gate labels, colors, source positions, polarity key or grouping of printed clauses are supplied. Repeated old clauses retain their multiplicities. The output includes the original gate count \(G\), parity-row count \(s\), microscopic clause count \(N\), and printer choice. [Numbered printer](numbered-decoder-loss-on-the-side-thirteen-lift.md) · [Executable inverse](../experiments/recover_old_clauses_from_robust_reprints.py)

As a consequence the latent mean failed-clause fraction on every legal signed realization of an unsigned print has a common \(2^{-26}\) estimator in polynomial time with a SAT oracle. Conversely a uniform bounded-error quantum estimator at this precision from the unsigned scopes alone implies SAT in BQP. On the growing opposite pair whose complete signed vertex colors agree, an input-certified estimator attains the precision deterministically **without** an oracle. [Full energy gap and calibration](the-unconditioned-energy-of-an-unordered-robust-reprint.md) · [Stable-color obstruction](stable-signed-colors-on-the-anonymous-robust-reprint.md)

## From received scopes to raw edges

Count occurrences of each site after discarding its signs. Private sites have degree at most 12, as seen directly in the 19- and 25-row templates. A raw twin site belongs to two even addresses per incident base group, each with four ordinary reprint clauses using that site three times. Its degree is \(24d\), with \(d\in\{4,5,12,16,24\}\). The common anchor has degree eight or ten per ordinary reprint clause. Since \(s\ge496G\) and \(G\ge2\), its degree exceeds 576. These ranges recover the private sites, every raw site and the unique anchor.

Join two private sites if they occur together in any received clause. A block is connected in this graph. The three successive target sites link along the junction, every right endpoint meets its target, every single-use helper meets its right endpoint, and the final pad meets the last target. Each decoration meets a target. No two blocks share a private site. Each component therefore recovers one block, its three raw contacts and the choice of printer from its size 10 or 13. On retaining signs, all occurrences of a raw site in that block carry the same sign, but the inverse only takes the three names.

Each parity-row scope occurs in four private blocks. Distinct even addresses give distinct triples of raw names. Within a clean module the ordered group is determined by any two of its three coordinates. Two different clean modules meet in at most one twin fiber. A crossing uses three gate modules and its active coordinates occur in only one crossing each. Thus distinct parity rows have distinct unordered scopes. Keep one copy of each such scope and join every pair of its raw sites. This raw primal graph contains the complete bipartite graph between the two twin fibers of every base edge, since each choice of those two bits extends to one even address.

## Recovering wires and gate modules

Within a clean module of side \(q=5\) or \(13\), any two coordinates on different shores are neighbors exactly when their indices differ. This follows from the group law \(c=2b-a\bmod q\), with \(a\ne b\) and \(2\) invertible. Hence a clean raw edge has at least \(2(q-2)\ge6\) common raw neighbors on the third shore. The ends of a crossing edge lie in distinct gate modules, on active coordinates that belong to no hub seam. Each end's only neighbors outside its module belong to this one crossing. Two gate modules have no common raw names. A crossing edge consequently has **exactly two** common raw neighbors, the two twins in the third gate module. This test works before identifying any twin pairs.

Delete the crossing edges. Components of the remaining graph are precisely logical wires. Every gate module attaches once to its own occurrence hub, every clean module is connected including its twin sites, and the hubs of a wire are joined by its connected MGG graph. The shear maps with and without the unit offset generate unit motion in both coordinates. The reference is one such component even when it has fixed seams under a symmetry.

For a raw crossing site \(u\), write \(D(u)\) for its neighbors after deletion. The set of 30 names in its gate module equals
\[
 \{u\}\cup D(u)\cup\{v:|D(u)\cap D(v)|\ge3\}.
\]
Every other site in the module is adjacent to \(u\) or has at least six common clean neighbors with it. Every two-step path to an outside site must pass through its one passive attachment, which has only two twin names. Every gate module has active crossing sites, and the resulting modules are disjoint. Project the crossing triangles onto these modules. Each connected component of the projected graph is a six-module gate. The four crossing triples use positions \((i,2+j,4+(i\oplus j))\), \(i,j\in\{0,1\}\). Each module therefore has a unique opposite module in its gate, recognizable as its only other nonneighbor. [Crossing layout and clean groups](../experiments/boolean_gates_in_four_lift_matchings.py)

## Reading the old literal signs

The number of gate modules in a wire component equals its number of occurrences in the gate list. The reference has \(2G+2m\ge6m\) of them. An old variable has at most \(2m\) by properness, and each derived nonreference wire has three. Thus the maximum is unique. The three opposite pairs of a gate carry wire pairs \(\{0,x\},\{0,y\},\{z,z\}\). Inputs \(x,y\) are nonreference, so the repeated pair identifies the output, including a final gate with output zero. Every other output has one definition.

Equal input wires occur exactly at the gates forming the complement of an old variable. Indeed properness prevents the subsequent binary product of the first two false-literal indicators from having equal inputs, and the fresh intermediate differs from the final third indicator. Every final gate has one input from this binary product and its other input is the third false-literal indicator. Follow the three indicators. An undefined input wire \(x\) gives negative literal \(-x\), whose false indicator is \(x\). A repeated-input definition gives positive literal \(+x\), whose false indicator is \(1-x\). Each final gate contributes one old clause. This recovers the signed multiset using only unsigned incidences. [Original clause compiler](../experiments/robust_matching_repairs_on_four_row_lifts.py)

The private pass uses a union-find structure and linear storage. The raw graph has degree at most 96 because a base fiber can meet at most two side-thirteen modules, each with 24 neighboring fibers, and a crossing-active gate coordinate has just two extra neighboring fibers. Component and common-neighbor operations thus take linear work after construction at fixed side. Integer sorting, deterministic dictionaries or direct addressing after name compression give polynomial total bit cost. The guarantee is for legal prints of nonempty proper formulas. The latent-energy guarantee concerns signed outputs of the two original printers under their permitted scramblings.

For old minimum \(v\) the minimum number of failed microscopic clauses is \(4G+2v\). The previous uniform thermal comparison puts the mean \(e\) within \(2^{-27}\) of \((4G+2v)/N\). All these parameters have now been recovered, apart from the unrestricted old optimization. A SAT oracle finds \(v\) using logarithmically many threshold queries. In the other direction the gap reduction can erase the signs and still call a proposed unsigned-scope estimator using its known margin. This proves the unsigned input equivalence for the actual \(2^{-26}\) energy accuracy. The unrestricted estimator is open, as are both implications from the external premise \(P=\mathrm{BQP}\).

## An input-certified estimate on the stable-color obstruction

The inverse permits an upper and lower old-loss certificate without recognizing a Walsh matrix or its sheet labels. Select the at most four old sites of maximum occurrence on the two-sheet family. The remaining two sites in each old clause are its low-degree ports. Solve the signed binary equations asking their **literal values** to differ. A consistent solution gives an actual perfect old word, verified on all clauses. On the growing YES family these equations are consistent. On the far NO family they are inconsistent. For an inconsistent system enumerate the at most sixteen assignments to the four high sites. Verify bipartiteness of the free pair graph and discard the clauses already satisfied by their fixed literal.

On each free component the actual surviving binary rows have loss
\[
 4V=M+\alpha^\mathsf{T}X+\beta^\mathsf{T}Y+X^\mathsf{T}AY,
\]
where \(X,Y\) are signs, \(M\) is the active row count, and the coefficients are the literal sign sums, including repeated pairs. If the matrix has dimensions \(a,b\), an integer bound on the magnitude of its bilinear term is
\[
 K(A)=\left\lfloor\sqrt{ab\,\max_i\sum_j |(AA^\mathsf{T})_{ij}|}\right\rfloor .
\]
This follows from the Euclidean operator norm and the maximum row-sum bound for the symmetric Gram matrix. If each unary vector has its support at one site, their indices specify a matrix coordinate \(ij\). Include \(1+K(A+E_{ij})\) and \(1+K(A-E_{ij})\) in the minimum of the bounds, since either unit change costs at most one on any sign pair. Subtract that minimum and both unary one-norms from \(M\), divide by four, round up and truncate at zero.

For an upper bound take independent fair \(X\), then choose each \(Y_j\) optimally. This gives
\[
 U=\left\lfloor\frac{M-\sum_j\mathbb E|\beta_j+\sum_i A_{ij}X_i|}{4}\right\rfloor.
\]
Integer convolution computes these expectations exactly, since the sum of the coefficient magnitudes is at most the number of rows. Sum the component bounds at each pin assignment and take separate minima over assignments. Every returned interval \([l,u]\) contains the true optimum on any validated pinned bipartite input. The corresponding thermal interval is
\[
 \left[\frac{4G+2l}{N},\
 \frac{4G+2u}{N}+\frac{2(m+4u/3)}{497N}
       +\frac{2^{-123}}{4a_0}+8192\,2^{-256}\right],
 \qquad a_0\in\{19,25\}.
\]
The length gives a directly checkable accuracy certificate. [Thermal comparison](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [Related one-shore rounding](rounding-one-shore-after-literal-majority-pins.md)

For completeness the certificate succeeds for **every** \(h\ge32\) in the growing obstruction, with no label advice. The two free shores on a straight NO sheet have \(2h\) sites each. With any high pin, before the single twist, the base identity \(V=h^2+w u^\mathsf{T}H v\) gives zero unary coefficients and \(A=wH\otimes\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)\) in the displayed sign convention, \(|w|\le1\). Its Gram absolute row sums are \(4hw^2\). The twist changes at most one surviving binary row per sheet. When it changes one, the only two nonzero unaries identify its two endpoints. The unit correction restores the straight matrix within the test. The change in \(M\), two unary terms and scalar correction cost at most four in \(4V\). This proves \(l\ge2(h^2-h\sqrt h-1)\) even for the computed relaxation. If some coordinates have no surviving rows, restricting the straight matrix and the displayed test to the actual rows preserves this bound. In the nonzero straight case every matrix entry has absolute value one and changing one row leaves every site incident. For \(w=0\) the straight matrix is zero.

Choose opposite high values on the two base \(C\) sites and use the same pair on both sheets. The defect changes no residual row and \(|w|=1\). Each column sum has the law of a sum of \(2h\) fair signs, whose expected absolute value is \(2h\binom{2h}{h}/4^h\ge\sqrt h\). Telescoping the binomial sum gives the identity. The lower bound follows by induction from \(h=1\), since \((2h+1)/(2h+2)\ge\sqrt{h/(h+1)}\). Hence \(u\le2(h^2-h\sqrt h/2)\). With \(m=16h^2,\ G=7m/2,\ N\ge76\cdot4240G\), the half-width is bounded by
\[
 \frac{1/(16\sqrt h)+1/(8h^2)+7/(6\cdot497)}{76\cdot4240\cdot7/2}
 +\frac{2^{-123}}{152}+4096\,2^{-256}<2^{-26}.
\]
The YES width is smaller. The algorithm uses the received clauses throughout. The Walsh calculation proves coverage of the whole family. [Growing pair and its original signs](stable-signed-colors-on-the-anonymous-robust-reprint.md)

The interpreted clause-to-site signs also have a description by joint ordered-pair colors. Logarithmically many rounds suffice to price the preceding growing family. [Pair operations and finite controls](ordered-pair-colors-read-the-anonymous-cover-energy.md)

With the signed microscopic clauses available, one can convert actual words in both directions. Every old word has an attaining completion under either anchor, and every supplied physical word rounds within the sharp numbered bound. [Assignment maps](attaining-and-rounding-words-in-the-received-robust-names.md)

## Reproduction

~~~sh
python3.13 -B experiments/check_recover_old_clauses_from_robust_reprints.py --full-matched
~~~

The driver regenerates native clauses in a permutation that interleaves private blocks, permutes names and local literal order, switches signs, and can erase all signs. The fast emitter is checked against the literal printer. The small streamed outputs contain 834,176 and 2,507,200 clauses. Raw checks cover 761,920 address triples including all eight old sign choices, duplicate clauses and the matched 16-clause sources. The spectral and pin checks exhaust 80,000 finite words. At \(h=32\) the computed radii on NO are below \(0.6450\) and \(0.4902\) times the allowed error on the two printers. At \(h=64\) they are below \(0.4900\) and \(0.3724\). All four complete unsigned 16-clause fixtures were streamed and inverted, covering 94,561,280 microscopic rows. At orders 32 and 64 the checks used the exact inverse theorem and literal gate inventories in place of expanding tens of billions of clauses. [Executable controls](../experiments/check_recover_old_clauses_from_robust_reprints.py)
