# Fixed counting width on every anonymous robust reprint

There is an absolute \(K\) such that two legal anonymous side-thirteen robust reprints equivalent in \(C^K\) have isomorphic old signed proper CNFs. The statement covers both printers, every reference side \(q\), arbitrary occurrence order, all legal port routings and repeated clauses. In particular **no** choice of these layouts transfers old counting indistinguishability of opposite-promise inputs for every fixed width. The argument supplies distinguishing formulas of unrestricted length. Finding a passing old word or estimating its optimum on unrestricted sources remains open. [Physical incidence interpretation](ordered-pair-colors-read-the-anonymous-cover-energy.md) · [Original counting-logic gap and the numerical-order test](the-reference-hub-test-on-a-counting-logic-gap-pair.md)

The new step locates coordinate lines in the simple synchronization graph even when neither of their two steps is a unit. On side 143 the earlier relation recovers five points on the row at 110 from its origin. The new relation recovers all 143. Small variable bounds on prime sides, the divisor-dependent bound, and the explicit order-two discriminator for a selected layout remain available. [Prime-side bound](individualizing-the-physical-reference-on-prime-power-sides.md) · [Divisor bound and the five-point instance](counting-width-on-reference-hubs-of-arbitrary-side.md)

The complete profile bound requires at most $O(\log N)$ counting rounds. The common-matrix lower bound gives growing depth even on a pair with linear stable old width. [Round upper](round-bounds-for-the-anonymous-reference-inverter-test.md) · [Common-matrix lower](growing-physical-rounds-on-a-single-counting-equivalent-xor-matrix.md)

There is also a uniform FPC transduction. Opposite reference occurrences distinguish each old operand and the complete reference chart family has bounded cardinality. This gives the polynomial-time capture statement for old queries on these prints. [Ordered old formula](an-ordered-old-formula-from-the-anonymous-physical-reference.md)

## Pure classes from corners of four-cycles

Work on the recovered graph on \((\mathbb Z/q)^2\). Each coordinate line at index \(t\) has steps \(\pm a,\pm b\), where \(a=2t,\ b=2t+1\bmod q\). Each vertex has at most four genuine edges in each orientation. At a vertex \(v\) with eight neighbors form an auxiliary graph on its incident edges. Join \(vu,vw\) when \(u,w\) have a common neighbor other than \(v\). This means the edges form a corner of a simple four-cycle.

The four incident horizontal edges are connected in this auxiliary graph. Each signed \(a\)-step makes a genuine parallelogram with each signed \(b\)-step because the four neighbors on the line are distinct. The four vertical edges are connected for the same reason. If the auxiliary graph has exactly two components, they are precisely the two true directions. Call such a vertex good. Relate two undirected edges when they belong to the same component at a good vertex, then close transitively. Every resulting class consists of connected edges in a single true line. A class of one edge also has this property.

For each class start with its endpoints. Repeatedly include any vertex having at least two **distinct** neighbors already included. The entire set remains in one true line. Outside a horizontal line, the only possible neighbor on it is the point at the same horizontal coordinate, and likewise for a vertical line. Define \(R\) by the diagonal and membership of both vertices in one completed set. Every \(R\)-pair is collinear, including on the smallest exceptional lines.

Fix a horizontal line with four true neighbors per point within the line. It contains at most \(C=268\) vertices that are not good. Intrinsic degree below four on a perpendicular line requires one of \(4x=0,\ 4x+2=0,\ 4x+1=0\bmod q\). These account for at most 12 columns. At a site of total degree eight, failure requires a corner linking the two orientations. Its four-cycle is a true rectangle. Indeed a mixed four-cycle has exactly two moves in each coordinate and the horizontal and vertical moves must alternate to be simple. Write its horizontal displacement as \(h\), its other row as \(t'\), and its vertical displacement as \(t'-t\). There are at most four choices of \(h\). For each, \(t'\) satisfies \(h=\pm2t'\) or \(h=\pm(2t'+1)\), giving at most eight choices even at a mixed modulus. For each remaining displacement there are at most eight possible column indices \(x\) satisfying the analogous step condition. This bounds the number of affected columns by \(12+4\cdot8\cdot8=268\). The same estimate holds vertically.

## Overlapping boxes in a cyclic line

Let \(r=C+1\), \(L=4r\). Call a line index regular when
\[
  ia+jb\ne0\bmod q\quad
  \text{for all }(i,j)\ne(0,0),\quad |i|+|j|\le L.
\]
It has four distinct line neighbors. For every site \(v\) in it the square
\[
  B_v=\{v+ia+jb : -r\le i,j\le r\}
\]
has \((2r+1)^2\) distinct sites. Use the ordinary unit lattice edges inside this box, which are actual steps on the printed line. At most \(C\) of its horizontal lattice rows, and at most \(C\) of its vertical lattice columns, contain any of the unusable stars. The union \(S_v\) of all the completely good rows and completely good columns in the box is connected. Every clean row meets every clean column, and at least one of each exists. At most \(C^2\) sites of \(B_v\) lie outside \(S_v\). All edges of this connected union are in a single pure class, since the incident edges of the same true orientation at each good site join there.

When \(v,w\) are neighbors by a line step, their boxes share at least \(2r(2r+1)\) sites, by the overlap of the two coordinate windows. Thus \(S_v,S_w\) share at least \(2r(2r+1)-2C^2>0\) good sites. At a shared good site the two unions' incident edges belong to the same class. As \(a,b\) generate the group, all these clean unions on the line belong to **one** class.

For each \(v\) choose a completely good row with negative lattice ordinate and a completely good column with negative lattice abscissa in \(B_v\). There are \(r>C\) negative choices on each axis. Those two segments already belong to the class's endpoint set. In the rectangle from their intersection to the center, every remaining site can be reached from its left and lower neighbors. These are distinct because the box is injective. At most \(2r\) parallel rounds of the two-neighbor rule therefore include \(v\). The same class covers the full line after completion. Consequently all pairs on every regular line belong to \(R\). This argument allows all the unusable stars to be adversarially clustered. It also applies with \(C\) replaced by the actual number of unusable stars on an individual four-neighbor line when its smaller box is injective.

## A constant number of exceptional coordinates at every modulus

If \(q>L\), a failed regularity test gives
\[
   2(i+j)t=-j\bmod q .
\]
The case \(i+j=0\) would force \(j=0\), hence \(i=j=0\). Each other pair permits at most \(2|i+j|\le2L\) indices. Thus \(E\), the set of nonregular line indices, has size at most \(M=2L(2L+1)^2\), independently of \(q\) and its prime factors. For \(q\le M+2\) one may name all hubs directly with a bounded tuple. Assume henceforth \(q>M+2\), so there are at least two regular indices.

Take the two coordinate axes at index one. On each, mark an edge of step two at each starting residue modulo \(\gcd(3,q)\), and one of step three at each starting residue modulo \(\gcd(2,q)\). Their opposite-edge classes contain all edges of that line, and their union's component at its marked start is exactly the line. Two oriented adjacent coordinate values on each axis then name the whole axis by the two- and three-walk test for the circulant with steps \(\pm2,\pm3\). The four ordered endpoints and at most ten seed edges cost at most 24 hub parameters. [All-side axis certificate](counting-width-on-reference-hubs-of-arbitrary-side.md) · [Unit-cycle test](individualizing-the-physical-reference-on-prime-power-sides.md)

Every regular-by-regular point \((x,y)\) is recovered by intersecting the \(R\)-neighborhoods of \((x,1),(1,y)\) and removing the axis center off the axes. Indeed every related pair shares a coordinate and both intended lines are entirely related. Two recovered sites on each regular line similarly define its entire vertex set. Put \(D=E-E\). For a regular line with \(b,2b,a+b\notin D\) the previously unnamed sites lie at indices in \(E\). Among those still unnamed choose \(z\) with \(z+1\) named. The named \(z+b\) has only \(z\) as an unnamed neighbor inside the line because \(z+2b,z+a+b,z+1\) are already named. Each such unique neighbor receives a name by refinement. At most \(10M^2\) regular indices fail this peeling test, by the fiber sizes of the three affine maps. Write \(F\) for them. Only sites in \(E^2,\ E\times F,\ F\times E\) can now lack names. Supplying these costs at most \(M^2+20M^3\) extra parameters. On a given finite side the sharper choice of \(E\) omitting every line certified directly by the completed classes also works.

## Variable count and the physical output

Square-corner adjacency and its components on eight neighbors are fixed-arity relations. Edges are represented by pairs of hubs. Edge equivalence has a bounded-variable formula by unrolling connectivity or repeated squaring. The two-neighbor update holds the class representative fixed, uses two vertex witnesses, and substitutes the preceding stage's unary formula with the same fixed scratch pool. Iterating to the size of the graph suffices. These variable bounds are independent of the number of rounds. A hub can be represented by a pure raw literal with bounded-variable hub-equivalence and incidence tests. All distinctness assertions are taken modulo that equivalence when using literal representatives. [Physical hub representation](the-reference-hub-test-on-a-counting-logic-gap-pair.md)

After fixing a good tuple, every reference hub has a unary name. Each occupied hub attaches to an individual module, so it names its gate modulo the interpreted gate equivalence. Every old signed clause corresponds to a final gate. For each old signed incidence profile count the corresponding active literal representatives and divide by \(8(2n_++n_-)\), where \(n_+,n_-\) are its positive and negative occurrences. This gives the multiplicity of the represented old variables. A variable has at least one occurrence. The final gates retain repetitions of old clauses. [Signed incidence and multiplicity proof](individualizing-the-physical-reference-on-prime-power-sides.md)

For two structures, quantify the first structure's good tuple existentially, require that the hub names are exhaustive and unique modulo equivalence, that the named gates cover the old clauses with the specified identities, and that every profile has its specified count. The formulas use the absolute tuple budget plus a fixed scratch pool, regardless of their lengths. Any matching tuple on the second print gives an isomorphic old signed CNF. This proves the claim, including different permitted layouts on the two inputs. The Atserias–Dawar lower bound on the old structure therefore has no all-fixed-width transfer through this particular compiler. A separation against a different representation or a uniform optimization algorithm remains a distinct objective. [Atserias and Dawar, Theorem 9](https://doi.org/10.1093/logcom/exz022)

## Finite controls

~~~sh
python3.13 -B experiments/check_corner_classes_on_anonymous_reference_hubs.py
~~~

On twelve scrambled reference graphs the checker reconstructs all 99,053 hub names, verifies the orientation of 23,218 completed classes and compares the arithmetic inventory to the actual corner graphs at 95,944 sites. On side 143 it recovers every nondegenerate line. On side 36 twelve further degree-four lines fail direct class coverage, illustrating the need to allow exceptions. A separate cyclic-line computation runs 113 nonvacuous box certificates over 1,841,721 sites and fills 1,571 initially missing sites. On composite side \(5003\cdot5009=25{,}060{,}027\) both steps are nonunits; eight adjacent-box tests, including the full conservative radius and a clustered set of 268 defects, verify 1,019,518 overlapping clean vertices in total. Three original scrambled lifts recover 289 hubs, 32 old gates and six independently checked signed profiles from 529,168 raw parity triples each. [Corner relation](../experiments/corner_classes_on_anonymous_reference_hubs.py) · [Executable checks](../experiments/check_corner_classes_on_anonymous_reference_hubs.py)
