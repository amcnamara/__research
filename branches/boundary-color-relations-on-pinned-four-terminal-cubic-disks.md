# Which four-terminal color relations can a pinned cubic disk realize?

A simple plane cubic disk with four cyclically ordered dangling edges and pins forbidding color 2 realizes exactly one of **1,280 distinct supports** on the boundary colors \(0,1,2\). Every one has a construction with at most 30 internal vertices. Projecting to membership in the distinguished matching gives **every subset of the eight even binary words**. In particular two independent membership bits can cross at four single terminals. A crossing that transmits all three actual colors admits additional colorings that change the perfect-word decision, even on a pinned triangular prism. The previous planar SAT reduction used paired occurrences to control these phases. [Planar decision and legal reference](planar-hardness-of-pinned-even-factors-on-cubic-permissions.md)

## Necessary boundary conditions

The colors are the nonzero vectors of \(\mathbb F_2^2\). Summing at all internal vertices gives zero on the boundary. Thus the four letters have even multiplicities, allowing 21 words. Global interchange of colors 0 and 1 preserves all pins, pairing the words into eleven orbits including the singleton 2222. Seven orbits have some color 2. In the all-active sector denote by \(A,B,C,D\) the counts per specified word in the respective orbits
\[
          0000,\quad 0011,\quad 0101,\quad 0110 .
\]
Each orbit also contains its bitwise complement.

**Lemma.** With arbitrary nonnegative weights depending only on the distinguished matching, the all-active counts satisfy
\[
                           A+C=B+D .
\]

Fix a complete distinguished matching and erase it. In the all-active sector the remaining components are cycles and two paths pairing the four terminals. A closed odd cycle contributes zero. The two paths are disjoint, so their endpoint pairs are either \(01,23\) or \(03,12\) in cyclic position numbering. Each path can be independently alternated. The closed even cycles contribute the same factor for every choice of boundary phases. Since the four colors sum to zero, the endpoints have equal colors on both paths or have opposite colors on both. For either pairing and either parity the induced four words consist of one orbit from \(\{A,C\}\) and one from \(\{B,D\}\), with equal multiplicities. Summing over the fixed matchings proves the equation. This uses the standard planar Kempe-chain counting argument. Dvořák and Lidický treat the cone of boundary extension counts for unpinned near-cubic graphs. Internal pins here distinguish the matching color while preserving switches between the other two. [Dvořák and Lidický, *Coloring count cones of planar graphs*](https://doi.org/10.1002/jgt.22767)

Consequently the all-active support is empty, or it occupies at least one of \(A,C\) and at least one of \(B,D\). This gives \(1+3\cdot3=10\) possibilities. The other seven orbits give an upper bound \(10\cdot2^7=1,280\). Membership on the boundary has an even number of distinguished edges. With two such edges, the other two must have the same active color, giving one orbit for each choice of their positions.

## Sufficiency by finite construction

Use four plane seeds, each with distinct cofacial terminals. The first is the square, in order \(0,1,2,3\). The remaining three have the following explicit internal edges. The numbers in the last column specify the cyclic boundary.

| Seed | Internal edges in lexicographic order | Ports |
|---|---|---|
| Cube | 23, 26, 35, 45, 47, 56, 67 | 4,3,2,7 |
| Pentagonal prism, rim puncture | 23, 27, 34, 38, 49, 56, 59, 67, 78, 89 | 5,4,2,6 |
| Pentagonal prism, crossbar puncture | 12, 16, 23, 27, 34, 38, 49, 67, 78, 89 | 4,1,6,9 |

The two digits in a seed edge give its two vertices. In the square order the internal edges lexicographically as well. For a seed with \(e\) edges try every \(e\)-bit mask of edges allowed to carry color 2. For fixed pins, enumerate the colorings by the matching and path recurrence of the first paper. This gives \(16+128+1024+1024=2192\) seed pin lists.

Represent a boundary \(a,b,c,d\) by the Boolean matrix entry from \((a,b)\) to \((d,c)\). Joining two disks by two uncrossed edges in series is Boolean matrix multiplication. Dihedral permutations of the four terminals correspond to rotating or reflecting a disk. Every join remains simple and connected, and the outside terminals stay distinct and cofacial. A support obtained more than once needs only one representative. The following exact recurrence stores a construction for each support. Here \(R_j\) contains the supports first reached at size \(j\).

1. At each even \(j=4,6,\ldots,30\), enter the seed masks on \(j\) vertices and their dihedral images.
2. For each even \(i\) from 4 through \(j-4\), take every \(L\in R_i\) and \(R\in R_{j-i}\). Enter all dihedral images of their Boolean product.
3. Record a support only at its first entry. Store both children and the boundary permutation for later physical reconstruction.

Working in increasing order is valid since replacing a constituent by a smaller disk with the same support preserves every downstream Boolean product. The finite trace is

| Internal vertices | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| New supports | 16 | 65 | 140 | 147 | 233 | 166 | 181 | 101 | 102 | 75 | 36 | 10 | 6 | 2 |

The sum attains the upper bound and the recorded supports agree individually with its explicit list. These sizes are minimal within this specified four-seed series construction. To check the arithmetic independently, expand all 1,280 recipes into graphs, attach a wheel outside the four terminals to check their order, and ask a Boolean solver for a proper coloring at each of the \(3^4\) boundary assignments. Of the 103,680 decisions, 14,464 were SAT. Every nonempty support gave an explicit physical coloring. Propagating integer counts instead of Boolean support also verified the exact Kempe identity on every seed pin list and all assembled disks. [Executable synthesis](../experiments/planar_four_terminal_coloring_relations.py) · [Independent physical solver and certificates](../experiments/check_planar_four_terminal_coloring_relations.py)

For an arbitrary subset of the eight even membership words, enable precisely the desired mixed and all-2 orbits. Choose an allowed nonempty all-active support if membership 0000 is wanted, and the empty all-active support otherwise. The theorem realizes the resulting relation. The dodecahedral three-port replacement can be applied vertex by vertex, preserving every fixed colored boundary parsimoniously. When closing or connecting disks, its common ordinary matching uses every inter-block edge and the eight internal reserve edges in each block. Thus the ordinary legal factor is available even if the fully colored relation is empty. [Common legal factor and three-port tables](three-edge-cuts-and-girth-five-in-pinned-cubic-completions.md)

## What a crossover preserves

Crossed membership means that positions 0 and 2 agree on membership and positions 1 and 3 agree. Its Boolean support is \(\{0,5,10,15\}\) using bit \(i\) for terminal \(i\). Exactly nine named-color supports project to this relation, one for each nonempty all-active support. On mixed membership the actual colors are forced to cross too, since the two active legs must have the same color. An 18-site eight-pin example has counts \((A,B,C,D)=(0,0,2,2)\), one extension on each mixed word and eight extensions on 2222. To construct it, take the cube with allowed-edge mask 49, then the unrestricted square, then the rim puncture with mask 250 after rotating its ports left three places. Join in this order. Mask bits index the internal edges from zero.

For complete transmission of named colors, the disk must admit each of the nine \((a,b,a,b)\). In particular \(A,C>0\), so at least one of \(B,D\) is positive. Each extra orbit gives two wrong words. Exactly three of the nine membership-crossover supports contain all nine true transmissions. Two attain the lower bound of two additional words, and the third has four. To build the first 26-site example, rotate the 18-site disk one place left and prepend the crossbar puncture with allowed mask 235. Rotating the resulting disk by one place gives the other example. Both have twelve pins. Their count quadruples are \((2,0,2,4)\) and \((2,4,2,0)\). A 30-site disk has \((2,4,6,4)\). Each count refers to one specified word. The 30-site construction accepts every all-active word with even multiplicities.

**A NO instance becomes YES after two crossings.** In the triangular prism require every edge of both triangular rims to be active. The remaining three spokes are the only possible distinguished matching. Its complementary factor consists of two odd triangles. Take one edge from each triangle, opposite in a common quadrilateral face. Draw a detour of the first across the second and back, introducing two crossings. Replace both by cofacial four-leg disks, keeping all original rim segments pinned. If each disk admits the nine true transmissions, the first also admits a spurious all-active word \((u,v,1-u,1-v)\). Choose that word at the first crossing and the true transmission at the second. Each original triangle now sees opposite colors at the two ends of its replaced edge. The other two rim edges can alternate through the third vertex, and every spoke receives 2. The two disk interiors extend by their boundary assumptions. This works for any such two disks, including different ones. It gives a passing completed planarized host although the original pinned prism has none. The three explicit supports yielded eight complete words, all perfect, over a total of 393,198,528 registered native rows. The obstruction concerns a direct local substitution of crossings on single physical edges. The paired-incidence SAT reduction has its own proof. [Explicit prism joins and literal scores](../experiments/check_planar_four_terminal_coloring_relations.py)

## Two sampling conventions on the same disk

First draw the joint all-active law by weighting each coloring by any nonnegative function of its distinguished matching. Assume \(A+C>0\). Its probability of a correct crossed boundary is exactly \(1/2\). Against the ideal law obtained by taking \(a,b\) independent fair bits and outputting \((a,b,a,b)\), the total variation distance equals \(1/2\). Indeed every ideal atom has mass \(1/4\), and every actual atom on that support has mass at most \(1/4\). When \(A,C>0\), the raw second moment of the ideal-to-actual likelihood is
\[
                       \frac{(A+C)^2}{2AC}\ \geq\ 2 .
\]
The two 26-site disks attain 2. Positive combinations of unnormalized disk tables preserve the identity.

Now prescribe the two incoming colors, choose a random layout independently of them, and sample its coloring law conditional on those inputs, normalizing separately on each chosen layout. Count failure to extend as failure. For a fixed disk, the success probabilities on equal and on distinct active inputs are bounded above by \(A/(A+B)\) and \(C/(C+D)\), respectively, with zero when the corresponding numerator vanishes. Other output colors can only increase the denominators. By the identity one of these two success rates is at most \(1/2\). Their average is at most \(3/4\), which also bounds the worst-input success of every randomized choice of disk.

The supremum \(3/4\) is sharp with positive edge activities, and fixed finite layouts can approach it on all nine inputs. Choose the two 26-site orientations fairly. Their all-active sector has just two distinct internal matchings, each with two extensions per listed orbit, and they differ in two edges on each side. Give distinguished edges in a favored matching weight one and the other internal distinguished edges weight \(1/k\). In the disk with \(D=0\) favor the matching realizing \(A\), and in the other disk favor the one realizing \(C\). Their all-active contributions then have relative weight \(k^{-2}\). In the first orientation distinct active inputs pass with certainty and equal ones with probability \(1/(2+k^{-2})\). The second orientation interchanges these rates. Consequently each active input passes with probability
\[
                       \frac{3k^2+1}{4k^2+2},
\]
and inputs involving 2 pass with certainty. At \(k=64\) the rate is \(12289/16386\). This conditioning model samples a finite known disk for a given input. The full joint coloring law, the support classification, and the original global perfect-word problem have the scopes specified above.
