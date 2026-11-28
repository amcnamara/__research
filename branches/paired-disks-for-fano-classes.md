# Two planar disks realize any cost on four shared classes

Consider the printed Fano constructor on a planar class/component incidence graph with independently assignable participating classes and complement-symmetric cost tables of arity at most four. If two components use exactly the same four classes, their **total** cost has an exact planar zero-field Ising representation using their two existing disks. The construction is rational, uses at most one hidden sign per disk, and works in every common embedding. Thus only four-class sets occurring once need pay a disk replacement error. The constructor recovers the class signs by planar matching, then assigns the original packet exteriors and scores the actual rows. [Single-disk criterion and native reconstruction](four-class-fano-costs-in-a-planar-disk.md) · [Common-embedding optimizer](choosing-compatible-four-terminal-boundary-orders.md)

## The two-disk construction

The two component vertices and the four class vertices form a \(K_{2,4}\). The four paths between the component vertices have the same unoriented circular order at either end. Indeed, after cutting along one path the three others must respect their order in the resulting disk. A third component with the same four neighbors would contain a \(K_{3,3}\), so the two disks exhaust the copies of this class set. Other incident components can constrain the common embedding.

Use a single sign convention for the shared classes and list them in this circular order. Add the two exact component tables to obtain
\[
 T(s)=c+\sum_{i<j}J_{ij}s_i s_j+q\,s_1s_2s_3s_4,\qquad u=J_{13},\quad v=J_{24}.
\]
The single-disk theorem realizes any such table whose quartic coefficient is \(f(u,v)=\operatorname{sgn}(uv)\min(|u|,|v|)\). Split the crossing coefficients as
\[
 v_1=(v+q)/2,\qquad v_2=(v-q)/2,\qquad
 u_1=\max(|v_1|,u+|v_2|),\qquad u_2=u-u_1 .
\]
Now \(u_1\ge|v_1|\) and \(u_2\le-|v_2|\). This gives \(f(u_1,v_1)=v_1\) and \(f(u_2,v_2)=-v_2\), including ties and zeros. The second disk receives the table
\[
             T_2(s)=u_2s_1s_3+v_2s_2s_4-v_2s_1s_2s_3s_4 .
\]
Give the first disk \(T-T_2\), whose quartic coefficient is \(q+v_2=v_1\). Each disk satisfies its own criterion and their sum is exactly \(T\) at all sixteen boundaries. Signed local energies and an additive constant are allowed. The two hidden signs minimize independently conditional on the four class signs. The planar drawing follows the two original incidence disks and corridors, using reflection at a disk when needed.

Let \(D_{\rm single}\) be the minimum sum, over a common incidence embedding, of the disk errors \(|q-f(u,v)|\) of the four-class sets occurring just once. Give the paired components zero price in the rotation optimizer and **keep both vertices and all their edges in the incidence graph**. The existing \(O(v_{\rm scored}^2)\) partial-order tests suffice, apart from the initial and final embeddings. Insert the paired constructions after recovering the order. The sum of the true coherent tables and the minimized planar network now differ by at most \(D_{\rm single}\) at every coherent class assignment. If \(L\) is the planar minimum, the coherent optimum is at least \(L-D_{\rm single}\); the word recovered at a minimizing boundary has native loss at most \(L+D_{\rm single}\). In particular it attains the exact coherent optimum when \(D_{\rm single}=0\). This error prices the displayed construction. Further redistribution between different class sets is an open option.

## An auxiliary disk can supply the second copy

A second component with the zero table suffices for the same calculation. Add an auxiliary vertex adjacent to the four classes of each singleton quartet and test the resulting incidence graph for planarity. When this simultaneous augmentation is planar, use its embedding and apply the construction to all quartets. It gives an exact coherent minimizer even when the original cells have positive disk error in every embedding. The auxiliary vertices belong to the decoder. The native lift assigns the packet exteriors in the original printed instance.

On the published forced-rim example the augmented graph is an octahedron with four subdivided rim edges. Its auxiliary disk makes the exact planar minimum two. The native word attains two failed rows on all three tested labelings; the earlier one-disk decoder returned three. On the published cycle of \(k\ge3\) cells, doubling every cell gives a simple bipartite graph with \(4k\) vertices and \(8k\) edges, exceeding the planar upper bound \(8k-4\). The decoder then uses just the original paired scopes and the optimal remaining singleton bound, which is \(3/2\) on this family. The test of all auxiliary vertices leaves open the choice of a best proper subset when the full augmentation is nonplanar. [Forced-rim construction](four-class-fano-costs-in-a-planar-disk.md#a-plane-family-and-a-connected-obstruction) · [Cycle construction](choosing-compatible-four-terminal-boundary-orders.md#arbitrarily-long-rotation-constraints)

## What cancellation alone certifies

For comparison, keep the original nearest disk table separately at every component \(i\). Its signed residual, true minus disk, is \(r_i(o)\prod_{j\in S_i}s_j\), where \(S_i\) is its four-class set and \(r_i(o)=q_i-f(u_i(o),v_i(o))\). For an embedding \(E\) a uniform bound on the total residual is
\[
            A(E)=\sum_S\left|\sum_{i:S_i=S}r_i(o_i)\right|.
\]
This bound vanishes precisely when the total nearest-disk surrogate is exact on the entire cube of participating signs, by linear independence of the distinct parity characters. The minimum of \(A(E)\) is computable with the same oracle. For a repeated set assign one representative the rotation price equal to the absolute sum of its two signed residuals in that order. Their four labeled neighbors force the other cell's order. Keep that other cell in the incidence graph at price zero. All singleton prices are unchanged. This minimizes the displayed bound, which can exceed the actual maximum absolute residual when distinct parity characters cannot attain their preferred signs together. For every embedding the paired construction costs at most \(A(E)\), which in turn is at most the sum of the separate cell errors.

## Two printed comparisons with a forced common order

Use four main classes around a rim and one more class \(h_i\) at each rim arc \(i,i+1\) with cyclic indices. Each class has an eight-packet articulation bank on two original blocks, giving sixteen blocks and 3,648 native rows. For each central cell use three fresh packets of each main class. Join its \(0,2\) shores by a \(K_{3,3}\), its \(1,3\) shores by another \(K_{3,3}\), and add one bridge between the marked class-0 and class-1 sites. For a rim arc place one fresh packet of each of its two main classes on the size-two shore of a \(K_{2,3}\) and three packets of its helper class on the other shore. A conflicting full \(K_{2,3}\) costs one, while each proper conflict subgraph is a pseudoforest and costs zero. The rim cost therefore tests whether both main signs disagree with the helper. It is nonconstant, and for any main signs one can choose a helper with zero loss. Each main bank uses \(3+3+1+1=8\) packets. [Packet construction and literal checks](../experiments/cancelling_shared_fano_disk_errors.py)

The four rim arcs give a cycle through the four main classes. Its spokes to either central cell force the rim's circular order in every embedding, so both central cells see \(02,13\) as their crossing pairs. The published table of a bridged cell has \(q=1/8\) and \(u=v=-13/8\), hence signed residual \(-3/2\). Flipping the gauge of class 0 in one cell reverses its residual. All three comparisons below use the forced order. [Bridged table in failed-row units](four-class-fano-costs-in-a-planar-disk.md#a-plane-family-and-a-connected-obstruction)

| Gauge of the second cell | Separate errors | Combined signed bound | Paired-disk bound | Native optimum |
| --- | ---: | ---: | ---: | ---: |
| One class reversed | 3 | 0 | 0 | 3 |
| Same as first cell | 3 | 3 | 0 | 0 |

In the reversed case the two cells prefer opposite parities for the \(02\) pair, so at least one fully conflicting \(K_{3,3}\) costs three. With all main signs equal the other pair can agree and the bridge adds no loss; choose the helpers to clear the rim. An inconsistent participating articulation has a mixed quartet and at least three distinct failed packet rows. If all participating classes are consistent their original packet costs already give the same lower bound. Thus three is also the unrestricted native minimum on this fixture. In the agreeing case all main and helper signs may agree, giving a perfect word. In its original labeling the separate nearest-disk decoder returns six failed rows, attaining its \(2D\) excess. The paired construction recovers a perfect word. A change of labels can change the older decoder's tie choice. [Mixed-quartet lower bound](high-load-port-choices-on-the-fano-chain.md)

The printed-row entry point accepts both constructions. The first command keeps separate nearest disk tables and optimizes their combined signed bound. The second tests the all-quartet augmentation and, when necessary, uses existing pairs and optimizes the remaining singleton prices. It reports the number of auxiliary disks, the paired error bound, the planar minimum, the coherent lower bound and the original word's scored loss.

    python3 -B experiments/four_class_fano_cells.py --rows input.json --best-aggregate-orders
    python3 -B experiments/four_class_fano_cells.py --rows input.json --paired-disks
