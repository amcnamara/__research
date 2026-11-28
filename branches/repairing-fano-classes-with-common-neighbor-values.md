# Repairing Fano classes with common neighbor values

On the printed Fano-sharing chain, let \(c_D\) be the nonnegative native loss table of a sharing component \(D\) incident to at most three independently assignable core classes. At coherent ports the minimum over all remaining source sites is exactly \(\sum_D c_D(x_D)\). When copies of a class disagree in their common sign convention, at least three native rows of that class must fail. The following integer budget improves the fair-bit certificate. For a participating class \(u\), let \(Y_u\) be the union of its other neighboring classes and put
\[
 m_u=\max_{y\in\{0,1\}^{Y_u}}
                 \min_{b=0,1} \sum_{D\ni u} c_D(b,y_{D-\{u\}}).          \tag{1}
\]
For every original word with broken participating classes \(S\), a deterministic repair and native lift has loss at most
\[
          \operatorname{loss}(\mathrm{original})
                         +\sum_{u\in S}(m_u-3)_+ .                        \tag{2}
\]
Thus \(\max m_u\le3\) certifies equality of the coherent and unrestricted optima. There is a connected logical interaction graph where the common-neighbor fair-bit budgets are four at linearly many classes and (1) certifies a positive extensive optimum. Increasing the universal integer threshold in (1) from three to four permits a strict native loss gap even in two-class components. [Printed component tables, body extension and the three-row charge](decoding-ternary-fano-component-costs.md#when-coherent-optimization-equals-unrestricted-native-optimization)

## Fair and deterministic repairs

For reference define
\[
 H_u=\max_y \tfrac12\sum_{b=0,1}\sum_{D\ni u}c_D(b,y_{D-\{u\}}),\qquad
 h_u=\sum_{D\ni u}\max_{y_D}\tfrac12\sum_{b=0,1}c_D(b,y_D).
\]
Every maximization in \(H_u\) uses **one common** setting of all other classes. Then \(m_u\le H_u\le h_u\). These are local enumerations. A participating class in the original chain has at most eight packets, so it meets at most eight relevant sharing components and has at most sixteen neighbors under the three-class assumption. Repeated appearances in one component contribute just one table. Keep the original components for the damage accounting.

Fix any order of the broken classes, retaining all intact values. Assign each component meeting \(S\) to its **last** broken class in this order. At that class \(u\), the table costs charged to it already know every input other than \(u\). Choose the bit minimizing their sum. Extending the current neighbor settings arbitrarily to \(Y_u\), the minimum for these charged tables is at most the minimum for every incident table because each added term is nonnegative at both bit values. Thus the actual charge is at most \(m_u\). Choosing the bit fairly instead would give conditional expected charge at most \(H_u\).

The original word pays at least \(3|S|\) on mixed packets of the broken classes. Their rows are disjoint, and components avoiding \(S\) contribute at least their exact coherent minima at the retained values on further disjoint rows. The canonical body and exterior completion pays those untouched costs and the sum of the just-determined charges. This proves (2), including words whose other unused core classes also disagree. If \(B\) is any certified coherent lower bound, then \(\max\{\min(3,B),\,B-\sum_u(m_u-3)_+\}\) bounds unrestricted loss below. The first term uses the separate fact that any word with a broken participating class loses at least three. This supplies a conversion of coherent certificates and a word repair. Computing the general coherent optimum is a separate optimization problem. [Decoder and numerical lower bound](../experiments/fano_ternary_component_decoder.py)

## Eight diamonds with a frustrated triangle of neighbor comparisons

Use one unit diamond for each signed NAE row; its first literal uses two packets, its other two use one apiece. Take four classes \(u,a,b,c\). Put \(u\) in all eight rows. The other literal pairs are \(ab\) three times, \(bc\) three times, and \(c\neg a\) twice. In the \(ab\) rows give the extra packet to \(a,a,b\), in the \(bc\) rows to \(b,c,c\), and in the last two rows to \(a,c\). This uses exactly eight packets of each class. The sum of separate maxima gives \(h_u=4\). At a common neighboring word the fair charge is one half the total multiplicity of satisfied comparisons \(a=b,\ b=c,\ c\ne a\). At most six units can hold, and setting \(a=b=c\) attains six. Thus \(H_u=3\). The word \(a=c\ne b\) makes all three comparisons false and gives a perfect extension at either \(u\). With all \(u\) literals positive, \(m_u=2\). Every coherent boundary was lifted into the 1,824 native rows in the literal checker. [Diamond construction](high-load-port-choices-on-the-fano-chain.md)

## A connected family outside the common fair-bit bound

Use \(k\ge2\) cyclic cells, each with four distinct classes \(u_i,a_i,b_i,c_i\). On each of \(a_i b_i,\ b_i c_i,\ c_i a_i\) put two unit diamonds with both endpoint literals positive, completing one row by \(u_i\) and the other by \(\neg u_i\). Add two identical logical rows \(\operatorname{NAE}(u_i,a_i,b_{i+1})\) at every link, with indices cyclic. These two logical rows use disjoint diamonds. The class interaction graph is connected. For doubling the first packet use \(a_i\) on the \(ab\) rows, \(c_i\) on both remaining pairs of local rows, and \(b_{i+1}\) on both link rows. All four classes in every cell again use exactly eight available packets. The literal construction uses \(8k\) original 228-row blocks, hence \(1824k\) native rows.

The paired \(+u_i,-u_i\) rows contribute exactly one failure per equal local neighbor pair, irrespective of \(u_i\). There is at least one such pair in a binary triangle. Taking \(a_i=c_i=0,\ b_i=1\) and any \(u_i\) gives exactly one per cell and satisfies both link rows. The coherent minimum is therefore \(k\).

Taking all neighboring bits equal activates all eight tests at \(u_i\), so \(H_{u_i}=4\). For a fixed neighboring word the local cost is either one or three, independent of \(u_i\). The two link rows have identical preferences and can always be satisfied simultaneously by the choice of \(u_i\). Consequently \(m_{u_i}=3\), attained when the local neighbors agree. Each remaining class is in at most six unit rows, so its fair charge is at most three. Equation (2) now proves unrestricted minimum \(k\), including every way to break the signed packet ports. The exhibited coherent lift attains it. The two-cell checker independently evaluates all \(256\) coherent words. Larger cycles, switched and relabeled printed rows, and damaged source words check the constructor and repair.

## The threshold four permits a one-row loss gap per cell

In four consecutive native blocks take distinct articulation classes \(A,B\), each meeting a left and a right quartet. On the left connect four \(A\) packets to three \(B\) packets by \(K_{4,3}\) with one edge removed. On the right take the same graph. Sign their preferred parities of \(A,B\) oppositely. At every coherent word precisely one of the two components has all eleven edges in conflict. Any orientation has loss at least \(11-7=4\), from \(\binom d2\ge d-1\) for each packet's incoming exceptions. A balanced orientation attains four. Add a new vertex adjacent to the odd-degree vertices, orient Euler tours, and remove the added edges. All original degrees are two, three or four, hence all indegrees are one or two and their excess above one sums to four. The opposite component incurs zero. In particular \(m_A=m_B=4\) and the coherent optimum is four.

There is an original word losing three. Keep \(B\) and the left \(A\) quartet zero. In the right \(A\) quartet keep the shared articulation zero and set its other three copies to one. Choose the body filling from the original articulation example, with the other core copies zero and the primary edge variables and private helpers one. The body passes. Exterior defaults from each packet's majority agree across every remaining identification. Exactly three right \(A\) packets are mixed. At each change one private exterior to pay one row. Each has an available private exterior since the \(A\)-side degrees are at most three. The general three-row damage lower bound proves unrestricted optimum exactly three. The actual per-broken-class excess \(4-3=1\) in (2) is attained on this word. Repeating on disjoint groups of four native blocks gives a connected printed chain with coherent loss \(4k\) and unrestricted loss \(3k\); the disjoint row lower bounds add and the specified fillings agree across groups. [Articulation gauge and native body word](decoding-ternary-fano-component-costs.md#a-sharp-separation-at-an-articulation)

The checker uses the original signed rows, packet recognizer and native lift. It also verifies repair costs for arbitrary nonnegative heterogeneous three-class tables, as well as the exact budgets and losses in the examples above. [Reproducer](../experiments/common_neighbor_fano_rounding.py)
