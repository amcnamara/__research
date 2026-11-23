# A five-vertex minor in every field-free verifier graph

A single clause containing just one literal suffices to produce a nonplanar interaction graph. The smallest control here uses the formula $x_0$. Its compiler has eight logical rows and eight factor columns. More generally, every history CNF emitted from a raw verifier and input has a unit clause. At the far left of the initial time slice, the compiler fixes the symbol to blank. The slice has radius $2t+1$, so its leftmost position lies strictly to the left of the input even at verifier time cutoff $t=0$. The certificate bound and the verifier’s answer can take any values. [Lean statements and proofs](../PhysicalPnp/IsingNonplanar.lean)

## Where the five branches come from

Take the literal gate in the chosen unit clause. At that gate, the incoming accumulator, variable wire, outgoing accumulator, and local gauge have a bond between every pair. These four spins form a complete graph on four vertices. Remove them temporarily. Each has a neighbor in the same remaining connected component.

| Gate spin | Route to the common component |
| --- | --- |
| Incoming accumulator | Follow its vertical rail and horizontal row to the clause’s initial accumulator. Its seed bond reaches the seed’s gauge. |
| Variable wire | Follow the occurrence wire through the equality bonds to the variable’s first copy. The variable lock has a bond to its own gauge. |
| Outgoing accumulator | A unit clause ends immediately after this gate. Its final accumulator reaches the guard’s gauge. |
| Local gauge | The first gauge row below the gate is directly adjacent. |

The three other gauges all reach that same gauge row without revisiting the selected gate. Contracting this connected component to one vertex gives the ten adjacencies of $K_5$. Lean checks the actual compiled bond endpoints, both literal polarities, the disjointness of the five branches, a walk inside each branch, and all ten pairwise adjacencies. Wagner’s theorem then implies nonplanarity. The formal result is the branch-set certificate, and the plane-embedding implication uses the classical theorem. [Wagner, 1937](https://geodesic.mathdoc.fr/item/MAN_1937__114_159935/)

## Persistence under physical routing

The fixed-bath compiler replaces each logical bond by a private chain. Assign every internal spin of a chain to the branch containing its left endpoint, whenever that endpoint belongs to a branch. The last physical bond still joins the two branches whenever the original bond did. Every original walk lifts to a walk through the new branch. This proves the same minor for all chain lengths, including zero auxiliary spins. With at least two auxiliary spins per bond, every microscopic term uses a different unordered pair of distinct spins. The verifier’s fixed-bath calibration always meets this bound, so opposite parallel couplings cannot cancel any of its edges. [Routed minor and pair uniqueness](../PhysicalPnp/IsingNonplanar.lean) [Microscopic endpoints](../PhysicalPnp/IsingGaugeLayout.lean)

These spins fit into a rectangular array with finite site capacity and nearest-neighbor or onsite interactions. The classical planar zero-field Ising calculation uses planarity of the spin interaction graph. This compiler fails that hypothesis on every verifier instance. For orientable genus, the certificate gives a lower bound of one. A separate family of bipartite minors gives a growing genus bound. The complexity of exact readout remains open. [Fisher, 1966](https://doi.org/10.1063/1.1704825) [Growing genus](ising-genus.md)

The principal Lean entries are `unitMinor`, `single_routed_minor`, `verifier_routed_minor`, and `unique_unordered_pair` in `PhysicalPnp.IsingNonplanar`.
