# The sharp counting depth of one complete native compiler

**Theorem 1.** There is a single deterministic polynomial-time compiler for all nonempty proper signed ternary CNFs, using either original side-thirteen microscopic printer, with the following two properties. Write $N$ for the number of printed clauses.

1. At sufficiently large fixed width, $`O(\log\log(N+4))`$ counting rounds supply an ordered copy of every original signed formula. Uniform polynomial-time postprocessing of the resulting signatures decides every isomorphism-invariant polynomial-time property of the old input.
2. For every fixed width, $`o(\log\log N)`$ rounds fail to decide a particular total old property in $P$ on arbitrarily large pairs from this same compiler. The lower bound allows unrestricted numerical postprocessing of the final type histogram. The two sides also have unconditioned physical means separated by more than twice $`2^{-26}`$ at $`t=2^{-256}`$.

Thus doubly logarithmic depth is the sharp asymptotic order for simulation of arbitrary polynomial-time old decisions in this model. The lower-bound property is consistency of a specified binary linear system. Its polynomial-time algorithm is ordinary Gaussian elimination. The proof combines the protected common-matrix pair with full ordered recovery by short port words. The extra construction makes the reference edge colors satisfy both hypotheses on the very same print. [Protected common matrix](growing-physical-rounds-on-a-single-counting-equivalent-xor-matrix.md) · [Short-word simulation and signature interface](short-port-words-read-every-old-formula-on-a-legal-reference-routing.md)

## Reference ports compatible with the sheet exchange

Let $`R=\sum_c(6+2p_c)`$, where $`p_c`$ is the number of positive literals in ordinary clause $c$. The reference side is $`q=\lceil\sqrt R\rceil`$. If $R=q^2$ with $`q\ge10`$ even, use the twelve-color construction below on the reference. In all other cases use the nine-color reference routing of the short-word theorem. On every original operand wire use the half-row-invariant greedy routing when its side is even and the standard greedy routing when it is odd. The clause-private derived wires use the standard routing. This rule uses the same original addresses, clause order and occurrence count at both printers. [Address lists and compiler](../experiments/symmetric_readable_reference_routing.py)

For the twelve colors use the physical port indices
```math
          0,2,3,4,5,\ 6,7,8,9,10,11,\ 13 .
```
The allowed coordinate sets on shores $A,B,C$ are respectively $`\{0,2,3,4,5\}`$, $`\{0,1,2,3,4,5\}`$, and $`\{1\}`$. Every occupied hub marks the gate attachment at coordinate $12=-1$ on its own shore. The clean-hub automorphism group consists of a common affine coordinate map and optional exchange of shores $A,C$. Fixing the attachment forces the affine map on shifted coordinates $z=x+1$ to be $`z\mapsto az`$.

All selected shifted coordinates belong to $`\{1,\ldots,6\}`$ in $`\mathbb F_{13}`$. A multiplier of even order has a power equal to $-1$, which maps every such coordinate outside this set. For order three, the sole full orbit contained in it is $`\{2,5,6\}`$. Only shore $B$ can supply that entire orbit. When the endpoint shores are exchanged, cubing an order-three multiplier with this exchange gives the pure shore exchange. The $A,C$ coordinate sets are disjoint, so an invariant set then contains only $B$ points. A pure exchange likewise moves no seam of an invariant set. It follows that every possible occupied set of at least four seams is individually distinguishable. The three $B$-seams at ordinary coordinates $1,4,5$ realize the sole movable nonempty set. The checker tests all 98,304 applicable action/subset pairs. Every reference vertex on the full even grid has degree at least four. Thus the short-word successor relation is defined everywhere on this branch. [Clean midpoint triples and intrinsic labels](short-port-words-read-every-old-formula-on-a-legal-reference-routing.md#a-palette-with-individually-recognizable-seams)

## Twelve colors for the physical edge orbits

Let $T(x,y)=(x,y+q/2)$. Each orbit of simple edges is a matching. An orbit over two different vertex orbits becomes an edge of their quotient. Retain distinct parallel quotient edges. If $T$ exchanges the endpoints of one original edge, attach a fresh private leaf to its quotient vertex. Each original vertex in a $T$-fiber meets exactly one edge from each incident orbit. The quotient with these leaves has maximum degree eight. Every proper edge coloring of this loop-free multigraph assigns colors consistently and properly on the original physical edges.

To color the quotient, take two disjoint copies and add $8-d$ edges between each degree-$`d`$ vertex and its copy. Each connected component of the resulting eight-regular multigraph has an even number of edges. Alternate two labels on a complete Euler circuit in each component. Each label has degree four at every vertex. Each component of each four-regular factor also has an even number of edges, so repeat the split. The four resulting two-regular factors are unions of cycles, including two-edge parallel cycles. Color each factor with its own three colors, alternating two around an even cycle and assigning the last edge of an odd cycle the third color. Restrict to the original quotient edges and give every lifted edge its orbit color. Sorting by original addresses and traversing incidence lists in a fixed order makes this construction deterministic. Its running time after sorting is linear in the number of edge orbits.

On side 72 the 20,304 physical edges give 10,188 orbits, including 72 edges whose endpoints are exchanged and 72 parallel pairs between distinct quotient vertices. The same comparison on side 384 accounts for 587,520 physical edges, 384 exchanged edges and 384 parallel pairs. Both phenomena affect actual port usage. A separate three-vertex multigraph with four parallel edges on each side of a triangle uses all twelve colors in the factor routine. [Orbit and color checks](../experiments/check_symmetric_readable_reference_routing.py)

## Upper and lower bounds on the same inputs

The nine-color branch has the all-occupancy short-word guarantee. On the twelve-color branch every hub is occupied and the preceding stabilizer bound gives unique outgoing port indices there. Short deterministic walks from any degree-four root therefore name all reference hubs. Their endpoint predicates use balanced composition in $`O(\log\log N)`$ rounds. Pointer incidences recover every old signed matrix as before, including repeated clauses. The root count, uniform signature-dictionary computation and simulation by ordinary polynomial-time algorithms are those of the short-word theorem.

For the lower bound define $`L_\oplus`$ on all proper old formulas by giving one equation to each signed clause,
```math
                \bigoplus_{x\in\mathrm{scope}(c)} b_x
                       = \#\{\text{positive literals in }c\}\pmod2 .
```
Accept if this system is consistent. The forbidden bit pattern for a ternary clause has the opposite parity from this right side, so a solution of the system satisfies every ordinary clause. On the homogeneous four-corner companion the original numeric address bits satisfy these equations. On its charged counterpart every assignment incurs ordinary loss at least $15M/128$ out of $M$ clauses, so its system is inconsistent.

In the published protected layout the reference has exactly $(72b)^2$ occupied positions. Its half-row action interchanges the two sheets of each base batch. The third wires have full even side $12s$, and the corresponding low wire copies agree in occurrence order independently of the charged right side. The new compiler therefore produces a $T$-invariant colored graph on the reference and on every third wire, and equal routings on matching copies of the lower wires. Gate coordinates and derived-wire routings also agree under the earlier local maps. These are the routing hypotheses used by the protected-pair proof. Its construction of the original matrix and of the far right side depends on the uncolored quotient geometry, which is identical here.

Consequently the previously proved matched marked neighborhoods after removal of the two physical anchor representatives extend by the same maps, preserving all the new port identifications. Restoring the two anchors gives equal fixed-width counting histograms for $`\Omega(\log\log N)`$ rounds on the growing pairs. The thermal comparison depends on the original row losses and physical inventory and applies to these legal routings. $`L_\oplus`$ separates those pairs, as does the promised physical scalar. The argument supplies a lower bound for this unrestricted numerical use of *shallow* data. At the sufficient depth, ruling out all uniform polynomial postprocessors for the registered scalar would imply $`P\ne NP`$. Its existence, and either requested implication from $`P=\mathrm{BQP}`$, remain open. [Neighborhood maps and thermal comparison](growing-physical-rounds-on-a-single-counting-equivalent-xor-matrix.md#transfer-through-boundedly-many-physical-rounds)

## Reproduction

The checker compares the linear predicate with direct enumeration on 280 proper signed inputs and exercises both 576-clause finite companions. On a separate gauge-equivalent native pair it transports 4,723,200 ordered physical groups, 1,324,224 fiber images and 332,288 signed microscopic clauses across the two sheet choices. The growing indistinguishability conclusion uses the protected-pair existence proof. Four complete scrambled native regressions exercise the two routing branches, up to 20,267,200 microscopic clauses, and recover the same signed formula and parity decision as the unprinted source. [Native test driver](../experiments/check_symmetric_readable_reference_routing.py)

    python3.13 -B experiments/check_symmetric_readable_reference_routing.py
    python3.13 -B experiments/check_symmetric_readable_reference_routing.py --microscopic bare
    python3.13 -B experiments/check_symmetric_readable_reference_routing.py --microscopic decorated
