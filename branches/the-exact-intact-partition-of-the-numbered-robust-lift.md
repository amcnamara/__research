# The exact intact partition of the numbered robust lift

Here the intact partition sums all compact numbered raw assignments that satisfy the clean gate and wire rows. It retains the full crossing loss. The surrounding unpinned partition has a previously verified comparison to this sum under the explicit wire spectral inequality. The intact sector permits a direct proof of wire synchronization. [Unpinned theorem](lean-positive-partition-comparison-on-the-numbered-robust-lift.md) · [Original pressure calculation](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

## Synchronization from the literal wire geometry

Let \(s\ge1\) be the side of a logical wire's square. In a clean raw word the 39 twin differences of each physical side-thirteen hub agree. The numbered seam joins give equal differences at the endpoints of each forward shear edge. To move from \((x,y)\) to \((x+1\bmod s,y)\), take \(a=x-2y\bmod s\). The first two forward shears from \((a,y)\) have exactly these endpoints. The two other forward shears from \((x,y-2x\bmod s)\) give the analogous vertical move. Iterating connects every vertex to \((0,0)\), without an expansion estimate. This includes loops, repeated edges, side one and every color routing.

Lean proves that the single twin difference read at site zero of hub \((0,0)\) gives the value of every attachment on that wire. The literal clean equations of each side-five gate module then identify its active twin pairs with that difference and its own free high bit. This step uses the numbered equalities the incoming source actually carries. [Wire and gate normal form](../lean/RobustIntactWire.lean)

The pinned Lean 4.19.0 checker runs at trust zero. Its first finite controls cover 11,050 pairs of shear endpoints through side 25, 64 signed clause tables and 16 exact contractions. [Reproduction](../experiments/check_lean_intact_gate_partition.py)
