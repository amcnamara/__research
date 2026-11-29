# The exact intact partition of the numbered robust lift

Here the intact partition sums all compact numbered raw assignments that satisfy the clean gate and wire rows. It retains the full crossing loss. The surrounding unpinned partition has a previously verified comparison to this sum under the explicit wire spectral inequality. The intact sector permits a direct proof of wire synchronization. [Unpinned theorem](lean-positive-partition-comparison-on-the-numbered-robust-lift.md) · [Original pressure calculation](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

## Synchronization from the literal wire geometry

Let \(s\ge1\) be the side of a logical wire's square. In a clean raw word the 39 twin differences of each physical side-thirteen hub agree. The numbered seam joins give equal differences at the endpoints of each forward shear edge. To move from \((x,y)\) to \((x+1\bmod s,y)\), take \(a=x-2y\bmod s\). The first two forward shears from \((a,y)\) have exactly these endpoints. The two other forward shears from \((x,y-2x\bmod s)\) give the analogous vertical move. Iterating connects every vertex to \((0,0)\), without an expansion estimate. This includes loops, repeated edges, side one and every color routing.

Lean proves that the single twin difference read at site zero of hub \((0,0)\) gives the value of every attachment on that wire. The literal clean equations of each side-five gate module then identify its active twin pairs with that difference and its own free high bit. This step uses the numbered equalities the incoming source actually carries. [Wire and gate normal form](../lean/RobustIntactWire.lean)

The pinned Lean 4.19.0 checker runs at trust zero. Its first finite controls cover 11,050 pairs of shear endpoints through side 25, 64 signed clause tables and 16 exact contractions. [Reproduction](../experiments/check_lean_intact_gate_partition.py)

## Absolute weight at every logical record

Let \(W\) count the wire names and \(G\) the gates. A record contains one physically read difference per wire and one high bit per gate module. Adding the clean section with any prescribed record to every raw bit toggles exactly that record. It permutes the full finite cube, preserves each clean row and gives a bijection from any specified record in the clean sector to the all-zero record. Write \(M\) for the population at the all-zero record. The microscopic hub bits and all passive gate sites contribute to \(M\). [Fiber identity](../lean/RobustIntactFibers.lean)

For \(s\) numbered parity rows and natural wrong/right weights \(a,b\), put \(w_h=a^h b^{16-h}\). After summing one gate's 64 high-bit words, its factor is \(8w_4+48w_8+8w_{12}\) when its original Boolean gate equation holds, and \(32w_6+32w_{10}\) when it fails. The bits in that gate equation are the three wire values relative to the common reference. Write \(L_g(v)\) for this factor at the wire assignment \(v\). The complete integer intact sum is exactly

\[
 b^{s-16G} M \sum_{v\in\{0,1\}^W}\prod_g L_g(v).
\]

Lean proves this equality by partitioning the raw cube over the complete lists of actual named records. The product over gate high-bit sums then follows from finite independent summation. The proof holds for every natural \(a,b\), including zeros, and does not call the MGG spectral inequality. [Literal gate weights](../lean/RobustIntactWeights.lean) · [Absolute partition identity](../lean/RobustIntactPartition.lean)

Independent binary elimination adds the actual wire readings and active high-bit equations to 90,192 numbered clean rows across four prints. The clean dimensions are 38, 73, 88 and 70. Fixing the whole record leaves dimensions 21, 42, 50 and 40 respectively, in every case a difference of \(W+6G\). [Rank controls](../experiments/check_lean_intact_gate_partition.py)

## The free reference and the absolute kernel size

On a nonempty original formula the reference occurs in the printed wire list. Complementing every wire bit preserves all relative gate inputs, pairs the two possible values of the reference, and gives the same weight on the two words. The remaining centered sum therefore enumerates each assignment of the \(W-1\) nonreference wires with the reference fixed to zero. The kernel-checked cardinal identity is \(|\ker C|=2^W64^G M\). Combining these results with the homogeneous gate factors gives, at positive activity \(z\),

\[
 Z_0(z)=2^{d_C-(W-1)-3G}\,z^{4G} E(z)^G
       \sum_{v\colon v(0)=0} \left(\frac{B(z)}{E(z)}\right)^{U(v)} .
\]

Here \(d_C=\log_2|\ker C|\), \(E=1+6z^4+z^8\), \(B=4z^2+4z^6\), and \(U(v)\) counts the failures of the literal AND or NAND equations on the original gate wires. The all-wire homogeneous identity also covers the empty formula. Both microscopic prints sum their two anchor values and all private sites, giving the further factor \(2^{4s+1}\) when \(a,b\) are their respective homogeneous wrong/right weights. The proof on the numbered full print uses no MGG spectral inequality. [Kernel cardinality, reference split and numbered theorem](../lean/RobustIntactReference.lean)

With Lean 4.19.0 revision `6caaee842e94`, run `python3 -B experiments/check_lean_intact_gate_partition.py --lean /path/to/lean`. The declarations `frame_size_constant`, `intact_partition`, `clean_cardinality`, `free_reference` and `numbered_intact_partition` use `[propext, Quot.sound]`. Computing the unrestricted weighted Boolean gate sum is the remaining algorithmic obligation. [Checker](../experiments/check_lean_intact_gate_partition.py)
