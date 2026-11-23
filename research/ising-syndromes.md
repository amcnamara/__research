# Solving the signed bond list

A spin assignment induces a list of satisfied and broken bonds. Along a closed cycle the parity of the broken bonds must equal the parity of the reversed preferences. A spanning tree gives coordinates for these equations. Fix one root spin. Prescribing the errors on the tree determines all spins by walking away from the root. Every additional bond closes a cycle and places one constraint on its error bit. The compiler derives those constraints from the endpoints and signs. [Cycle equations and the unique assignment theorem](../PhysicalPnp/IsingSyndrome.lean)

## A counted algorithm

With $k$ bonds beyond the tree, the algorithm tracks a $k$-bit parity vector and an energy total. Processing a tree bond can leave its error bit zero or set it to one. The table adds the counts reaching each combination. At the end the chords supply their determined error bits. The implementation handles loops, parallel bonds and unattainable energy requests. One pass can return the complete spectrum and its first occupied level. Counts for a fixed root fit in $n+1$ bits for $n$ tree bonds. Work is polynomial in the bond-list size times $2^k$, in the implementation’s logical operation count. The logarithmic-rank theorem makes this polynomial when $k$ is at most a fixed multiple of the logarithm of the input size. [Executable table, minimum and resource bounds](../PhysicalPnp/IsingSyndromeCost.lean)

There is an adapter from the actual compiler output. Introduce one computational reference vertex, join every data vertex to it by a positive tree bond, and put an opposite-sign bond beside each tree bond. Each pair adds exactly one to the energy on *every* assignment. The original signed bonds are then chords of this tree. The resulting count at the shifted floor, minus the single reference witness, is exactly the number of accepting certificates. With $v$ original spins and $M$ original bonds the adapter has $k=v+M$. It is executable without a supplied decomposition. Its meter starts at the numbered bond list. The bound retains an exponential factor on unrestricted verifier outputs. [Label adapter and `verifier_count`](../PhysicalPnp/IsingSyndromeVerifier.lean)

## When many cycles are cheap

If two field-free subnetworks meet only at a single spin, fixing that spin makes the two energy spectra convolve. Reversing every spin shows either setting gives the same pinned spectrum. For the unpinned partition sums this gives $2Z_{A\cup B}=Z_AZ_B$. A chain, or a tree, of triangles joined at single spins can therefore have an independent cycle for every triangle and still be simple to solve. For $n$ triangles with $F$ frustrated sign patterns, the pinned energy polynomial is

```text
(1 + 3z²)^(n−F) · (3z + z³)^F.
```

The minimum is $F$. There are $3^F$ minimizing states at a fixed root and $2\cdot3^F$ with it free. Five frustrated triangles give a pinned ground count of 243 and partition sum $371293/8^5$ at fugacity one half. The structured solver uses $1+12n$ logical word operations. A second solver accepts a permutation of the signed bonds, with labels retaining the introduced vertex pairs and their introduction order. On a valid such list of length $M$ it uses $1+n(13+8M)$ operations. [Exact spectra, independent parities and raw solver](../PhysicalPnp/IsingArticulation.lean)

Graph codes and Ising models have a common parity formulation. General code decoding has long been known to be NP-complete. Planar and bounded-size triconnected components can also support efficient zero-field Ising inference. These results explain why an extensive list of cycle constraints, even genuinely independent ones, supplies an algorithm parameter and does not establish a time lower bound. [Forney on graph codes and statistical physics](https://arxiv.org/abs/1707.06621) · [Berlekamp, McEliece and van Tilborg](https://authors.library.caltech.edu/records/aw9vs-ann16) · [Likhosherstov, Maximov and Chertkov](https://proceedings.mlr.press/v97/likhosherstov19a.html)
