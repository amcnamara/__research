# The sharp pairwise commutator scale for Pauli boxes

On every prescribed raw word of the masked reduction, including on NO, there is an explicit contextually exact quantum realization of the printed pair table in which **every pair** of named sign observables has squared normalized Hilbert–Schmidt commutator at most $136/k^2$. The local dimension is $O(k^2N^4)$ using a direct sum of two-qubit blocks. A failed product box still has two length-$`k`$ loop transports with squared commutator exactly four. Within block-Pauli edge realizations this order of decay for the worst individual edge pair is optimal. [Box algebra and measurement model](masked-torus-holonomies.md)

## Routing with one long path in each direction

Use the same Mermin–Peres array as in the box construction. On $`C_4\mathbin\square C_4`$ choose the row branches 20, 12, 02 and the column branches 13, 33, 11. Route the entries in row-major order along the following paths.
```math
\begin{array}{lll}
20,10,13 & 20,30,33 &20,21,11\\[0pt]
12,13 & 12,22,23,33 &12,11\\[0pt]
02,03,13 & 02,32,33 &02,01,11 .
\end{array}
```
The interiors are disjoint. When embedding in a side-$`k`$ torus, place the four old first coordinates at $0,1,2,3$, and the four old second coordinates at $0,k-3,k-2,k-1$. Each old path step uses the corresponding cyclic interval between consecutive old coordinates. Only two routed steps lengthen. Step $20,21$ is horizontal and carries $`X\otimes X`$. Step $02,32$ is vertical and carries $`Z\otimes X`$. Every sign outside the paths is an identity up to its scalar edge gauge and circulation flip. On the interior of the long horizontal segment a star therefore has projectors that are all functions of the same fixed $`X\otimes X`$. All interior stars of the long vertical segment use only the fixed $`Z\otimes X`$. All remaining nonscalar stars lie among the sixteen intersections of the old coordinate lines.

Translate the whole embedding by one uniformly random offset in the torus, common across the boxes. Solve the scalar charge differences and twirl by cycle translations as in the earlier construction. Conditional on this offset the previous proof of the exact pair table applies. In each of its classical seed blocks the only potentially noncommuting pair of local projectors must have either a host among the sixteen intersections or one long horizontal interior host and one long vertical interior host. For two specified hosts the first event has probability at most $32/k^2$. For the second, each ordering of horizontal and vertical roles fixes both components of the translating offset, since the horizontal segment lies in one specified row and the vertical segment in one specified column. Thus its probability is at most $2/k^2$. The same argument applies across different boxes, since the two Pauli templates agree in all odd boxes and everything is scalar in even boxes. Shares and constant labels are central.

A pair of unitary sign observables has squared normalized commutator at most four in each block. Averaging gives the claimed bound. The $k^2$ translations multiply the number of polynomially many compressed seed blocks by $k^2$. The decoded old word is exactly the one originally prescribed no matter how small this bound is. In particular a source with constant gap allows entrywise exact contextual statistics and pairwise commutators tending to zero at this rate.

## Matching lower bound within block-Pauli realizations

Fix a product box, a dual basepoint and its two straight loops. Suppose that with probability $p$ over the blocks this box has odd charge. Assume its edge operators in each block are signed Pauli strings of arbitrary tensor length. Across the two length-$`k`$ ordered loop products, exchanging any pair of factors contributes a scalar sign. On every odd block the loops anticommute, so at least one of the $k^2$ cross-loop pairs of individual edge observables must anticommute. Such a pair contributes precisely four to its squared normalized commutator; a commuting pair contributes zero. Summing over the $k^2$ pairs and then averaging over the blocks proves that some fixed named edge pair has squared commutator at least $4p/k^2$. For a prescribed failed box $p=1$. This lower bound uses the Pauli block structure. The central-charge loop identity itself also holds for arbitrary locally exact matrix involutions.

The checker inspected every star displacement and every dual basepoint on sides 4, 5, 7, 12 and 31. The largest number of shifts at which a fixed displacement could see any noncommuting incident-edge pair was respectively 12, 8, 8, 8 and 8; the uniform proof uses 34. [Exact routing, star overlap, and edge-pair checks](../experiments/masked_torus_commutator_scale.py)
