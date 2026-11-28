# One shared parity controls an extensive cubic residual on the grid

There is a connected, proper ternary YES/NO pair with identical printed scopes and at most 64 occurrences per variable for which the planar pair loss and the remaining cubic terms have exactly one common binary direction. The cubic terms have linear rank and coefficient mass. Dropping them changes the cold log partition by more than the entire \(6m\)-bit tolerance on **both** inputs. The marked grid histogram recovers the exact full histogram using one additional bit. [Planar cold partition and the grid verifier](planar-pair-histograms-for-the-cold-clause-readout.md) · [Signed printer and independent checks](../experiments/planar_grid_with_private_xor_cycle.py)

## Printed clauses and the common parity

Use the field-free square grid with \(s\ge3\) faces per side and \(E=2s(s+1)\) edges. Its six pairs of sign-padded clauses per edge give \(12E\) original clauses. If \(D\) edges have unequal grid bits, their loss is \(3D\) on YES and \(E+D\) on NO. These formulas include the grid's private padding variables.

Enumerate the grid edges in any fixed order. Write \(u_i\) for the black endpoint of edge \(i\), coloring the corner at the origin black. Introduce \(E\) private bits \(a_i\) with cyclic indexing. For each \(i\) print the four clauses forbidding the even triples on \(u_i,a_i,a_{i+1}\). Exactly one of these four clauses fails if the three bits have even parity. The two original signs of the grid use the same new clauses. The combined instances have \(m=16E\) clauses. Each grid site is in at most \(4\cdot12+4\cdot4=64\) rows, a private cycle site is in eight, and a pad is in two. Setting the grid to one and the cycle to zero realizes native minima \(0\) on YES and \(E=m/16\) on NO. Arbitrary site sign reversals preserve these facts.

Take binary spans of the supports of the characters in the loss. The grid-edge pairs span every even subset of grid sites, by connectedness. In a combination of the \(E\) residual triples, cancellation at \(a_i\) forces the coefficients of packets \(i-1\) and \(i\) to agree. The only nonempty combination supported on the grid is consequently the sum of all packets, with grid direction
\[
               H=\bigoplus_{i=1}^E\{u_i\}.
\]
It consists of the black odd-degree rim sites. It is nonempty for \(s\ge3\), and has even size since \(E\) is even. Thus the residual rank is \(E\), and the two spans intersect in \(\{0,H\}\). Any character order on the combined instance still restricts to an order on the grid directions, so the grid's all-orders \(\Omega(s)\) interface-width obstruction persists.

## Exact histogram and cost of dropping the residual

Fix a grid word and let \(b\) be its parity on \(H\). Write \(z_i=1\oplus u_i\oplus a_i\oplus a_{i+1}\) for each new packet failure. The vector \(z\) has parity \(b\). Conversely, every \(z\) of parity \(b\) has exactly two private completions: fix either initial cycle bit and propagate around the cycle. In particular, if \(G_{k,b}\) counts core words, including their pads, of loss \(k\) and marked parity \(b\), then the literal full histogram is
\[
 N_\ell=2\sum_{k,b}G_{k,b}
   \binom E{\ell-k}\,{\bf1}_{\,\ell-k\equiv b\pmod2}.
\]
The binomial coefficient is zero outside \(0,\ldots,E\). The corresponding conditional private partition is \((1+\eta)^E+(-1)^b(1-\eta)^E\). These formulas keep all private words, even words violating several of the added XOR packets. Under a site gauge, express \(b\) in the original grid coordinates by undoing the supplied flips.

In the expansion of eight times the loss, each added packet contributes a constant 4 and a cubic coefficient of absolute value 4. Any deletion that leaves only pair and unary terms must omit all \(E\) cubic directions, hence at least \(4E=m/4\) coefficient mass. More strongly, consider the actual partition estimate that keeps the entire pair part and every constant but drops all cubic terms. At fixed core word the private factor becomes \(2^E\eta^{E/2}\). For \(\eta=2^{-256}\) the true factor is at least \(2E\eta\) for either marked parity. For odd parity retain the \(j=1\) term; for even parity retain \(j=0\) and, when \(E\eta>1\), use that the even sum exceeds the odd one. Thus on each core word, and after summing either whole formula,
\[
        Z/\widehat Z \ \ge\ E\,2^{127E-255} > 2^{96E}=2^{6m}
        \qquad(E\ge24).
\]

## When low total rank already limits coefficient mass

For comparison let the omitted nonzero directions on a proper ternary source have total rank \(r\). Pick \(r\) variable columns on which the projection of their row span is injective. Each omitted direction intersects this pivot set. A printed clause with \(j\) pivots can contribute to at most \(2^j-1\) omitted coefficients, since the pivot intersections of these directions are distinct nonempty subsets of its \(j\) sites. Each Walsh contribution to eight times the loss has magnitude one. Consequently the omitted coefficient mass is at most \((7/3)\sum_{v\ {\rm pivot}}\deg(v)\), using \(2^j-1\le7j/3\) for \(0\le j\le3\). When only cubics are omitted, there is at most one per clause and the factor \(7/3\) can be replaced by one. In particular, total rank \(O(\log m)\) already implies logarithmic omitted mass at bounded occurrence. In the cycle construction it is the *intersection* rank that stays small.

The checker compiled sides 3, 4, 5, 8 and 16, obtaining residual ranks 24, 40, 60, 144 and 544 and intersection dimension one throughout. It checked 72 signed native words, enumerated 65,536 joint hub/cycle fillings on an eight-packet control, and evaluated both cold score ratios with rational arithmetic. Run the module using Python and NetworkX. [Executable fixture](../experiments/planar_grid_with_private_xor_cycle.py)
