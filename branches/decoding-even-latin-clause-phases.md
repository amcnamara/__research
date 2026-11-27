# Decoding noisy phase signs on full abelian addition tables

Let \(G\) be a finite abelian group of order \(D\) given by its complete addition table. The clause on \((A_i,B_j,C_{i+j})\) has preferred parity \(S(i,j)\in\{\pm1\}\), opposite to its forbidden corner. Let \(C\) consist of the ordinary tables \(a(i)b(j)c(i+j)\), and \(P\) of the signed tables realized by circle phases for the incidence signs \((+,+,-)\). Write \(\varepsilon=\min_{T\in P}\Pr[S\ne T]\), with uniform cells. The following deterministic constructions return actual phase codewords.

* For any \(G\), if \(\varepsilon<1/288\), polynomial time gives a phase table at distance at most \(27\varepsilon\) from \(S\). If a comparison phase table has error below \(1/8\) on each row, column and sum diagonal, polynomial time recovers that table exactly.
* Put \(K=|G/2G|\). Another decoder gives distance at most \(13\varepsilon\) for every error level in \(K\,2^{3K}O(D^4)\) group and sign operations after coset representatives have been computed. This is polynomial for \(K=O(\log D)\), including all cyclic groups. Both algorithms may also try complementary constant tables, ensuring distance at most \(1/2\).

For example, a cyclic even-order instance returns a deterministic native word of loss at most \(D^2(1/16+\min(1/2,13\varepsilon)/8)\). The general small-error bound replaces \(13\) by \(27\). The word is obtained by applying the [circle rounding theorem](rounding-circle-clause-parities.md) to the returned phase codeword. No comparison phases or satisfying Boolean assignment are inputs.

## Reading the carry sector

In cyclic invariant coordinates, an even cyclic factor of order \(q\) has carry bit \(\lfloor(i+j)/q\rfloor\) on its standard representatives. On an intercalate with both shifts equal to an order-two element \(h\), multiply the four signs at \((i,j),(i+h,j),(i,j+h),(i+h,j+h)\). Every ordinary codeword gives \(+1\). For a coordinate carry of even order the product is \(-1\) exactly when \(h\) has its nonzero order-two entry in that coordinate. Indeed reducing both starting coordinates modulo \(q/2\) permutes these four positions, after which just the first and last carries differ and the middle two agree. The carries therefore yield independent classes in \(P/C\). They span since \(\dim(P/C)=\dim_{\mathbb F_2}(G/2G)\) by the phase calculation. One can also see the dimension from the rational and binary ranks: the normalized rational kernel of the incidence map consists of additive maps \(G\to\mathbb Q\), all zero, whereas over \(\mathbb F_2\) the normalized kernel has dimension \(\dim_{\mathbb F_2}\operatorname{Hom}(G,\mathbb F_2)\). Both kernels have two further freely chosen part constants. Each carry belongs to \(P\) by the explicit phases \(i/(2q)\) on its coordinate.

For any fixed \(h\), each of the four entries is uniform when \((i,j)\) is uniform. Thus a comparison table at distance \(\varepsilon<1/8\) has its correct intercalate sign returned by strict majority for *every* \(h\). These signs identify its sector. With just an operation table, compute a basis of \(P/C\) from the incidence matrices, test its members on the involutions found in the table, and solve the resulting binary equations. The carry calculation proves that this signature map is injective without requiring a supplied cyclic decomposition. Equivalently enumerate the \(K\le D\) sectors and verify candidates. Dividing \(S\) by a sector representative reduces decoding to comparison with \(T(i,j)=a(i)b(j)c(i+j)\). All subsequent distances refer to this ordinary comparison until the sector is restored.

## A robust coboundary decoder at arbitrary two-rank

Call a sum diagonal good if its error fraction is below \(1/8\). Bad diagonals have density \(\delta\le8\varepsilon\). Try every anchor diagonal \(t\); the guarantee uses any good one. Define \(f(x)=c(t+x)c(t)\). For \(r+s=t\) take the product of the received signs at
\[
 (r,s),\qquad (r+x,s),\qquad (r,s+y),\qquad(r+x,s+y).
\]
Let \(F(x,y)\) be its majority as \(r\) ranges over the group. The four corresponding sum diagonals are \(t,t+x,t+y,t+x+y\), with each individual position traversing its entire diagonal. Let \(H=\{x:t+x\text{ is good}\}\). Whenever \(x,y,x+y\in H\), fewer than half the products use a corrupted entry, and
\[
                         F(x,y)=f(x)f(y)f(x+y).
\]
Indeed the row and column factors cancel. The set \(H\) is unknown. It need not be a subgroup.

For each \(x\), compute the fraction of uniform pairs \(u,v\) giving product \(-1\) in
\[
            F(x,u)F(x,v) F(u,v-u)F(x+u,v-u).
\]
Keep \(x\) if the fraction is at most \(5/36\). Write \(d_x(u)=F(x,u)f(u)f(x+u)\), only for the analysis. If \(u,v,v-u,x+u,x+v\) all lie in \(H\), the last two factors give \(f(u)f(v)f(x+u)f(x+v)\), so the test returns \(d_x(u)d_x(v)\). Each of the five indices is uniform, and the disagreement between the test and this comparison has probability at most \(5\delta\). If in addition \(x\in H\), both \(d_x\) values equal \(f(x)\) on this event. Its test rejects at most \(5\delta\), so every \(x\in H\) is kept when \(\delta<1/36\).

For a kept \(x\), let \(p_x\) be the minority fraction of \(d_x\) and \(h(x)\) its majority sign. Independence of \(u,v\) gives \(2p_x(1-p_x)\le5/36+5\delta<5/18\), hence \(p_x<1/6\). For \(x\in H\) we also have \(h(x)=f(x)\), since \(u,x+u\in H\) except on a fraction at most \(2\delta\). For any three kept offsets \(x,y,x+y\), form the majority over \(z\) of
\[
                      F(x,z)F(y,x+z)F(x+y,z).
\]
All unknown \(f\) factors cancel, leaving \(d_x(z)d_y(x+z)d_{x+y}(z)\). Their three arguments are individually uniform, so fewer than half of the products differ from \(h(x)h(y)h(x+y)\). It follows that **all** these majority signs form a jointly consistent binary system on the kept coordinates. Solve by elimination for any sign function \(\widehat h\) satisfying them, extending arbitrarily outside the kept set. A trial with inconsistent constraints can be skipped. Even when \(\widehat h\) differs from \(f\), its triple product agrees with \(f(x)f(y)f(x+y)\) on every triple in \(H\).

For each anchor pair \(r+s=t\) output candidates
\[
 \widehat a(i)=S(i,s)\widehat h(i-r),\qquad
 \widehat b(j)=S(r,j)\widehat h(j-s),\qquad
 \widehat c(k)=\pm\widehat h(k-t)
\]
where here \(S\) has had the candidate sector divided out. For comparison choose the total sign \(T(r,s)\). On uncorrupted anchor row and column entries, multiplication gives the exact comparison sign whenever \(i-r,j-s,i+j-t\in H\). The latter exception has density at most \(3\delta\). The sum of the two anchor-line error fractions averages to \(2\varepsilon\) over \(r\) since \(s=t-r\) is also uniform. Thus some choice produces distance at most \(3\delta+2\varepsilon\) from \(T\), hence \(27\varepsilon\) from the received table. Score every returned codeword on the actual input. This proof assumes \(\varepsilon<1/288\) so that \(\delta<1/36\). For arbitrary error rates the constant-table fallback and this bound together give distance at most \(144\varepsilon\).

If all sum diagonals have error below \(1/8\), the initial \(F\) is exact on *all* triples. Binary elimination immediately gives \(\widehat h\); the ratio \(\widehat h/f\) is a sign character. Divide the received table by \(\widehat h(i+j-t)\). The comparison now has rank-one sign form \(a'(i)b'(j)\), absorbing the character into both arrays and a constant. If each row and each column has error below \(1/8\), then comparison of each row against a fixed anchor row recovers its relative sign by majority: the sum of the two row error fractions is below \(1/2\). Dividing by those relative signs and taking a majority down each column recovers the other factors exactly. The same proof works with each row below \(1/4\) and each column below \(1/2\), provided the sum-diagonal hypothesis holds.

After recovering one sector, naive binary elimination on at most \(D^2\) rows of width \(D\) takes \(O(D^4)\) bit operations per anchor diagonal. The other enumerations there take \(O(D^3)\) group and sign operations. Trying all diagonals uses \(O(D^5)\) operations with indexed group lookups, plus the polynomial bit cost of the initial circle-code basis when needed. For arbitrary noise use a constant fallback if the syndromes have no matching sector. Trying all sectors alternatively multiplies the cost by at most \(D\).

## Four-square decoding within doubling cosets

This second approach gives the smaller constant for cyclic even groups and for bounded doubling quotient. Fix a transversal \(\sigma:G/2G\to G\) and a right inverse of doubling on \(2G\), neither required to be homomorphic. To read the relative spin at \(x\) in one part use a seed \(I\) and base \(z\). Write
\[
   l=I+\sigma([x]-[I]),\qquad e=\operatorname{half}(l-x).
\]
Then \(x,l\) lie in the same doubling coset, and all \(x\) in one coset have the same anchor \(l\). For array \(U(r,s)=a'(r)b'(s)c'(r+s)\) the product on the square with lower corner \((z,x-z)\) and both increments \(e\) is \(c'(x)c'(l)\). This identity allows repeated positions. Use \(U_A(r,s)=S(r+s,-s)\), \(U_B(r,s)=S(-s,r+s)\), and \(U_C=S\) as in the [odd-order decoder](decoding-latin-clause-parities.md).

Draw two independent uniform seeds \(I,J\). Use (anchor seed, base) equal to \((I,J),(J,I),(I+J,I)\) in the three parts. Each pair separately is independent uniform. When the tested target \(x\) is independent uniform, conditional on \(x\) the anchor \(l\) is uniform in its coset, because conditional on \([I]\) its translate \(I+\sigma([x]-[I])\) is uniform there. Hence \(l-x\) is uniform on \(2G\) *independently* of \(x\). A fixed deterministic half of that difference suffices: \(x,x+e,l\) are each uniform. The independent base randomizes the first coordinate conditionally on \(x,e\). Thus each of the four queried cells is uniform on \(G^2\). A random choice of halves is unnecessary. The argument uses random anchors; for fixed anchors the assertion of cell uniformity need not hold.

Each relative-sign array is correct at a uniform target except with probability at most \(4\varepsilon\). Enumerate both signs independently for each part and coset to supply the prefixes \(a(l),b(l),c(l)\). For the correct choice of these \(3K\) signs and the correct sector, the average distance of the resulting ordinary codeword to \(T\) over the two seeds is at most \(12\varepsilon\), by a union bound over three relative-sign reads. Trying all seeds, all offsets and all sectors, restoring the sector and scoring yields distance at most \(13\varepsilon\) on the original table.

## Checks and scope

Run the [exact checker](../experiments/decoding_even_latin_clause_phases.py) with \(\texttt{python3 experiments/decoding_even_latin_clause_phases.py}\). It tests the individual square-query marginals by counting on five groups, all 13 sectors on those groups, an end-to-end cyclic coset-square recovery, twelve noisy cyclic comparisons, and exact line-wise recovery even when every anchor row and column is corrupted. A 64-element elementary abelian group exercises six independent carries and an error pattern concentrated on one diagonal. A separate test scrambles half of one inferred coboundary row and verifies that reliability screening removes precisely that offset.

All guarantees concern the full addition table and distance to \(P\). Preferred parity signs do not determine the location of a clause's forbidden corner. A satisfiable input can still have large phase distance, and the returned loss guarantee alone need not meet its gap threshold.
