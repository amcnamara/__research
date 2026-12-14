# A five-point obstruction to mixed Pfaffian counts

The three-readout pencil asks for an even principal set feasible in one alternating matrix and singular in another over the four-element field. Its five projective counts determine the number of witnesses. To compute those counts modulo eight, one might try multiplying principal Pfaffians of two independently adjusted lifts. A five-index obstruction already appears modulo four, on both outcomes of the original three-readout problem. [Pencil and five-count identity](quaternary-descent.md) · [Denominator descent criterion](quaternary-binary-line.md)

## QT-FOUR. A quaternary obstruction in the first lift from characteristic two

Let $`R=\mathbb Z[\omega]/4`$ with $`\omega^2+\omega+1=0`$. Its residue field modulo two is $`k=\mathbb F_4`$. Given a labelled alternating matrix $C$ over $k$, consider two skew-symmetric alternating matrices $L,M$ over $R$ reducing entrywise to $`C,\bar C`$, where the bar is Frobenius on $k$. Their higher bits are independent. A coefficientwise detector requires, for every even $S$,
```math
        \mathop{\mathrm{Pf}}\nolimits L[S]\mathop{\mathrm{Pf}}\nolimits M[S]
               =[\mathop{\mathrm{Pf}}\nolimits C[S]\ne0]\quad\text{in } R.
```
Modulo two the product always works by the field norm. Modulo four it can already fail to exist.

Suppose a principal restriction of $C$ is bipartite with shores of sizes two and three and cross-block
```math
 N=\begin{pmatrix}1&1&1\\1&\omega&\omega^2\end{pmatrix}.
```
The block $`[I_2\mid N]`$ represents the five points of the quaternary projective line. All its two-point bases are present. The same obstruction applies up to vertex permutations, diagonal congruence, or field conjugation. To pass between congruent charts, undo the primal scalings by any unit lifts and use the inverse scalings on the dual. In the residue field inversion of a nonzero scalar is conjugation.

Each lifted cross entry is a unit. The two-index tests force the paired cross entries to be mutual inverses. Apply inverse diagonal scalings in the two matrices to set the primal first row and first column to one, which also sets their dual partners to one. The scalings exist by solving along those four edges, a spanning tree. Their residues may be taken as one because the four residue entries are already one. Denote the other two primal entries by $x,y$, reducing to $`\omega,\omega^2`$. For a four-set using both rows and a pair of columns, the within-shore matching has weight zero in each lift: both factors lie in $2R$, whose square is zero. Thus its mixed product is the product of two ordinary $`2\times2`$ cross determinants, with their Pfaffian ordering signs canceling.

The minors against the first column require
```math
      (x-1)(x^{-1}-1)=1,\qquad (y-1)(y^{-1}-1)=1.
```
Consequently $x$ and $y$ solve $X^2-X+1=0$. Their distinct residues make $x-y$ a unit, so subtracting the two equations gives $x+y=1$ and hence $xy=1$. Now the minor for the final two columns has mixed product
```math
      (x-y)(x^{-1}-y^{-1})
          =-(x-y)^2/(xy)
          =-((x+y)^2-4xy)/(xy)=3\ne1\quad\text{in }R .
```
This contradicts feasibility of that four-set. Reduction modulo four therefore also excludes such an identity modulo eight.

**Mixing lifts.** Consider any finite $R$-linear combination of these products in the same pair of residue charts. The empty-set coefficient forces the scalars $`a_j`$ to sum to one. Write $`L_j=L_*+2D_j`$, $`M_j=M_*+2E_j`$. For each $S$ its product is affine linear in the corrections $`2D_j,2E_j`$, since $(2R)^2=0$. The combination equals the single product for $`L_*+2\sum_j a_jD_j`$ and $`M_*+2\sum_j a_jE_j`$ on every $S$. Thus the same five vertices exclude arbitrarily many such coherent lifted terms. This argument allows independently chosen higher bits in each pair.

**Detection and scope.** An explicit block up to permutation and scaling is found in $O(n^5)$ field operations by trying five labelled vertices and normalizing on the cross tree. A supplied feasible pivot on $U$ also transports the obstruction. A skew principal pivot on $U$ expresses every new principal Pfaffian as the old one at the symmetric difference divided by the unit pivot Pfaffian, with a sign depending only on the index sets and ordering. This identity follows from Pfaffian Schur complementation, or first over the rational function field of generic skew entries and then by specialization at a unit pivot. The two signs cancel in the product, and the pivot product is one. Both residue charts are pivoted on the same set. Deletion restricts the identity to the surviving indices. This gives a certificate check polynomial in the supplied pivot sequence and input size. Searching all pivot charts has no polynomial bound here. The coefficientwise obstruction still allows unweighted counts, cross-direction identities, larger Pfaffians with auxiliary coordinates, and superpositions from distinct residue charts.

## QT-INSTANCE. Both SAT outcomes carry the obstruction

Use ordinary vertices $`l_1,l_2,r_1,r_2,r_3,z`$. The real bipartite graph on the first five has edges from $`l_1`$ to all three $`r`$'s, and from $`l_2`$ to $`r_1,r_3`$. The three readout vectors for target $(1,0,0)$ are
```math
        p_1=e_z,\qquad p_2=e_{l_2}+e_z,\qquad p_3=e_{r_2}+e_{r_3}.
```
The TP denominator's ordinary block is $`A+\omega(p_2\wedge p_3)`$, so its first five vertices induce exactly $N$. This part is independent of the ordering of the two homogeneous readouts. In particular neither QL denominator chart descends to binary: a binary scaling of a full bipartite cross-block would make all entries one and make every cross minor zero, whereas this block has three nonzero $`2\times2`$ minors.

If $z$ has no neighbors, the support $`\{l_2,z\}`$ gives the target and induces even degrees. If its only neighbor is $`l_2`$, those same two vertices are forced active by the first two readouts. Then $z$ has odd induced degree regardless of all other choices. Thus one edge switches the answer while retaining the five-point obstruction. The rank-three readouts are independent in both cases. The pivot-minor obstruction answers a question about the proposed arithmetic representation; its presence does not decide SAT.

## QT-PAIR. Supplied sign and phase charts can disagree in a four-term Pfaffian

Kahn's uniqueness theorem applies to ordinary three-connected quaternary matroids. Geelen's switching statement for three-connected skew delta-matroid representations uses the ternary field. Neither statement supplies compatible integral phases for an arbitrary ternary/quaternary pair of skew matrices. [Kahn, 1988](https://doi.org/10.1112/blms/20.1.5) · [Geelen, *Principally unimodular skew-symmetric matrices*](https://www.math.uwaterloo.ca/~jfgeelen/Publications/pumatrices2.pdf)

Jin and Kim's published Theorem 5.7 asserts that an orthogonal matroid representable over both fields has a representation over the sixth-root-of-unity partial field. Even if an existential representation is available, the following pair illustrates the cost of finding compatible phases. On four indices set the complex skew upper entries
```math
 a_{12}=a_{34}=a_{24}=a_{23}=1,\qquad a_{13}=-1,\qquad a_{14}=-\omega
```
with $`\omega`$ now a primitive cubic root. Reduce this matrix modulo $`(1-\omega)`$ and $(2)$, giving skew matrices over $`\mathbb F_3`$ and $`\mathbb F_4`$. Every pair and the full four-set is feasible in each chart. The full integral Pfaffian is $`2-\omega`$, whose complex squared norm is seven. Both residue Pfaffians are nonzero. Since the six Eisenstein units map bijectively to $`\mathbb F_3^\times\times\mathbb F_4^\times`$, the indicated upper entries are uniquely forced if the given pair of charts is to be lifted entrywise by units. The resulting full Pfaffian fails the unit requirement. Units on the coordinates only multiply its value by a unit. This example has a different integral representation of the same support, with all upper entries one.

There is a precise issue with using the paper's Lemma 5.8(3) as an entrywise construction. Under the tract definitions in Examples 2.6–2.7 and the product in section 2, a formal sum of six copies of $1$ is null in the product of the two fields and has nonzero sum in the Eisenstein integers. An isomorphism of tracts must carry $1$ to $1$, so this already distinguishes the claimed tracts. Even at the arity needed for a four-term Wick relation, $`1+1-\omega-\omega`$ vanishes under both residue maps while its Eisenstein sum is nonzero. In the four-index example the paired field Pfaffian would lift to $`\omega`$, yielding that very discrepancy with $`2-\omega`$. This supplies a specific objection to the stated tract isomorphism and the inference of a lift from the *given representations*. It does not refute abstract existence as in Theorem 5.7, and none of QT-FOUR or QT-INSTANCE depends on the paper. [Jin and Kim, *Orthogonal matroids over tracts*, Forum of Mathematics, Sigma 13 (2025), e130, Examples 2.6–2.7, Theorem 5.7 and Lemma 5.8](https://doi.org/10.1017/fms.2025.10085)

The [finite checker](../experiments/quaternary_phase_transport.py) exhausts the 16 normalized pairs of lifts of the two slopes. Just one pair passes the two tests against slope one, and its remaining product is three. It checks the two terminal instances in both homogeneous charts against enumeration of all ordinary assignments and augmented principal subsets. The proof and experiment introduce no running-time improvement for unrestricted SAT.
