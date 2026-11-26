# The exceptional offset of binary clauses at deficiency one

Use $E=(\mathbb F_2^2)^m$, with one two-bit value per binary clause. Subtract its forbidden value at each site, so a solution is a word with all sites nonzero. If the forbidden offsets vary freely, the possible instances for fixed normals are the cosets $b+C$ of the assignment direction $C\subseteq E$. Changing the assignment origin preserves this coset. Literal normals at a site may be dependent or zero.

## OM-PATH. A direct formula and a list of path witnesses

Write $r(I)$ for the rank of the normals on a site set $I$, and suppose the maximum of $|I|-r(I)$ is one. There is a unique smallest set of deficiency one. Indeed deficiency is supermodular, so the intersection of any two sets attaining one also attains one. This set can be found by successively deleting a site whenever the remaining family still contains a deficient subset, using the maximum-independent-transversal test. Each witness on the smallest set extends through the exterior. For each exterior subset $J$, the inequality on its union with the smallest set shows that its normals modulo the core span have rank at least $|J|$. Choose independent exterior representatives in that quotient. Once the core values are fixed, their good equations can all be imposed by solving a linear system. In the rest of the note $m$ counts only core sites. Here $\dim C=m-1$ and every proper subfamily has rank at least its cardinality.

Choose any unmatched site and a basis of independent literal representatives on the other $m-1$ sites. Such a basis exists by the proper-subfamily inequalities. Translate their good values to the coordinate origin and write $y_i$ for the resulting deviations. The matched guards now read $y_i=0$ or $(Ay)_i=c_i$. At the unmatched site let $P$ collect the two normals in $y$ coordinates. If the origin already avoids its forbidden value it is a witness. Otherwise its forbidden value in these coordinates is $Py=0$ and any $Py\ne0$ suffices.

For $m>1$ form the graph with arcs $i\to j$ at nonzero off-diagonal $A_{ij}$. Declare every $i$ with $Pe_i\ne0$ a root and choose a breadth-first forest from the roots. All matched sites are reached. Otherwise their reached set $R$, together with the unmatched site, has all normals in the coordinate span on $R$. This proper site set would have deficiency one. The same argument rules out an empty root set. Write $H_i$ for the unique root-to-$i$ path in the forest, **including both endpoints**. The only potentially rejecting mark vector is given directly by
$$
                     c_i^*=1+\sum_{j\in H_i} A_{ij}.                    \tag{1}
$$
If $c\ne c^*$, take a mismatching $i$ of minimum distance from the roots. The incidence vector $1_{H_i}$ is a witness. A strict ancestor $k$ on that path sees its prefix $H_k$ and exactly one additional outgoing arc on the path, to its successor. A forward arc skipping a vertex would contradict the breadth-first distances. Its active equation is therefore satisfied at $c_k^*$. The terminal value is $\sum_{j\in H_i}A_{ij}=c_i$ by the mismatch. Every other matched guard holds at its default. The path contains one root, so $P1_{H_i}\ne0$. At $m=1$ the core has zero rank and the unique failing offset is its single local zero.

Thus after translating the matched good literals, zero and the $m-1$ fixed path vectors cover every normalized offset except one. The origin normalizes all $m-1$ matched first coordinates, while the necessarily failing value at the unmatched site specifies both its coordinates. Formula (1) specifies the remaining $m-1$ bits. Undo the change of origin to obtain the possible exceptional coset in the unreduced coordinates. Any genuinely rejecting coset is independent of the basis, the unmatched site and the forest. When every coset accepts, different choices can produce different candidates. The formula also applies to a single prescribed readout on its reachable vertices. [Earlier cofactor description](one-readout.md#or-mark-at-most-one-obstructing-configuration-on-the-reachable-sites)

One can simultaneously check **all shortest paths** for a fixed unmatched site and matching. For a candidate $c$ and each terminal $i$, use the layered shortest-path graph to propagate the parity of $\sum_{j\in H}A_{ij}$ along every root-to-$i$ shortest path $H$. Two states per vertex suffice for that terminal. If some path violates (1), take its shortest violating prefix, evaluating each prefix with its own terminal row. The preceding witness proof applies. If every path agrees, the residual test still remains.

## OM-ARF. An intrinsic formula for an isotropic core

Set $q(w)=\sum_i {\bf1}_{w_i\ne0}$ in the binary field. At one site with coordinates $(u,v)$, its summand is $u+v+uv$. The polar form $\omega(x,y)=q(x+y)+q(x)+q(y)$ is the nondegenerate alternating form pairing the two coordinates at each site. Both functions are invariant under independent invertible linear recodings of the sites.

If $\omega|_{C\times C}=0$, there **always is** an exceptional coset, and the following basis-free rule identifies it exactly. Solve the affine linear system
$$
        \omega(b,u)=q(u)\qquad(u\in C).
$$
Here $q$ is linear on $C$, so testing a basis suffices. The solution set is an affine translate of $C^\perp$ and consists of four cosets of $C$. On each, $q$ is constant. Exactly one has $q(b)\ne m\bmod 2$. This is the rejecting coset, and every other coset has a constructive path witness.

Indeed the Gauss sum over $E$ factors over the sites as $(1-3)^m=(-2)^m$. On a coset $b+C$ its summands are $(-1)^{q(b)}$ times a linear character of $C$. The character sums to zero unless the displayed conditions hold, when the contribution is $2^{m-1}(-1)^{q(b)}$. Summing the four surviving signs gives $2(-1)^m$, proving the asserted three-to-one split. Full-support words have $q=m\bmod 2$, excluding the opposite coset. OM-PATH proves that no other coset can fail. Linear algebra and four evaluations find the answer.

**Exact scope of quadratic separation.** On a minimal core an affine coset $b+C$ admits a Boolean polynomial of degree at most two that is zero on the full-support alphabet and identically one on $b+C$ if and only if $C$ is isotropic and $b+C$ is the exceptional coset above.

Every quadratic vanishing on all full-support words is a sum of local hole indicators $1+q_i$. To see this, replace each local quadratic term $u_iv_i$ by $1+u_i+v_i$ on the nonzero local alphabet. The functions $1,u_i,v_i$ there are linearly independent. Their tensor products are independent on the full product alphabet, so the reduced polynomial must be zero. If the selected indicators have support $I$, constancy on $b+C$ forces the projection of $C$ on $I$ to be isotropic by polarizing the quadratic. For nonempty proper $I$ that projection has dimension at least $|I|$ by minimality, hence exactly $|I|$ by isotropy. Every coset of such a Lagrangian subspace contains a full-support word on $I$. In detail, its kernel on a subfamily $J\subseteq I$ lies in the symplectic coordinates on $I\setminus J$ and has dimension at most $|I|-|J|$. Therefore the normals of the projected Lagrangian have rank at least $|J|$ on every $J$. Choose independent representatives on all sites and set those local coordinates to one. This conflicts with the separator being one on every point in the projected coset. Thus $I$ must be all sites, yielding the isotropy hypothesis and the opposite constant parity. Conversely $m+q$ gives this separator on the exceptional isotropic coset.

**Nonisotropic failures with every nontrivial cut of dimension at least three.** On an even number $n\ge6$ of matched bits take the clauses allowing $y_i=0$ or $y_{i+1}=1$, cyclically. Add a binary site that requires at least one of the parities $p^Ty,q^Ty$ to be one, for $p=\mathbf1$ and any nonzero even-weight $q\ne p$. Activation follows the successor, so the only matched assignments are zero and the all-ones vector. Both parities vanish at each. Every site has two independent normals.

For a nonempty proper subset $J$ of cycle sites, its normals span exactly the coordinates in $J\cup(J+1)$. Its rank is $|J|$ plus its number of cyclic intervals. For a set also containing the unmatched site and with $1\le |J|\le n-2$, two or more intervals already give rank at least $|J|+2$. For one interval the dense $p$ adds a direction outside those $|J|+1$ coordinates. The unmatched singleton has rank two. Thus every side $I$ of size at most $m-2=n-1$ has rank at least $|I|+1$ if nonempty. Deleting any single site leaves full rank $n$. The whole family is a minimal deficiency-one core. Across any partition with both sides of size at least two,
$$
 \dim(\langle I\rangle\cap\langle\bar I\rangle)
     =r(I)+r(\bar I)-n\ \ge\ 3.
$$
Here the spans refer to literal normals on the indicated sites. The restricted alternating form has matrix equal to the binary cycle adjacency plus $pq^T+qp^T$. The first summand has nullity two since its kernel vectors repeat with period two. The second has rank two, giving alternating rank at least $n-4$. This gives unbounded ranks and rules out splitting these failures along a one- or two-dimensional normal intersection with two nonsingleton sides.

**Static separators on the nondecomposable family.** Choose $q=e_0+e_{n/2}$. Every Boolean polynomial zero on all full-support words and one on the rejected coset has degree at least $\lceil\log_2(n/2)\rceil$. Indeed a multilinear polynomial of degree $d$ zero on the product alphabet can be written as a sum of local hole indicators times multipliers of degree at most $d-2$. Successively replace a monomial containing $u_iv_i$ by the corresponding multiple of $1+u_i+v_i$. Each replacement subtracts a multiple of the hole indicator, and the remaining polynomial must vanish by local tensor independence as above.

Parametrize the rejected coset by $y$, pin $y_0=1$, $y_{n/2}=0$, and set the vertices strictly between $n/2$ and $n$ to zero. The last site is always good because $q^Ty=1$. The surviving hole indicators are $1+y_1$, the implications $y_i(1+y_{i+1})$ for $1\le i<n/2-1$, and $y_{n/2-1}$. Thus substituting into the claimed separator gives a degree-at-most-$d$ static Boolean Nullstellensatz refutation of the pebbling contradiction on a directed line with $n/2-1$ vertices. Multilinearization of each product can equivalently be performed with the Boolean axioms at the same degree. The established pebbling/Nullstellensatz theorem equates minimum degree over the binary field to the space of a visiting reversible pebbling. On an $N$-vertex line that space is $\lceil\log_2(N+1)\rceil$. The resulting lower bound concerns the static separator and allows any number of its terms. [De Rezende et al., CCC 2019, Theorem 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.18/LIPIcs.CCC.2019.18.pdf) · [Line bound, Proposition D.4.12](https://jakobnordstrom.se/docs/publications/SFdR_PhDthesis.pdf)

## Chart-independent selector equations

Identify offsets modulo translations with linear functionals on $K=\ker(\bigoplus E_i^*\to C^*)$, where the map collects all local normals. For each choice of nonzero local covectors $v_i\in E_i^*$, their good equations on the unshifted assignment are $v_i(x_i)=1+v_i(b_i)$. The original clause is the union of these good equations as $v_i$ ranges over all three covectors. Let $T=\bigoplus_i\langle v_i\rangle$. For this selector the dependency space is $K\cap T$. Its system is inconsistent exactly when $q(w)+b(w)=1$ for at least one $w\in K\cap T$, with $q$ again the parity of nonzero sites, now on the dual local spaces. The function $q+b$ is linear on $T$. A rejecting offset must meet this condition for every selector. It is enough to impose it on those with $\dim(K\cap T)=1$, by the consistent maximum-rank transversal lemma. Equivalently the offset functional must take value $1+q(w)$ on each generator of one of these one-dimensional intersections. This condition is intrinsic under local basis changes. Its unrestricted polynomial-time test, or an unrestricted alternative to testing the exceptional coset, remains open. [Consistent maximum-rank transversals](existential-encodings.md#ex-cover-a-nonlocal-certificate-for-each-accepted-boundary)

## Finite checks

An independent direct enumeration generated every $(m-1)$-dimensional subspace of the $2m$ binary coordinates in reduced row-echelon form, retained exactly those with the minimal-core projection ranks, and formed all cosets containing a full-support word by reducing the $3^m$ local words modulo the row space. The check compared the unique possible missing coset with (1), using the last site as unmatched, an independent matching on the other sites and a breadth-first forest. For isotropic cores it also enumerated the four quadratic-character cosets and identified the unique opposite sign.

| Sites | Minimal directions | Isotropic directions | Directions with a rejecting coset |
|---|---:|---:|---:|
| 1 | 1 | 1 | 1 |
| 2 | 9 | 9 | 9 |
| 3 | 387 | 189 | 351 |
| 4 | 65,853 | 7,857 | 44,469 |

All comparisons agreed, including the 2,107,296 distinct core/coset instances at four sites. These are counts of labelled subspaces with the two local coordinates distinguished.

The [executable enumeration](../experiments/offset_markings.py) reproduces these counts.
