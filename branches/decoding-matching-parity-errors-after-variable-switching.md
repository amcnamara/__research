# Decoding switched clause parities with matching errors

On the connected regular scopes of the near-parity construction, the signed right sides determine exactly four words whose missed equations are pairwise disjoint. If the incidence girth is at least 14, degree-two Boolean linearization and all its degree-three multiples project onto **every raw word**, for every choice of right sides. A uniform formal solution therefore has exponentially small probability of passing the signed verifier. On the switched 361-clause example with shorter cycles, the identical degree-two algorithm recovers all four genuine words. On a growing connected degree-15 family it recovers them under every switch and every matching of errors. Enumerating four candidates and evaluating the original clauses gives an actual witness whenever the planted word satisfies them. The general switched high-girth decoder remains open. [Regular scopes, signs and original finite example](blind-parity-bases-on-sources-where-every-witness-is-near-parity.md)

## Exact solutions and the specified linearization

Write \(s=Dn\) for the number of signed proper OR clauses on three parts of \(n\) sites each, \(A\) for their unsigned binary incidence and \(b_i=1+\operatorname{parity}(f_i)\) for the right side obtained from false corner \(f_i\). In the switched construction \(b=Aw+\mathbf1_E\), where \(E\) is a matching and \(w\) is perfect. The decoder receives only \(A,b\). The verifier may use every literal. Let \(G\) consist of zero and the three constant flips of two parts. The scope estimate \(|Av|\ge(7D/36)\min_{g\in G}|v+g|\) holds for every word. Take \(D\ge24\).

If \(b+Ax\) is also a matching, its symmetric difference with \(E\) has maximum site degree two. Put \(v=x+w+g\) with least weight \(d\). Every row of \(Av\) meets a site of \(v\), hence \(|Av|\le2d\). The estimate forces \(d=0\), and all four translates of \(w\) have the same errors. Each ordinary loss occurs on an error row. Among the four translates exactly one realizes the forbidden corner of each error row, so the four losses sum to \(|E|\). When the error positions are known, deleting them leaves full row rank modulo \(G\) by the same argument with degree one. Before switching, the displayed right sides identify those positions directly. [Soundness and known-gauge elimination](blind-parity-bases-on-sources-where-every-witness-is-near-parity.md#scopes-with-long-dependencies)

Over \(\mathbb F_2\) set \(e_i=b_i+\sum_{a\in i}x_a\). For each touching row pair impose \(F_{ij}=e_i e_j=0\). Reduce \(x_a^2=x_a\), replace each squarefree monomial by a separate coordinate and fix the empty coordinate to one. At degree three also impose the linearized \(x_tF_{ij}=0\) for every site \(t\). An actual solution gives its monomial values. Gaussian elimination in decreasing degree gives the exact affine projection of the formal solution set.

## All cubic cancellations at large girth

Let \(N\) be the total number of sites and \(c\) the number of touching row pairs. For a set \(U\) of three rows let \(h(U)\) count its touching pairs and set \(H=\sum_{|U|=3}(h(U)-1)_+\). The ranks of the two lifted systems, counting their constant columns, are
\[
                c,\qquad (N-1)c-H .
\]
Their row spaces contain no nonzero affine polynomial in the raw bits, including the constant one.

In the highest degree the squarefree algebra has \(x_a^2=0\). Denote its product by \(\wedge\) and let \(a_i\) be the sum of the three site vectors of row \(i\). Two touching rows \(i,j\) have a common site \(v\) and two other sites on each arm. A pair of sites obtained by taking one from each arm has a unique length-four incidence path. Its product occurs in \(a_i\wedge a_j\) and in no other leading quadratic. This proves independence at degree two.

Consider a leading cubic cancellation
\[
             \sum_{i\sim j} f_{ij}\wedge a_i\wedge a_j=0,
\]
where \(f_{ij}\) is a linear form. Fix \(i,j\). The incidence ball of radius six about \(v\) is a tree. All paths of length at most four starting on an arm are inside this ball. If \(t\) is outside \(i\cup j\) and occurs in no further row touching that union, choose one site \(a,b\) on each arm at distance greater than four from \(t\). Indeed, when \(t\) is in the ball its path attaches to the union at a single site, at distance at least four. Choose arm sites different from that attachment. Outside the ball every arm site already has the required distance. The coefficient of \(x_t x_a x_b\) is exactly \(f_{ij,t}\), which must vanish.

If a third row \(k\) meets a peripheral site of \(i\), let \(a\) be the other peripheral site of \(i\), \(b\) either peripheral site of \(j\), and \(t\) either outside site of \(k\). In \(x_a x_b x_t\) the pairs \(a,b\) and \(a,t\) each have a unique length-four path, while \(b,t\) are farther apart. Thus \(f_{ij,t}=f_{ik,b}\), independently of both choices. If \(k\) instead meets \(v\), choosing one peripheral site from each of its three arms gives
\[
                   f_{ij,t}+f_{ik,b}+f_{jk,a}=0.
\]
Varying each choice separately shows that each coefficient is constant on the two outside sites. The same statements cover attachment to the other arm. A site outside \(i\cup j\) adjacent to it through one row has a unique such row.

Consequently every connected triple of rows contributes \(h(U)-1\) freely chosen cancellations. They are the differences between two copies of the same \(a_i\wedge a_j\wedge a_k\), obtained by multiplying two of its touching pairs by the remaining row. Subtract these identities for all triples. For each pair the remaining \(f_{ij}\) is supported on \(i\cup j\). A mixed triple of sites spanning both arms lies in no other union of two touching rows: its minimal incidence tree uses both \(i,j\). Comparing the coefficient for the two peripheral sites on one arm and one on the other forces equality of the two coefficients on the first arm. Likewise on the second. The coefficient at \(v\) and one site on each arm then forces \(f_{ij,v}\) to equal the sum of these two arm coefficients. Hence \(f_{ij}\in\operatorname{span}(a_i,a_j)\). These final two cancellations per pair are independent. The preceding triple cancellations are independent modulo them because their coefficients on the outside sites determine every triple's parameters.

All the identities lift to the actual Boolean ring with any affine offsets. The two paired products on a row triple become equal copies of \(e_i e_j e_k\), and \(e_i F_{ij}=e_j F_{ij}=F_{ij}\). Thus every cancellation of leading cubics reduces to the span of the original quadratics. Their leading terms were independent. This proves both ranks and the assertion about affine consequences. In particular every specified raw word extends to a formal solution, including a word with two colliding errors.

## Passage under the original signed verifier

Uniform sampling of the lifted affine space gives a uniform raw word because all fibers of a linear projection have the same size. On **each** fixed degree-\(D\) signing its mean ordinary loss is \(s/8\), and changing one independent bit costs at most \(D\) rows. The bounded-difference inequality gives
\[
 \Pr\{V<3s/32\}\le
 \exp[-2(s/32)^2/(3nD^2)]=e^{-n/1536}.
\]
Even after \(\lfloor n/64\rfloor\) sign-informed edits the bound is \(e^{-n/6144}\), since the original loss must have been within \(s/64\) of the passing region. Conditional uniform trials multiply the bound by their number \(T\). Each original five-row physical law assigns the passing event mass at least \(1-2^{-18s}\). Event Cauchy–Schwarz therefore gives full second moment at least \((1-2^{-18s})^2e^{n/6144}/T\) with arbitrary source-preserving completion. [Native event bound](odd-source-row-bases-on-satisfiable-high-girth-clauses.md#native-second-moment-further-pins-and-reporting-edits)

Rounding from the projected equations and the incidence alone has the same bound on some variable switch, even for a nonuniform output law. Average over a uniform switch of one fixed instance: the unswitched image of each sign-independent candidate is uniform. A procedure can still use the full right sides to select an exceptional raw word. Exhaustive matching-error search, followed by checking the four words, succeeds on the promised family.

## Quadratic decoding on a growing switched family

Use a packet with sites \(A_i,B_j,C_{i+j}\) and all 25 rows over \(\mathbb Z/5\). For **each** matching in the packet the degree-two system in the planted-zero gauge has exactly the two-dimensional space of even part flips as its raw projection. Here is a finite binary certificate with reproducible enumeration. Visit the five \(A\)-sites in order. Skip each, or take any of its five rows whose \(B,C\) sites are both unused. For each leaf, put ones on its selected right sides and build the 150 touching-row products in the squarefree basis of size \(1+15+105=121\). Eliminate higher monomials first. The numbers of leaves of sizes zero through five are \(1,25,150,250,75,15\). **Every** leaf has 13 independent projected equations annihilating exactly the four indicated words. Substitution \(x\mapsto x+w\) is an invertible degree-preserving map on Boolean polynomials, including its action on affine constants. The same certificate works at every unknown switch. [Finite certificate](../experiments/check_decoding_matching_parity_errors.py)

For odd \(q\ge5\) take three parts indexed cyclically and outer scopes \((A_i,B_{i+j},C_{i+2j})\) for \(j=0,1,2\). They are connected, regular and linear. Their kernel consists of the four even part flips. Indeed the first two equations give \(B_i+B_{i+1}=C_i+C_{i+2}\). Taking two consecutive differences and using \(j=2\) shows that each sum of four successive \(C\) bits is zero. Thus \(C\) has period four and is constant since \(q\) is odd. Then \(B\) and \(A\) are constant as well.

Give each site five clones and replace every outer row by the 25-row packet on its three clone sets. The resulting \(15q\) sites and \(75q\) clauses are connected, linear and degree 15, with incidence girth six. A global matching restricts to a matching in every packet. Consequently every degree-two projection agrees with the planted parity on every row: its difference from the plant is constant on each clone set and gives an even flip on each outer triple. The outer kernel leaves just four candidates, all genuine. The algorithm applies Gaussian elimination directly to \(A,b\); it needs neither labels for packets nor a planted coordinate system. Scoring the four candidates returns the best signed word. Even for arbitrary forbidden corners with those parities, all four lose at most \(|E|\le5q<3(75q)/32\). When the signs preserve a planted perfect word the best loss is zero. The short cycles of this construction supply a separate family from the large-girth theorem.

On the earlier 361-row fixture, arbitrary variable switching and relabeling preserve the quadratic rank 1,531, including 55 independent projected equations on 57 sites. The recovered losses are \(0,0,0,1\). On the \(q=5,7\) packets with maximum-size matchings the four losses were \(0,6,8,11\) and \(0,9,11,15\). The checker verifies all twelve candidates on both physical printers (221,936 literal rows). It also tests the rank formula on 16 systems, including one with cubic row-intersection graph and incidence girth 16, and checks prescribed raw lifts against 40,512 independently computed truth-table differences. [Projection and extraction](../experiments/decoding_matching_parity_errors.py) · [Executable tests](../experiments/check_decoding_matching_parity_errors.py)

    python3 -B experiments/check_decoding_matching_parity_errors.py
