# Strictly incompatible Gram-selected pairs on a linear NAE core

There are connected satisfiable signed 3-NAE sources with minimum variable degree three, no duplicate clauses and at most one shared variable between any two rows, on which **every** optimum of the global signed-triangle Gram objective selects four edge-disjoint inconsistent triangles per 228 rows. The deciding correlations have margin \(3/8\). The reoptimized mean error on the selected signed edges is at least \(1/76\) for every tie rule. Some allowed choices attain equality. A procedure that removes duplicate clauses and repeatedly eliminates rows with a degree-one site leaves the entire source. A different, linear-time procedure recognizes relations on three sites, contracts them, and constructs a witness on the same printed input.

The Gram objective \(S\) is the sum of the three pairwise correlations of the signed unit vectors in each printed row. Minimize \(S\), optionally minimize the squared Frobenius norm on its optimal face, and in every row require the two least correlated literals to be opposite, meaning a pair of minimum correlation among the three. In the selected-edge relaxation reoptimize over a fresh Gram with error \((1+\langle u,v\rangle)/2\) for an evaluated pair \(u,v\). A failed parity test may return an independent fair raw word. [Original 21-row certificate](when-the-global-nae-gram-selects-an-odd-cycle.md) · [Role of the selected-edge objective](rounding-a-pair-of-covering-words.md)

## The printed linear source

Use a triangle on three types \(a,b,c\) and one further type \(z_e\) for each core edge \(e=ij\). For each of the six types \(x\) make four sites \(x_p\), indexed by \(p\in\mathbb Z/4\).

* For every \(p,e=ij\), print the primary row \(\operatorname{NAE}(i_p,j_p,z_{e,p})\).
* For each of the six incidences \(i\in e\) and each \(t=1,2,3\), introduce one site \(w_{iet}\) and print the four rows \(\operatorname{NAE}(i_p,\neg z_{e,p+t},w_{iet})\). Indices are taken modulo four.
* For each type \(x\) and each three-element subset of its copies, use those three ports in a separate Fano plane with its port line removed. Explicitly, introduce four new exterior sites. Match the three ports to the three perfect matchings of the exterior \(K_4\). For each matched edge print the all-positive NAE row consisting of its port and the two endpoints. This gives six rows on seven sites and no row containing two ports. [Fano port relation](finding-boundary-periods-by-doubling-native-spin-regions.md)

The resulting block has \(12+72+144=228\) rows and \(24+18+96=138\) sites. Two different helper rows involving the same \(w_{iet}\) have distinct copies at both other sites. Each ordered core-copy and edge-copy pair lies in a unique primary or shifted row for its incidence. Within a Fano packet each exterior pair appears once and each port-exterior pair at most once. Each of its rows contains just one site used outside the packet. These facts prove linearity of the row scopes. The twelve core copies have degree fourteen, the twelve \(z\) copies thirteen, the eighteen \(w\)'s four and the ninety-six exterior sites three.

Join \(k\) blocks in a chain by identifying \(c_0\) in each block except the last with \(a_0\) in the next. The source is connected, still linear, and has \(137k+1\) sites, maximum degree at most 28 and \(456k\) ordinary clauses in the complementary OR encoding. Perfect Boolean assignments exist. Choose any core bits consistent at the joins, use the same bit on each type's four copies, and choose \(z_e\) opposite to one core endpoint. Set each \(w_{iet}\) opposite to its core \(i\) and the four exterior bits of a packet opposite to its common port. This satisfies every native row. Arbitrary fixed literal switches transport the construction and all its conclusions.

## A sum of squares for the full optimal face

On one Fano packet with port vectors \(u_1,u_2,u_3\), the correlations in its printed rows sum over all pairs of the seven sites except the three port pairs. Thus its objective has the identity
\[
 S_{\rm Fano}+13/2=
   \tfrac12\left\|\sum_{v\in{\rm packet}}v\right\|^2+
   \tfrac12\sum_{1\le h<j\le3}\|u_h-u_j\|^2.
\]
Write \(\bar x=(\sum_p x_p)/4\), \(\delta x_p=x_p-\bar x\), and \(D_x=\sum_p\|\delta x_p\|^2\). In the four packets on one type every pair of copies occurs twice as ports. Their difference penalties sum to \(4D_x\).

The following identity holds for every feasible Gram on one block:
\[
\begin{aligned}
 S+264={}&\tfrac12\sum_p\|a_p+b_p+c_p\|^2\\
 &+\tfrac13\sum_{i\in e,p,t}\|i_p-z_{e,p+t}+\tfrac32w_{iet}\|^2\\
 &+\tfrac12\sum_{\rm packets}\left\|\sum_{v\in{\rm packet}}v\right\|^2
   +\tfrac83\sum_x D_x
   +\tfrac23\sum_{i\in e,p}\|\delta i_p+\delta z_{e,p}\|^2 .
\end{aligned} \tag{1}
\]
To verify the shifted terms, expansion of the first two sums supplies all core-core and helper correlations. The remaining mixed coefficient at incidence \(i\in e\) is
\[
 \sum_p\langle i_p,z_{e,p}\rangle-
 \tfrac13\sum_{p\ne j}\langle i_p,z_{e,j}\rangle
     =\tfrac43\sum_p\langle\delta i_p,\delta z_{e,p}\rangle .
\]
Complete these centered squares and use that each of the six types belongs to two incidences. This uses \(4/3\) of the \(4D_x\) coefficient supplied by the packets, giving (1). The constant is \(4\cdot27+24\cdot13/2=264\).

For equality take equilateral unit cores summing to zero, and use the same vector for the four copies of a type. Let \(q\) be orthogonal to the core plane with squared norm \(15/16\). Set \(z_e=-(i+j)/4+q\) and \(w_{iet}=-2(i-z_e)/3\). These are unit vectors. On a packet with common port vector \(x\), set two exterior vectors to \(-3x/4+h\) and two to \(-3x/4-h\), using a vector \(h\) orthogonal to the preceding three-dimensional space with squared norm \(7/16\). Now all squares vanish. This gives a rational rank-four Gram. Permuting the equilateral palette at each join allows simultaneous attainment throughout the chain.

The optimum equals \(-264k\). Every optimal Gram has \(D_x=0\) for every type in each block. Its core-sum squares force the three pairwise core correlations to be \(-1/2\); its helper squares force \(\|i-z_e\|=3/2\) and hence \(\langle i,z_e\rangle=-1/8\). Each primary row therefore selects its two core copies, strictly by \(3/8\). Their three required oppositions contradict each other around each of the four triangles. The argument includes every optimal face tie-break.

This also tolerates objective error. If one block has right side \(E\) in (1), then \(|\langle i_p,j_p\rangle+1/2|\le E+\sqrt{2E}\) by the core-sum square. For each \(i,e,p\) some shifted helper residual has norm at most \(\sqrt E\). Also \(\|z_{e,p+t}-z_{e,p}\|\le\sqrt{3E/4}\) by the centered type term. It follows that \(|\|i_p-z_{e,p}\|-3/2|\le2\sqrt E\) and \(|\langle i_p,z_{e,p}\rangle+1/8|\le7\sqrt E/2\). When \(E\le1/4096\) all twelve primary margins exceed \(1/4\). Total feasible score at most \(-264k+k/8192\) guarantees this in at least half the blocks.

## Error of the selected edges and actual source loss

For any three reoptimized unit vectors, their three opposition errors sum to at least \(3/4\) by the squared norm of their sum. The \(4k\) forced triangles thus contribute at least \(3k\), giving mean error at least \(3/228=1/76\). Integrally at least \(4k\) chosen pairs fail on every bit word. For the registered native NAE gap \(g_F=\gamma_{\rm 3SAT}/(2+4J\Delta)\), the proper distinct-site OR source has \(\gamma_{\rm 3SAT}\le1/8\) by a fair assignment, so \(g_F\le1/16\). In particular \(1/76>g_F^2\), and it even exceeds \(\sin^2(\pi g_F/2)\le\pi^2/1024\). [Native gap conversion and thresholds](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

The value \(1/76\) is attainable with favorable choices in the other rows at **every** optimal Gram. In a shifted helper row choose \(i_p,w_{iet}\), one of the two pairs tied at \(-3/4\). For each packet row there is always a minimum-correlation pair containing its port. Indeed the four exterior vectors sum to \(-3x\). For any two of them \(u,v\), the other two have sum of norm at most two, so \(\|u+v\|\ge1\) and \(\langle u,v\rangle\ge-1/2\). Also \(\langle x,u+v\rangle\le-1\), so some port-exterior correlation is at most \(-1/2\). Choose such a minimum port pair. In the selected-edge relaxation keep equilateral cores and synchronized copies, set \(w_{iet}=-i\), and give each exterior the negative of its port type. Every selected nonprimary edge then has zero error, and the primaries attain \(3k\). In the analogous integral assignment choose two core bits of one value and the third of the other in each block, extending across joints. The direct Boolean extension above satisfies all native clauses while violating precisely \(4k\) of these selected pairs. Thus the minimum ordinary loss of the source itself is zero.

Every exact pair-consistency attempt encounters a contradiction. For an independent fair fallback, the ordinary loss \(f\) on \(228k\) proper NAE rows has mean \(57k\). The maximal passing threshold is \(228k/8=57k/2\). Flipping one site changes at most its native degree many failures. From the degree list, the sum of squared degrees on the chain is \(5532k+392(k-1)\). Bounded differences gives
\[
 P_{\rm fair}(f<57k/2)
 \le \exp\!\left[-\frac{2(57k/2)^2}{5924k-392}\right]<e^{-k/4}.
\]
For at most \(T\) attempted words including fair fallbacks, the passing probability is at most \(Te^{-k/4}\). On the compiled YES target the low-loss event has mass at least \(1-0.55^N\) for \(N=\lceil\sqrt{593k+1}\rceil^2\). Thus any physical completion has full importance moment at least \((1-0.55^N)^2 e^{k/4}/T\). This prices the stated source-pair rule. Direct rounding of original vectors is a separate selection rule. [Original physical passing mass](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

## Recognition, contraction and the exact packet weights

The printed rows alone expose the six-row packets, even under variable relabeling, row permutation and literal switches. Join degree-three sites when both occur in a row. The components are disjoint exterior \(K_4\)'s. For each, collect its six incident rows, identify the three remaining ports, and enumerate all sixteen private fillings for every port word. In unswitched coordinates the generating polynomials for the number of ordinary failures are
\[
 A(t)=5+6t+4t^3+t^6\quad\text{on equal ports},\qquad
 B(t)=10t+5t^2+t^4\quad\text{on mixed ports}.
\]
For example take the three matchings of \(\{0,1,2,3\}\) as \(01|23,02|13,03|12\). Each term counts assignments to these four bits with its indicated number of monochromatic matching triples. The table's two surviving zero-loss port profiles specify signed equalities, recoverable even on a switched packet. Across the four packets attached to a type with \(r\) one-bits among its copies, exactly \(r(4-r)\) of their port triples are mixed. Minimizing private loss gives exactly \(r(4-r)\). Summing private weights at \(0<t<1\) yields the ferromagnetic \(K_4\) factor \(A(t)^4[B(t)/A(t)]^{r(4-r)}\), since
\[
      A-B=(1-t)^2(5+6t+2t^2+2t^3+t^4)>0 .
\]
This factor concerns the native exponentiated clause loss.

Propagate the signed equalities and contract the copies in the remaining rows. Combine duplicate quotient rows with their multiplicities, allowing a simultaneous sign reversal of a whole NAE row. Each of the \(21k\) distinct quotient rows has multiplicity four. Its shifted helpers are now private, and after their rows are removed each \(z_e\) has one remaining primary row. Peeling the quotient and filling its variables in reverse order gives a witness. Lift through the signed relations and a stored zero-loss exterior filling for each packet. All operations take linear time at the stated degree bound. The gram obstruction survives ordinary degree-one peeling on the original source, while this additional recognition reconstructs a perfect word.

The checker expands all 9,591 symmetric entries of the rational certificate on the unit diagonal, verifies its rank-four primal, and checks the literal incidences and degrees on three chain sizes. It tests the sharp selected error and both packet polynomials, verifies 256 switched Boolean witnesses, and recovers witnesses from sixteen shuffled, switched and relabeled inputs using only their printed rows. [Reproducible checks](../experiments/gram_on_a_linear_nae_core.py)

    python3 -B experiments/gram_on_a_linear_nae_core.py
