# The boundary of a short row set in the repaired signed socket lift

On the registered complete SAT lift, the short-row boundary bound improves from \(|\partial F|>|F|/2\) to **\(|\partial F|>9|F|/10\)** over the same range \(1\le |F|\le H=\lfloor(100D)^{-64}L\rfloor\). The failure probability is below \(1/128\) at the registered replication. A single event in the original signed matchings works for every successful choice of the separated repairs. With the other events from the parent reduction, the joint NO probability of the native moment obstruction and the ordinary verifier gap remains at least \(13/16\). [Original lift, sizing and probability budget](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md)

The resulting index degree is \(d=\lfloor171H/580\rfloor\). The positive zero-loss functional has degree \(2d\) on both native printers. The finite deduction from nine-tenths growth is checked in Lean. The earlier certified index degrees on this lift were \(\lfloor H/8\rfloor\) and \(\lfloor(3H+8)/20\rfloor\). On row sets of size at most \(L^\alpha\) for any fixed \(0<\alpha<1\), the worst boundary-to-size ratio is \(1-\Theta_{D,\alpha}(1/\log L)\) on the successful event. The upper bound comes from an explicit logarithmic-size set of received rows. [Nine-tenths degree transfer](../lean/ShortParityNineTenths.lean) · [Earlier radius proof](short-row-boundaries-and-signed-parity-moments-in-lean.md)

## Count returns to an exposed vertex

There are \(P=mL\le L^{5/4}\) pivots, thirty named rows at each pivot and two exterior ports per row. The exterior degree is \(D=3{,}571{,}320\). In each signed base type there is an independent uniform bijection between its left ports and its labelled right sockets, with at least \(L\) positions. Forgetting the right socket labels gives the actual quota-preserving shuffle. After any adaptive transcript of distinct matches drawn from either end, every completion of each remaining bijection has the same probability. Its number of completions is the factorial of its remaining size. In particular, for \(b\) specified free left ports and \(a\) admissible free right sockets out of \(N\), the conditional probability that all ports hit the admissible set is \((a)_b/(N)_b\), with falling factorials. A query to an already revealed socket uses its recorded mate.

Represent a selected row by its two pivot-to-exterior edges. For a connected selection of \(k\) rows take a rooted plane spanning tree of their adjacency by a common pivot or exterior. Specify the root row in \(30P\) ways. For every downward step specify one of the three sites of the parent row. At a pivot, one of its thirty local row numbers determines the child. At an exterior, one of its at most \(D\) local sockets determines a left port and hence a child row. There are at most \(4^{k-1}\) plane tree shapes. This gives at most \(30P(12D)^{k-1}\) descriptions. The actual shared site and all local numbering are available as the tree is explored. Only the root pivot is initially known.

On first reaching a row, expose its two matched pairs, reading an already known pair directly. A step through an exterior may reveal one of these pairs in reverse. Abort an invalid description or a repeated row. A completed description exposes exactly \(2k\) distinct matched pairs and always starts a fresh exposure at a known vertex. If \(v\) vertices were discovered, exactly \(2k-v+1\) exposures returned to an already discovered vertex. This equality includes returns to a known pivot in a reverse exposure. For \(k\le L/(8D)\), any fresh exposure has conditional return probability at most
\[
                    p_k = \frac{4Dk}{L}.
\]
Indeed, before the last exposure at most \(2k\) vertices are known, each has degree at most \(D\), and the current pool has at least \(L-2k\ge L/2\) unused sockets. The same calculation holds on every prior successful prefix. For fixed positions of \(j\) returns, their joint probability is at most \(p_k^j\), by conditioning in sequence. Summing over marked positions costs at most \(4^k\). This construction counts the selected rows directly even when a pivot supplies only one of its thirty pairs.

For comparison, Bordenave's Lemma 27 uses a sequential matching exploration to bound two returns in a fixed-radius ball of a standard random lift. Here the counted objects are arbitrary connected selections of paired rows in signed pools of unequal sizes. The subsequent changes to matched endpoints are priced separately. The closest project calculation uses trees of underlying sites and then specifies the selected pairs at each discovered star. [Bordenave, revised 2019, Lemma 27](https://arxiv.org/pdf/1502.04482#page=35) · [Independent site-tree count on the SAT source](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md#boundary-expansion-for-the-actual-ternary-rows)

Put \(A=48D,\ U=4D,\ \ell_k=\log[L/(Uk)]\) and \(\theta_k=3\log(2A)/(2\ell_k)\), with natural logarithms. For every positive \(k\le L/(2U)\), \(j_k=\lceil1+\theta_k k\rceil\) is at least two. It is also at least \(1+\theta_k k\). Giving these two lower bounds weights \(1/3\) and \(2/3\) yields \(j_k\ge4/3+2\theta_k k/3\). Thus the probability that any connected original selection in this entire range has at least \(j_k\) returns is at most
\[
 30P\sum_k A^k(Uk/L)^{j_k}
     \le 30P(U/L)^{4/3}\sum_{k\ge1} k^{4/3}2^{-k}
     \le 180 U^{4/3} L^{-1/12}.
\]
The last step uses \(\sum k^2 2^{-k}=6\). On the complementary event every connected original selection satisfies \(2k-v<\theta_k k\).

## Undo the spaced repairs

Consider a connected repaired selection of \(q\) rows with boundary size \(b\). At \(2q\le g\) its two-edge-per-row graph is a forest by the repaired girth. Separating each ternary row into an incidence node preserves the cycle rank. The resulting connected incidence tree has at least \(q+2\) variable leaves, so \(b\ge q+2\). Here \(g=\lfloor\log_D(L)/16\rfloor\).

For \(2q>g\), let \(j\) be the number of repair regions containing a changed port in the selection. At most two ports per region changed. If \(j\ge2\), visit one touched pivot in each region by a closed traversal of a spanning tree of the connected selection. This walk uses at most \(4q\) edges, since the selection has \(2q\) edges. Successive first-visit representatives, including the return to the first, belong to different regions and have graph distance greater than \(g\). Therefore \(jg<4q\). For a single touched region, \(2<4q/g\) already holds. In all cases the number \(t\) of changed selected ports satisfies \(t\le8q/g\). The original construction reserves the cycle and partner neighborhoods before switching. Any path between different regions after switching still has an unchanged segment joining distinct original regions, which gives the needed separation. [Spaced switch construction and tests](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md#separating-the-places-where-sockets-move)

Let \(p\) be the number of odd pivots and \(u=b-p\) the number of odd exteriors after repair. The pivots contain \(q\) selected row incidences and hence number at most \((q+p)/2\). Undoing \(t\) ports creates at most \(2t\) additional odd exteriors. The \(2q\) original exterior incidences then use at most \(q+u/2+t\) distinct vertices. If \(v\) is the total original vertex count, this gives
\[
                       2v\le3q+b+2t .
\]
The original selection may have several components. For their row counts \(k_i\) and vertex counts \(v_i\), both \(q=\sum_i k_i\) and \(v=\sum_i v_i\) are additive. On the simultaneous event above, \(2q-v=\sum_i(2k_i-v_i)<\sum_i\theta_{k_i}k_i\le\theta_q q\). Consequently every repaired selection of size \(1\le q\le L/(8D)\) satisfies
\[
 \boxed{\quad \frac{|\partial F|}{q}>
         1-\frac{16}{g}-\frac{3\log(96D)}{\log[L/(4Dq)]}. \quad}
\]
For a disconnected repaired selection, apply the bound to each connected component. Their boundaries are disjoint, and the displayed right side decreases with \(q\).

At the registered \(L\ge(100D)^{4096}\), \(D^{16\cdot320}\le L\), hence \(g\ge320\). For \(q\le H\) the denominator exceeds \(63\log(96D)\), since \((100D)^{64}>4D(96D)^{63}\). The two deductions total at most \(1/20+1/21<1/10\). The integer inequality \((180\cdot128)^{12}(4D)^{16}<L\) makes the failure bound smaller than \(1/128\). This replaces the parent ternary-expansion event in its union bound. The bounded fair shuffle, the accepted repair criteria, the SAT soundness events and the literal substitution retain their published analyses.

If $U(F)$ counts all distinct ordinary sites of the repaired selection, changing $t$ endpoints can reduce the original count by at most $t$. Thus on the same event
\[
       |U(F)|>(2-8/g-\theta_q)q .
\]
The tree case gives $2q+1$ sites. Since $8/g\le 1/40$ and $\theta_H<1/42$, every selection through $H$ meets more than $39q/20$ distinct sites. This stronger site count is available to the conditioned-moment argument on the same inputs. [Earlier site-count premise](conditioning-zero-loss-native-moments-on-a-few-parity-observations.md#the-site-count-already-certified-by-the-lift)

## Moment degree and a computable upper control

Suppose strict boundary growth with factor \(1/2\le\rho\le1\) holds through \(H\). For positive integer \(d\), the same \(4d\)-cap moment construction is valid whenever
\[
                  (2+4/\rho)d\le (1+\rho)H .
\]
Indeed consider any set of \(s\le4d/\rho\) rows with boundary at most \(2d\). If \(s>H\), delete down to \(H\) rows using the finite row-deletion lemma. This bounds the new boundary by \(2d+s-H\), whereas strict growth requires it to exceed \(\rho H\). The displayed inequality precludes this. Thus every original \(4d\)-cap representative on at most \(2d\) sites lies inside the tested radius and has at most \(2d/\rho\) rows. Differences of two such representatives and a single toggle have size at most \(4d/\rho\). For each whose boundary stays in the domain, the same argument brings it inside \(H\). Growth then forces length at most \(4d\), with uniqueness at boundary zero. At \(\rho=9/10\) the calculation gives \(580d\le171H\), including when \(4d>H\). On a horizon \(H=o(L)\) tending to infinity, the profile also gives admissible \(d=(1/3-o(1))H\). [Mechanized nine-tenths transfer](../lean/ShortParityNineTenths.lean) · [Row deletion and localized corners](short-row-boundaries-and-signed-parity-moments-in-lean.md) · [Native substitution](local-degree-transfer-for-five-row-source-loss.md)

The boundary deficit cannot vanish faster than order \(1/\log L\) on polynomially sublinear horizons. All pivot and exterior occurrence counts are even. Pair the incident rows at each site and make a graph with a vertex for each row and an edge for each pair. Every vertex has degree three. Multiple edges are kept, and proper ternary rows give no loops. For \(s=30mL\) rows, set \(R=\lceil\log_2 s\rceil+2\). The radius-\(R\) ball at any row contains at least two edges outside a breadth-first tree. Otherwise its last layer has at least \(3\cdot2^{R-1}-2\cdot2^{R-1}=2^{R-1}>s\) vertices. The subtraction accounts for the two child slots consumed by the single possible extra edge. Every vertex at depth less than \(R\) has all its neighbors in the ball.

Choose two extra edges and the tree paths to their four endpoints. Their vertices give at most \(4R+1\) rows, say \(q\), with at least \(q+1\) internal paired edges. Those edges consume two equal-site incidences each. The \(3q\) total incidences therefore have at most \(q-2\) odd sites. Each internal pair also removes at least one distinct site from the count of \(3q\) incidences, so the selected rows have at most \(2q-1\) distinct sites. The certificate and its literal boundary are available by a linear-time search. At fixed \(0<\alpha<1\), this \(q\) is eventually below \(L^\alpha\). The probability bound supplies the reverse estimate for every \(q\le L^\alpha\), since \(g=\Theta_D(\log L)\). This proves the claimed order of the minimum boundary ratio. It gives a short signed moment query. Finding a full word below the original verifier threshold by using such queries remains open.

## Exact checks

The checker exhausts 288 triples of labelled bijections of unequal sizes. The finite conditional counts match the falling-factorial law on 1,346 adaptive histories, including reverse reads and depletion in a single pool. On 256 literal signed socket lifts, it reconstructed 27,168 connected row selections by tree descriptions. The return count equalled the graph surplus in every case, including 5,280 selections with at least two returns. One prescribed reverse step followed by its remaining forward port hit the known second exterior in exactly 128 lifts. All 522,240 switch-and-mask comparisons passed the vertex bound, including 64,256 in which undoing one switch disconnected a connected selection. All 256 cubic searches returned a literal boundary of size at most \(q-2\). On the 30- and 108-row higher-girth controls, the procedure returned sets of 11 and 16 rows with boundaries of 9 and 14 sites. Eight degree-eight signed lifts also passed. The constants at the registered degree are checked by integer powers. [Exact matching and row controls](../experiments/check_partial_star_exposure_in_signed_socket_pools.py)

Run `python3 -B experiments/check_partial_star_exposure_in_signed_socket_pools.py`. Build the six finite moment modules as in the preceding proof, then build `ShortParityNineTenths.lean` with the same `LEAN_PATH` and `--trust=0 -DwarningAsError=true`. Both new axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The probability and bicycle proofs above are mathematical derivations with finite controls. [Finite build commands](short-row-boundaries-and-signed-parity-moments-in-lean.md#reproduction)
