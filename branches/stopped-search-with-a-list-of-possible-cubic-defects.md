# Stopped search with a list of possible cubic defects

On a cubic graph of edge expansion \(h>0\), draw the unique violated vertex \(r\) with any public prior \(\nu\), and draw the edge word uniformly in its corresponding parity fiber. Put \(\beta=\max_i\nu(i)\). Suppose a randomized classical-read procedure uses \(A\) edge queries in expectation, stops adaptively, and returns a list of at most \(\ell\) vertices. Write \(L_\ell\) for the mass of the \(\ell\) largest prior atoms. Then
\[
                      \Pr(r\text{ is listed})\le L_\ell+4\beta A/h .
\]
More generally its entire stopped observation has a comparison law independent of \(r\), with joint total variation distance at most \(4\beta A/h\), retaining the true prior in the comparison. This prices improvement over the best blind action for any bounded reward. [Original hard-cap success bound](locating-a-unique-failed-row-on-a-signed-cubic-expander.md)

## Comparing stopped records

Cache repeated queries and fix the private random seed initially. Put \(K=\lceil h/(2\beta)\rceil-1\). After any \(j\le K\) reads the graph of unqueried edges has a unique component larger than half the vertices: \(j<h/(2\beta)\le hn/2\), and a partition into smaller components would have at least \(hn\) boundary incidences. At most \(j/h\) vertices lie outside this component, by expansion of its complement. The large components are nested. Let the reference run follow the original algorithm up to its own stop or this cap. Answer each nonbridge with a fair bit, and each bridge using the prescribed parities with the hidden defect kept in the large component. The construction uses the graph and charges alone.

For any reference prefix with probability \(q\) and current large component \(J\), its joint true probability with \(r=i\) is \(q\nu(i)\) for each \(i\in J\), and zero for \(i\notin J\). Indeed a queried nonbridge in the residual graph is fair on every permissible fiber by a cycle toggle. At a queried bridge the observed bit prescribes which component keeps the odd charge. These observations prove the identity along every branch, including when the chosen query lies outside the active component.

Let \(T\le K\) be the reference stopping cost. Its chance of matching the true path up to this stop is \(\mathbb E_{\rm ref}\nu(J_T)\). The mass lost is at most \(\beta\mathbb E_{\rm ref}T/h\). Before any reference query, the current large component has prior mass at least \(1-\beta K/h>1/2\). Summing prefix survival weights before each paid query gives \(\mathbb E_{\rm ref}T\le2A\). Under the true law the chance of requiring query \(K+1\) is at most \(A/(K+1)\le2\beta A/h\).

For the independent record sample the reference with the same distribution of private coins, independently of \(r\), recording a cutoff symbol if more than \(K\) queries would be taken. At each normal reference stop the real and independent joint laws have common mass \(q\nu(i)\) for every \(i\in J_T\). All unmatched mass is bounded by the lost mass above plus the probability of exceeding the cap under the true law. This proves the total variation assertion. Applying the list test gives the first display. For a general reward in \([0,1]\), replace \(L_\ell\) by the best expected reward obtainable without observations. With a uniform prior on any \(m\) candidate vertices this gives \(\ell/m+4A/(hm)\), regardless of where the candidates lie.

## Small advantage after block substitution

Use independent conditional laws on the \(N=3n/2\) inner blocks given the outer word. The online simulation and short-query test in 5667f218 cost at most \(A\le N\varepsilon+T_{\rm in}/(t+1)\) outer reads for a finder spending \(T_{\rm in}\) mean true block reads. To require an advantage \(\Delta>0\) above the blind reward, choose
\[
                 \varepsilon=\frac{h\Delta}{8\beta N}.
\]
Then \(T_{\rm in}\ge(t+1)h\Delta/(8\beta)\). The finite minimax and majority argument of the cited proof with \(\eta=\varepsilon/4\) gives \(t+1\ge c\varepsilon^2R_{1/3}(f)\) for an absolute \(c>0\). Here \(\varepsilon\le1/4\), since \(\beta N\ge3/2\), \(h\le3\), and \(\Delta\le1\). Consequently
\[
       T_{\rm in}=\Omega\left(\frac{h^3\Delta^3}{\beta^3 N^2}\,R_{1/3}(f)\right).
\]
The choice of hard conditional laws may depend on the requested advantage. With a uniform hidden vertex, or uniform after omitting one specified vertex, this is \(\Omega_h(n\Delta^3R_{1/3}(f))\). In particular, allowing a list of a fixed positive fraction of all vertices still costs \(\Omega_h(nR_{1/3}(f))\) for any fixed positive improvement over its blind success. The single-name case of 5667f218 is enough for the bounded-error witness theorem. [Full randomized witness transfer](randomized-query-lower-bounds-for-bounded-witness-relations.md)

## Exact success versus mean cost on the four-vertex graph

With uniform \(r\) on \(K_4\), the largest possible gain over blind list success per expected query is exactly \(3/20,1/8,1/12\) for list sizes \(1,2,3\) respectively. A perfect answer takes five queries using a two-pair cut. A list of two uses the four edges of that cut. A list of three uses the three edges of a star: the response identifies whether its center is the unique defect, and one can always exclude a different or a certified unviolated vertex. The resulting ratios \((1-\ell/4)/(5,4,3)_\ell\) give the lower bounds on achievable gain. Mixing each of these policies with a blind list gives the whole linear interval from \(\ell/4\) through one.

For the matching upper let \(w_i\) be unnormalized prior weights. For a connected residual component \(C\) write \(H(C)\) for the optimal unnormalized expected success minus \(c\) times expected query cost. The charge frame is known and a spanning-tree translation identifies frames with the same parity. An exterior component has no information about the hidden location. Immediate stopping gives the sum of the \(\ell\) largest weights in \(C\), using all weights if \(|C|<\ell\). A query to an edge costs \(c\,w(C)\) and gives the sum of \(H(C')\) over the connected components of \(C-e\); a zero-weight side contributes zero. A nonbridge simply removes that edge. Maximizing these finitely many options gives the exact optimum by backward induction. Randomization cannot increase the maximum of this linear payoff.

At the three stated rational prices, the recurrence on \(K_4\) returns exactly the blind payoff. Independently, a second recurrence conditions the full signed word distribution on each pair of query mask and answers and tries stopping versus each unread address. The two recurrences agreed at all 51 graph, prior, list and cost choices. The stopped-record checker also matched 8,890 prefix/vertex likelihoods to the reference and bounded the full joint distance on 192 nonuniform-prior policies. [Exact recurrences and independent transcript test](../experiments/check_stopped_lists_of_signed_cubic_defects.py)

    python3 -B experiments/check_stopped_lists_of_signed_cubic_defects.py
