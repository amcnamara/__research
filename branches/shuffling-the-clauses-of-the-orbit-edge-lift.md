# Shuffling the clauses of the orbit edge lift

On the same switched NAE instance, the marked-clause symmetry sampler returns a perfect word with certainty under a recovered order and with probability \(\exp[-\Theta(M)]\) under a uniform shuffle, where \(M\) is the number of edges of the underlying four-regular bipartite graph. The bounds hold for every edge orientation, including the balanced orientation on the original tori, and for every relabeling. The random-order success law has an exact description using independent edge arrival times and connectivity. With an independent fair word at a dead end, the probability of passing the original loss test also has exponential order. [Original signed lift and sampler](orbit-certified-pairs-in-signed-nae-sources.md)

## Which choices lose a witness?

For each directed edge \(a\to b\) use its two private sites \(u,v\) and three printed NAE rows
\[
 C=(a,u,v),\qquad D_u=(a,b,\neg u),\qquad D_v=(a,b,\neg v).
\]
There are \(3M\) native rows and \(6M\) ordinary complementary OR clauses. In a perfect word the base sites properly two-color the graph. For any fixed such coloring, \(u,v\) have three allowed assignments, independently across edges. A prefix of selected oppositions remains viable exactly when every edge's local pins can still be filled with this logical coloring. Global complement makes either choice of its absolute bit equivalent. We use the unswitched gauge for the proof.

In a marked companion the private site is recognizable from its degree two. Its other occurrence is \(C\). The unique base site also belonging to that row is the tail \(a\). Every signed stabilizer of the companion therefore fixes each of its three sites, even when the base sites have identical degrees. If no parity is known there, all three choices are uniform guesses. In the core, when both private sites are fresh, their signed swap fixes all earlier pins and the two moved pairs contain the tail. If exactly one private site has been pinned, its previously pinned occurrence distinguishes it from the other one. With both private sites already pinned through their companions, some pair in the core has a known parity on a viable history: both are attached to the same base site, or at least one is attached to \(a\).

A companion can select the base opposition, pin its private bit equal to its tail, or pin it equal to its head. The first lost witness occurs **exactly** when both companions precede the core and both pin their private bit equal to the tail. At that point \(C\) is monochromatic for every continuation. The pair equations can remain consistent until \(C\) is processed.

To prove the converse, fix a proper base coloring and consider the positions of \(C\).

* If \(C\) is first, its certified pin sets one private \(w\) opposite to \(a\). In \(D_w\) the equal entries \(a,\neg w\) entail the correct base opposition. In the other companion its private site is free, so any permitted choice extends.
* If \(C\) is second and the first companion pinned the base opposition, the private swap is still available. If it set \(u=a\), parity in \(C\) forces \(v\ne a\), and the remaining companion imposes the correct base opposition. If it set \(u=b\), each of the three possible pins in \(C\) either establishes the correct base opposition or sets \(v\) opposite to \(a\) or \(b\). In the latter cases two evaluated entries in \(D_v\) coincide and force the correct opposition. A previously established base opposition only supplies additional entailed pairs.
* If \(C\) is last and a companion pinned the base opposition, both private sites are fresh or one has known parity to \(a\). The swap or parity rule then extends. With both private sites attached to base sites, two head choices give \(u=v=b\), forcing \(a\ne b\). A head and a tail give two entries of \(C\) equal to \(a\), likewise forcing \(a\ne b\). Two tail choices are precisely the stated failure.

The private choices on different edges share only the base bits, so the case analysis proves the prefix assertion by induction up to first loss. A complete consistent collection of pins satisfies all printed rows. After a lost witness any full pass over the remaining rows must reach a dead end.

## Independent edge times give the exact success probability

Give every row an independent continuous uniform priority, in increasing order. For each possible guessed row draw its uniform pair choice in advance. Examine one edge in isolation using the same priorities and guesses, with its base endpoints initially unrelated. Stop at the first local pin that connects the endpoints, or at the second tail pin in the failure above. Call this edge event a link or a trap respectively. Its rank among the three row priorities has this joint distribution:

| Event | First | Second | Third |
|---|---:|---:|---:|
| Link | \(6/27\) | \(9/27\) | \(11/27\) |
| Trap | \(0\) | \(1/27\) | \(0\) |

Here a first companion chooses a base link with probability \(1/3\). Conditional on a first core, the second row links with probability \(2/3\): it either contains the pinned private, or guesses the base pair with the fresh one. Conditional on a first companion's tail pin, a second link and a second trap each have probability \(1/6\). Conditional on a first companion's head pin, the second row links with probability \(1/3\), whether it is the core or the other companion. All remaining viable local histories link at rank three. The local rank is independent of the three sorted priority values. Thus the cumulative probabilities of a link or trap by time \(t\in[0,1]\) are respectively
\[
          L(t)=(18t+9t^2-t^3)/27,\qquad D(t)=(3t^2-2t^3)/27.                 \tag{1}
\]

Run the link events as ordinary undirected edge insertions on the underlying graph. A complete word is produced exactly when every trap finds its endpoints already connected. Indeed the only outside information on an edge's four sites comes through \(a,b\). Until some path joins them, the local parity information agrees with isolation. The marked-pair actions were determined above from the same local history. Once the endpoints are joined on a viable run, their parity is correct. A fresh companion then commits the entailed base opposition if its private is untouched, preventing a second tail pin. Later changes on this edge cannot connect previously disjoint base components. Iterating in priority order proves the coupling, including at the first unprotected trap. The independent event distribution (1) is the same for any orientation, hidden switches and site labels. The rule's deterministic choice between the two fresh privates only names which of their exchangeable companion priorities belongs to it.

For an explicit finite-graph formula, first draw the independent link marks with probability \(26/27\) per edge and their conditional times from (1). For each remaining edge \(e\), let \(T_e\) be the first time its endpoints are connected by these links, setting \(T_e=1\) if they never connect. The trap times conditional on their marks have cumulative distribution \(3t^2-2t^3\). The exact completion probability is therefore
\[
        \mathbb E_{\rm links}\prod_{e\ {\rm marked\ trap}}
                                     (1-3T_e^2+2T_e^3).                        \tag{2}
\]
In particular it depends only on the unoriented base graph.

On a four-regular bipartite graph, no trap marks gives the following lower bound. For the upper bound, use all \(M/4\) vertices on one side. Their four-edge stars have disjoint event samples. If the first event in a star is a trap, that vertex is still isolated and completion is impossible. The probability of this event is exactly
\[
 p_4=4\int_0^1 D'(t)[1-L(t)-D(t)]^3\,dt
       =\frac{860213}{22733865}.
\]
Thus the probability \(P_{\rm comp}\) of completing the pin sequence satisfies
\[
             (26/27)^M\ \le P_{\rm comp}\ \le (1-p_4)^{M/4}.                    \tag{3}
\]
For other bipartite degrees the same star argument uses \(d\int D'(t)(1-L(t)-D(t))^{d-1}\,dt\) at a vertex of degree \(d\), whenever the base sites are distinguished from the private sites as above.

## Original loss, physical cost and a recovered order

For a fair raw word let \(B\) count base edges with equal ends in the unswitched coordinates. The actual number \(f\) of failed native rows, also the number of failed ordinary clauses, has the law
\[
                         f=B+\operatorname{Bin}(M,1/4),
\]
with the binomial independent of the whole base word. For opposite ends both companions hold, and the core fails on one of the four equally likely private pairs. For equal ends three pairs have loss one and the fourth has loss two. Private random choices are conditionally independent across edges.

Condition on the bits on the left. If \(k\) neighbors of one right vertex have a common bit value, the moment of its contribution to \(B\) is \((t^k+t^{4-k})/2\le(1+t^4)/2\) for \(0<t<1\). Right bits are independent. Passing at the ordinary gap \(\gamma\le1/8\) requires \(f<3\gamma M\le3M/8\). Taking \(t=2/3\) gives
\[
  P_{\rm fair}(\mathrm{pass})
   \le\left[(3/2)^{3/8}(11/12)(97/162)^{1/4}\right]^M
   < (47/50)^M.
\]
The last inequality follows by taking eighth powers. With independent fair dead-end fallback and up to \(A\) uniform-shuffle attempts, the probability of returning a passing word is at most \(A[(1-p_4)^{M/4}+(47/50)^M]\). A single attempt has the lower bound in (3) because every completed word passes. The physical YES law assigns at least \(1-0.55^N\) to the passing event, where \(N\) counts selector sites. Cauchy–Schwarz bounds the full importance second moment below by the square of this mass divided by the proposal's event probability. It grows exponentially for polynomial \(A\) with any conditional completion. [Physical passing mass and event bound](completing-raw-words-on-the-full-spin-reduction.md)

A deterministic successful scheduler identifies a core by its two degree-two sites and finds its two companions from their other occurrences. Process its core, the companion containing the just-pinned private site, and then the other. Edges may be visited in any order. These choices use one orbit and two parity steps per edge. More generally, **every** schedule that keeps every core from coming last within its edge succeeds, including when a companion comes first and some decisions require guesses. The local failure characterization proves this weaker ordering requirement. It also lets one repair an input permutation by moving each last local core one place earlier within its own triple. Both schedules use only the printed rows.

The checker enumerates 342 local transitions with or without externally established base parity and verifies the four exact mark weights. It couples 512 native shuffled runs to the independent edge process using the same row priorities and guess values. All 512 order-repaired runs returned perfect words. Of 128 separate uniform permutations at each size and orientation, 63 failed on each four-by-four torus and 95 on each six-by-six torus. These counts are finite controls for (3). The program also accepts a JSON array of signed rows and returns the reconstructed word. A separately evaluated six-by-six word passed all 432 ordinary clauses. [Executable scheduler and exact checks](../experiments/shuffled_nae_edge_orbits.py)

    python3 -B experiments/shuffled_nae_edge_orbits.py
