# Nine batches of strict corrections from the odd vote

On every linear layout of the original typed packets at the published high degree, there is a shortest path of strictly improving single-site moves from each **odd whole-shore orientation of the vote** to each planted translation. It admits nine batches. Every ordering inside a batch works, and each individual flip reduces the actual parity loss with the matching in place. Given the printed clauses and a recovered destination, one can find and verify the batches in expected polynomial time. The unsigned pair kernels supply the destination on the original typical ensemble. With empty matching the canonical uncentered extreme menu includes all the odd orientations. With arbitrary matching the statement starts at the indicated odd vote. [Canonical menu membership](early-strict-repair-on-unsubdivided-vote-layers.md) · [Recovery of the destinations](which-pair-directions-identify-the-original-vote-types.md)

For the original **uniform** choice among all strict moves, the probability of eventually passing from such an odd orientation is at least \(\exp(-0.442n)\) on the typical high-degree linear scopes, for all sufficiently large shore sizes \(n\). The probability of following a shortest path all the way to any planted translation is exponentially small. The price leaves open inverse-polynomial passage through general trajectories.

## A local certificate for every within-batch order

Switch to coordinates in which the destination is zero. There are \(n/2\) initially wrong sites on each shore, hence \(\ell=3n/2\) in total. A remaining wrong site is strictly legal if more than half its parity rows have equal other endpoint bits, prior to the matching changes. Its two neighbors in a clean row have initial bits \(00,01,10,11\) with respective fractions \(33/128,31/128,31/128,33/128\) among its \(D\) incident rows. Indeed the initial parity of the odd vote is wrong in the 33 even-type layers. Conditional on the central site being wrong, its other types have equal bits in those layers, with both patterns equally represented. Even translations of the target preserve the odd orientation relative to it.

Assign independent batch labels to the \(\ell\) wrong sites, with cumulative probabilities
\[
 (0,28,56,86,120,161,215,297,454,1000)/1000.
\]
Fix a wrong site's own batch with lower and upper boundaries \(t,t'\). Count a row only when the other two bits must agree for **every** subset of its current batch already changed. A \(00\) pair always counts. A mixed pair counts when its initially wrong site was in an earlier batch. An \(11\) pair counts when both sites are earlier or both are later. The expected fraction of counted clean rows is exactly
\[
 g(t,t')=[33(1+t^2+(1-t')^2)+62t]/128.
\]
The least of the nine margins \(g-1/2\) is \(32817/32000000>1/1000\). The conditional indicators of the \(D\) incident rows are independent because on a linear scope system the other \(2D\) sites are distinct.

On the actual signed input, count rows that are definitely failed at this site's turn. A matching changes the clean count by at most one. The probability of an unsafe count, at most \(D/2\), is bounded by
\[
 p=\exp[-2D(1/1000-1/D)^2]<\exp(-D/510000).
\]
This holds conditional on each central label and hence before conditioning. An unsafe event depends on labels at the site and its moving neighbors. Each event shares variables with at most \((2D+1)^2-1\) other events. With \(x=(2D+1)^{-2}\) one has \(p<x/e\le x(1-x)^{(2D+1)^2-1}\). At \(D=1536\cdot128^2\) one already has \(D/510000>1+2\log(2D+1)\), and the gap increases at larger degrees.

The variable local lemma gives probability at least \((1-x)^\ell\) that every count is safe. Repeatedly choose a violated event and resample its participating labels from their original laws. The expected number of resamplings is at most \(\ell x/(1-x)\). The events, their variables, and their measured strict margins are all explicit in the received rows. The implementation scans signed incidence masks after each resampling. Each scan and each label draw has polynomial expected cost. A polynomial cap, Markov's inequality, and direct verification of the result give bounded-error polynomial time on the promised layouts and a polynomial cutoff on other inputs. This application uses the established variable-model theorem of Moser and Tardos, *Journal of the ACM* 57 (2010), Theorems 1.1 and 1.2, preprint version 3 of May 20, 2009. [Primary manuscript](https://arxiv.org/abs/0903.0544v3) · [Published paper](https://doi.org/10.1145/1667053.1667060)

At a successful labeling flip all indicated sites in batch order. For each flip the definitely failed rows alone make it strictly legal irrespective of the earlier choices in the same batch. This gives the \(\ell\)-move path. If a planted translation violates a marked OR row, its even translated readouts still include the original perfect word.

## The uniform strict rule

Independently shuffle inside each random batch. Before checking the local certificate this produces a uniform random permutation of the \(\ell\) initially wrong sites by exchangeability. Put \(k=n/2\). Except with probability at most \(6e^{-n/90000}\), the first \(k\) entries correct a fraction \(t_i\in[1/3-1/300,1/3+1/300]\) of each shore's wrong sites, by the hypergeometric Hoeffding bound. In the planted frame the resulting \(a_i=t_i\) and the product of the type contrasts is \(-\prod(1-t_i)\). On the good scopes, the empirical parity loss per row is at most
\[
 [1-0.33^3+0.67^3/32]/2+1/4800+1/D<0.48849.
\]
The geometric mean of the planted correlations exceeds the saddle. Every subsequent strict schedule therefore terminates at a planted translation, regardless of what moves it chooses. [All-time planted basin](a-parity-loss-saddle-for-strict-repair-on-the-original-vote-layers.md)

The chance of the simultaneous safe-label and balanced-prefix event is at least \((1-x)^\ell-6e^{-n/90000}\ge(1-x)^\ell/2\) for sufficiently large \(n\). These are statements about the same random labeling and tie order and use no independence between the two events. At least this fraction of the \((\ell)_k=\ell(\ell-1)\cdots(\ell-k+1)\) ordered prefixes is therefore legal and enters the basin. Under uniform strict repair each such prefix has probability at least \((3n)^{-k}\), and distinct prefixes describe disjoint outcomes. The negative log of their total mass divided by \(n\) has upper limit at most
\[
 \tfrac12\log3-\tfrac32\log(3/2)+\tfrac12-\tfrac32\log(1-x)<0.442 .
\]

There is also a uniform upper bound on the mass of the full shortest paths. At the odd vote every site has at least \(33D/64-1\) wrong incident rows. Along a path that has flipped only \(j\) target errors, the initially correct sites have remained fixed. At most \(2Dj/(D/64-1)\le130j\) of them can have ceased being strictly legal, since each correcting flip changes at most \(2D\) incidences at other sites. Up to \(\lfloor n/512\rfloor\) such flips, at least \(9n/8\) already-correct sites are still legal. At most \(3n/2\) correcting choices are available. At each step the conditional chance to continue monotonically is thus at most \(4/7\). The four possible translations cost a factor four. In particular the shortest-path continuation has probability at most \(4(4/7)^{\lfloor n/512\rfloor}\). General trajectories can flip already-correct sites, and passing the ordinary threshold can precede reaching a destination.

## Printed controls

On two switched ordinary one-packet prints with a matching, 24 within-batch orders reached a perfect target through individually strict moves. A direct sum independently checked 2,433,024 parity predicates. Across eight label searches this took 65 local resamplings. The width-eight destination was recovered from the signed input by the earlier pair-kernel procedure. On the degree-1,536 seed-319 prints with 16, 32 and 64 sites per shore, the auxiliary seed-71 label search exhausted 1,000 resamplings. The existence proof uses the published higher degree.

A second finite test uses that higher degree exactly. Give each type half \(q=256\) sites. For each pattern in each original layer rank, schedule the \(q^2\) pairs of cyclic offsets three times over the \(12\cdot128^2\) stub slots per site. Each slot places the triples \((i,i+d,i+e)\) over all \(i\), in the indicated type halves. The canonical signs are untouched. A full matching takes the diagonals of the \(000\) and \(111\) patterns, once each at every location, and changes their raw forbidden corners to the corner of integer value three in the checker’s least-significant-slot convention. This product fixture has repeated scopes. Its exact multiplicities permit scoring all 12,884,901,888 signed rows at every move without storing the rows individually.

Each initially wrong half uses cumulative batch sizes \(0,7,14,22,31,41,55,76,116,256\). The smallest guaranteed strict margin is 12,023 incident rows above \(D/2\) after the possible matching loss. A 768-flip trace passed the original \(3s/32\) test at move 477 and ended at zero ordinary loss. [Input-based batch finder](../experiments/batching_strict_moves_from_an_odd_vote.py) · [Finite labels, full switched words and exact packet checks](../experiments/check_batched_strict_moves_from_odd_votes.py)
