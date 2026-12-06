# Named witnesses on dense lists of distinct signed SAT clauses

Let \(n\) be the number of variables, \(p=\lceil\log_2(n+1)\rceil\), \(C=\binom n3\), and \(B=\binom{n-1}{2}\). An input consists of \(m\) indexed rows. Each of the three literal positions carries a \(p\)-bit ordinary nonzero variable address and one negative-sign bit. A row uses three distinct names. No signed clause occurs twice, even in different literal orders. The requested output lists the \(n\) positive truth values of a satisfying assignment. Success at confidence \(\gamma>0\) means success on each satisfiable input. A circuit uses positive AND/OR gates, constants and shared NOTs, with every NOT charged, including gates on its independent fair inputs.

For every fixed \(0<\eta<7/2\), fixed \(0<\gamma\le1\), and \(\eta C\le m\le(7-\eta)C\), the inversion cost at unrestricted size is

\[
             \log_2(m\sqrt p)+O_{\eta,\gamma}(1).
\]

The upper circuit is deterministic. The lower holds on a fixed increasing chain of satisfiable lists on which a deterministic polynomial-time algorithm finds the actual assignment. Distinctness saves \(\tfrac12\log_2 p+O(1)\) shared NOTs at these densities compared with the established bound allowing repeats. The lower uses freely indexed rows. The proof also permits putting the literals *inside* each row in canonical address order. [Earlier ordinary-list and clause-permission bounds](named-sat-witnesses-on-clause-permissions-and-binary-lists.md)

At the maximum satisfiable length \(7C\), exact witness search costs precisely \(\lceil\log_2(n+1)\rceil\) shared NOTs, with polynomial gate count. The same exact answer holds after deleting any \(r<K_{\min}\) rows, where \(K_{\min}\ge B-O(n^{3/2})\) is the explicit address statistic below. At fixed confidence the cost throughout this interval is \(\log_2 n+O_\gamma(1)\). Above \(7C\) every distinct listed instance is unsatisfiable.

## Weight of a fixed-length list

The number of distinct clauses of raw row weight \(d\) is the coefficient of \(z^d\) in

\[
        (1+z)^3\,e_3\big(z^{|1|},z^{|2|},\ldots,z^{|n|}\big),
\]

where \(|a|\) counts the ones in the unsigned binary address \(a\). Choose the three names as an unordered set, then the three independent signs. An arbitrary within-row permutation preserves the weight. The minimum \(l\) and maximum \(h\) of the total raw weight are obtained by taking the \(m\) lightest or heaviest clauses with these multiplicities. Every intermediate integer is attainable on valid distinct lists. Indeed the available name weights have no gaps, as consecutive powers of two minus one give every possible weight up to the maximum. In the weight-sorted name list, one can move a three-element subset one index at a time from the first three entries to the last three with weight increases of at most one. Adding all sign weights \(0,\ldots,3\) preserves the interval, and the same subset walk on the sorted clause catalogue proves the assertion for \(m\) rows.

For the upper write \(D=3(p+1)\) and \(M=2^D\). Map each distinct row to its canonical string in this \(D\)-cube. On all cube points the weight has mean \(D/2\) and total squared deviation \(MD/4\). Subtract \(m/M\) from the indicator of the selected clause strings. Its sum of squares is \(m(1-m/M)\). Cauchy–Schwarz gives

\[
        \left|\,W-mD/2\,\right|\le \tfrac12\sqrt{m(M-m)D}.
\]

As \(M=O(n^3)\), the exact weight range has \(h-l=O_\eta(m\sqrt p)\) in the indicated interior. A shared layer inverter on these \(h-l+1\) possible weights supplies the complement of every raw bit using \(\lceil\log_2(h-l+1)\rceil\) NOTs. For example, positive sorting thresholds first identify the active weight by shared binary decisions, and on a fixed weight \(w\) the other bits have at least \(w\) ones precisely when the named bit is zero. With both input rails, exhaustive literal verification and a fixed-priority satisfying output need \(2^n\operatorname{poly}(n,m)\) gates and no further NOT. [Promised weights and shared raw-input inverter](../experiments/check_residue_and_shared_inverters_on_clique_permissions.py)

## Distinct positive address moves

Fix an integer \(s>1/\gamma\). Use \(a\) low address bits and the \(2^a\) table names \(2^a+z\), \(0\le z<2^a\). Choose \(2^a=\Theta_\eta(n)\) with a sufficiently small constant factor. Take \(f=\Theta(2^a)\) distinct false filler variables below this bank, three distinct false pad names and \(s\) disjoint phase names. Let \(j=\lfloor a/2\rfloor\), \(d=\lfloor\sqrt{a}/8\rfloor\). For sufficiently large \(n\), \(d\ge1\) and \(2d+1\ge s\).

At most one phase can be true, enforced on every pair by the padded binary prohibition. Table addresses outside weights \(j-d,\ldots,j+d\) are pinned true. At weight \(k\) inside that band enforce equality to phase \((k-j+d)\bmod s\). Seven signed pad clauses pin the three pads, and two padded clauses suffice per equality. Pin every other declared name outside the phase and neutral tables false. These \(O_s(n)\) fixed proper rows are all distinct. A neutral mobile row is satisfied independently of the phase, while a row addressing the band forces exactly its named phase.

Partition the Boolean \(a\)-cube into symmetric saturated chains. Given a chain \(x_0,\ldots,x_b\) at height \(a-1\), extend it by putting the new bit on \(x_b\) at the end, and put the remaining flagged \(x_0,\ldots,x_{b-1}\) in a second chain if nonempty. These chains partition all addresses and their endpoint ranks sum to \(a\). The number crossing rank \(j-2d\) is exactly \(\binom a{j-2d}=\Theta(2^a/\sqrt a)\), since every point of that rank occurs once. The estimate follows from Stirling’s formula at an \(O(\sqrt a)\) displacement from the middle. The supervisor suggested using a central band and multiple tokens on each such chain to attain the dense normalization. [de Bruijn, van Ebbenhorst Tengbergen and Kruyswijk, original symmetric-chain construction](https://pure.tue.nl/ws/portalfiles/portal/4373475/597494.pdf)

For each unordered pair \(\{u,v\}\) of false fillers and each crossing chain, put \(d\) distinct rows \((u,v,2^a+z)\) at starting ranks \(j-2d+b\), \(0\le b<d\). Move the highest starting token first and the others in decreasing order. Token \(b\) goes to rank \(j+d+1+b\) on that same chain by positive one-bit writes. It passes only vacancies. Previously moved tokens are above its destination, unopened tokens are below its source, other chains are disjoint and different filler pairs give different clauses. Move a single token at a time across the entire list. Only that token can occupy an active rank. It visits every rank of the band once, and all stages have an actual satisfying word obtained by setting the forced phase, or none at a neutral stage, and filling the table accordingly.

The number of mobile clauses is \(\binom f2 d\binom a{j-2d}=\Theta_\eta(n^3)\). Together with the fixed rows it is below \(\eta C\) by choosing the address-bank fraction small enough. Pad to exactly \(m\) with distinct clauses on the \(n-2^a-s\) fixed-zero variables that contain at least one negative literal, skipping already used clauses. There are \(7\binom{n-2^a-s}{3}-O_s(n)\) such unused rows. The same choice of fraction gives enough for every \(m\le(7-\eta)C\). All mobile names exceed their two fixed fillers, so normalizing each row internally preserves the address path.

Retain the first \(s\lfloor(2d+1)/s\rfloor\) observations at each token. The forced one-hot patterns cycle through complete \(s\)-periods for

\[
 T=\binom f2 d\binom a{j-2d}\;s\lfloor(2d+1)/s\rfloor
   =\Theta_{\eta,\gamma}(m\sqrt p)
\]

observations. Fix a single random tape along this oblivious chain. The shared NOTs split it into at most \(2^q\) contiguous intervals with coordinatewise increasing outputs. Each next NOT can split each previous interval at most once because its argument is increasing there. In one interval any two successful one-hot phase outputs agree, even with failed reports between them. Thus an interval of \(t\) retained observations admits at most \(t/s+1\) successes. Averaging over the tape gives \(\gamma\le1/s+2^q/T\). This proves the lower against arbitrary gate size and arbitrary coin supply. The input law is uniform on the retained observations and independent of the circuit. [Earlier signature and intermittent-error argument](named-sat-witnesses-on-clause-permissions-and-binary-lists.md#how-many-actual-address-bits-can-matter)

On this positive family a uniform reader tries all public table widths, all admissible band radii and the \(s\) phase labels or no phase, and returns the first assignment satisfying all received signed triples. For fixed \(s\) this takes polynomial time and uses no trajectory or token index. The construction asserts satisfiability along the chain. Arbitrary simultaneous movements of tokens can force incompatible phases or collide. Globally sorting the clauses introduces another input convention. Sorting the 2,048-row control lexicographically by the ordered pairs (address, sign) gives a decreasing raw bit at 48 of its 144 steps. The lower for that sorted encoding remains open.

## An exact threshold near the last satisfiable length

A word \(x\) satisfies exactly seven of the eight signs on every triple. At \(m=7C-r\), its list is the complete signed catalogue for \(x\) with exactly \(r\) rows removed. At each variable \(i\), the saturated number of negative occurrences is \((4-x_i)B\). With \(r<B\) this count alone determines \(x_i\) by comparison with \(3B\), giving an ordinary polynomial reader. A pair of words differing at one bit shares exactly \(7C-B\) clauses. This makes \(B\) the first omission count at which two witnesses can occur.

To obtain the same gate budget as saturation, use the bitwise inclusion order on nonzero \(p\)-bit addresses. For variable \(i\) write \(u_i\) for its number of strict supersets among the names and \(l_i\) for its number of strict subsets. Put \(t_i=\min(u_i,l_i)\) and \(K_i=\binom{n-1-t_i}{2}\). The following are positive Boolean tests on **each whole raw clause**, for which the saturated number of successes equals a known baseline plus \((4-x_i)K_i\).

* If \(u_i\le l_i\), flag a literal whose address strictly contains \(i\), or whose address equals \(i\) with a negative sign. This is the AND of “all one positions of \(i\) occur” with “some outside position occurs or the sign is negative”. Take the OR across the three literal positions. Every scope meeting a strict superset contributes seven, for baseline \(7[\binom n3-\binom{n-u_i}{3}]\). Among the other scopes, exactly those containing \(i\) contribute, giving \((4-x_i)K_i\).
* If \(l_i<u_i\), flag a literal with a one outside \(i\), or with all one positions of \(i\) present and negative sign. Take the AND across the three positions. A scope avoiding the entire closed lower set contributes seven, for baseline \(7\binom{n-l_i-1}{3}\). A scope meeting a strict subset contributes zero. The remaining \(K_i\) scopes each contribute \(4-x_i\).

Deleting one row lowers either statistic by at most one. A positive threshold at baseline \(+3K_i+1\) therefore returns \(1-x_i\) whenever \(r<K_i\). Positive sorting networks compute all these tests on the ordinary received bits, and a single \(n\)-wire inverter returns \(x\) in polynomial size with \(\lceil\log_2(n+1)\rceil\) NOTs. In particular \(K_{\min}=\min_{1\le i\le n}K_i\) satisfies \(K_{\min}\ge B-O(n^{3/2})\), since \(t_i\le\min(2^{|i|},2^{p-|i|})\le2^{p/2}<\sqrt{2(n+1)}\). The gap for \(K_{\min}\le r<B\) concerns the exact inversion price. The unique ordinary assignment is already computable there. [Lean count and puncture bound](../lean/DenseSignedSATRowCounts.lean)

For the matching lower, start at the all-ones word and change its named bits one at a time from one to zero. On each incident scope move the occupied row at the new forbidden sign vector into the old forbidden corner. Its one affected sign changes from zero to one. All addresses and row positions remain fixed. At each completed step the full set is exactly the saturated catalogue for the new word. Delete the same \(r<B\) row positions throughout. Every checkpoint still has its unique word, and successive raw inputs increase while their required named outputs decrease strictly. A signature interval contains at most one successful checkpoint. Hence \(2^q\ge\gamma(n+1)\). At saturation and \(n>3\) a step between these checkpoints usually writes several sign bits. Individual intermediate writes need not preserve satisfiability.

At saturation the address multiset and its total weight are constant. A comparable positive pair thus has identical raw address positions. A single changed old bit forces the indicated sign-row move, since the saturated sign-weight gain on each incident scope is exactly one. Two distinct old-bit flips do not commute on the three live tokens of their common two-dimensional sign face. The token at the doubly flipped corner lands in different slots along the two orders. This rules out a literal monotone square with four such prescribed words and fixed base array, while leaving the displayed chain intact. [Formal slot disagreement](../lean/DenseSignedSATRowCounts.lean)

## Reproduction and scope

The checker compares 62,048 exact weight extrema with direct enumerations and follows every address in symmetric-chain decompositions through dimension 14. At 256 address bits and \(m=3C\) the census gives a 772-NOT upper versus 777 from the raw list length. Two streams with 1,024 and 2,048 distinct signed clauses give 60 and 144 raw one-bit increases, with 45 and 108 retained forced observations. All returned phase extensions were verified on 359,424 clause instances including the initial inputs. Z3 separately excluded every alternative to the indicated phase on six selected lists.

Saturation controls at three and four variables compare 498 raw input-output cases on two compiled circuits over differing row and literal orders. At seven variables a three-NOT circuit reads all seven named bits after nine arbitrary deletions. The checker deleted actual counted rows and tested 256 signed inputs on 60,416 clauses. These are witness-output inversion bounds. The general dense upper still enumerates assignments, and the all-YES lower has polynomial witness search. An unrestricted circuit-size lower or a P versus NP implication requires additional evidence. [Construction and polynomial row reader](../experiments/hamming_weight_census_on_distinct_signed_sat_rows.py) · [Exact enumeration, raw circuits and solver checks](../experiments/check_hamming_weight_census_on_distinct_signed_sat_rows.py)

The follow-up determines the sharp per-site positive threshold, gives an additional forced decrease for a full witness on every larger unique radius, and obtains exact costs of three and four for all seven-variable unique lists. [Sharp positive address comparisons](sharp-positive-address-comparisons-on-punctured-sat-lists.md)
