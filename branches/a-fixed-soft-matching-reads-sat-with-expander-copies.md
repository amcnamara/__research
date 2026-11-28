# A fixed positive mismatch weight preserves the first-edge SAT readout

Fix any admissible original path strengths \(a,J,K\). There is an explicit rational \(\eta>0\), independent of the formula, its size and the private-edge order, with the following property. On the unsigned 24-output XOR path, impose disjoint hard affine tables on at most three edge parities each. Give a factor \(\eta\) to each disagreement of the **fixed consecutive matching** \((1,2),(3,4),\ldots\). The tables can be printed from an instance of the perfect-completeness E3-SAT gap. The first physical edge is even on YES and odd on NO with error at most
\[
                (2^{20}-9)^{-1}+2^{-58m}<1/4 .
\]
Here \(m\ge32\) is the old clause count after divisibility padding. The path length depends only on \(m\). The probability sums the original weights of all parents, individual outputs, selectors, gate variables and colors. Both values of the first parity have positive probability even at a fixed size. Its opposite copy on edge two is free to disagree.

The change from the failed occurrence chain is the replacement of its copy links by balanced signed expanders. A chain admits a single disagreement separating the first calibration run from the old clauses. In the new wiring a connected set containing the designated occurrence pays for its boundary. [Finite-penalty chain control](a-finite-copy-penalty-erases-the-first-path-readout.md)

## Guarded clauses and the 42-edge cell

Start with a gap E3-SAT list with YES minimum zero and NO minimum at least \(m/16\). Delete unused names and duplicate the entire list 32 times if required to make \(m\) a multiple of 32. Put \(r=m/32\). Print \(r\) calibration triples \((y,y,y)\) first. For each old triple \((a_1,a_2,a_3)\) add \((\neg y,a_1,h)\) and \((\neg h,a_2,a_3)\) with its own helper \(h\). This list of \(t=2m+r\) clauses is connected through \(y\) and uses at most \(4m+1\) names. For \(y=0\), choosing all helpers zero attains the minimum \(r\). For \(y=1\), minimizing each pair over its helper gives exactly the loss of its old clause. On either promise, fix one assignment of the correct switch attaining its sector minimum. Every assignment of the wrong switch has at least \(r\) more violated guarded clauses than this assignment. [Guard computation](sat-from-affine-observations-on-the-physical-xor-path.md#one-fixed-edge-reads-the-sat-answer) · [Håstad's E3-SAT gap, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

Each path coordinate denotes the parity of the 24 physical outputs on that edge. Give each of the seven nonempty subsets of three literal positions, indexed by masks \(s=1,\ldots,7\), three consecutive matched pairs \((v_{sj},c_{sj})\) for \(j=1,2,3\). The triple of \(v\)'s at each \(s\) has hard table \(\{000,111\}\). On the \(c\)'s impose four odd-parity checks with label triples
\[
                  (3,5,6),\quad(1,6,7),\quad(2,5,7),\quad(4,3,7).
\]
In order down this list, each check takes the first unused \(c\) at its label. Reserve \(c_{s2}\) for the occurrence terminal at each singleton \(s=1,2,4\). The remaining unused \(c\)'s are free. These are all the internal hard tables. A signed literal at a cloud vertex of phase \(x\) supplies terminal value \(p=x\oplus{\bf1}_{\text{literal positive}}\), the complement of its truth value. With all 21 matching pairs equal, these terminals specify the six copies of each \(1\oplus\bigoplus_{i\in s}\mathrm{truth}_i\). Thus the cell has exactly 18 odd edges when its clause passes and 42 when it fails. Repeated positions receive distinct terminals. [Six-copy cell](two-rounds-of-observations-on-the-physical-xor-path.md#the-fixed-matching-and-the-formula-round)

The cell also has exact coordinates away from agreement. Fix its three terminal values \(p\) and its 21 arbitrary flags \(f_{sj}=v_{sj}\oplus c_{sj}\). Write \(w_s\) for the common \(v\) value at label \(s\), so \(c_{sj}=w_s\oplus f_{sj}\). The three terminals determine the three singleton \(w\)'s. The last three odd checks then express each pair \(w_3,w_5,w_6\) in terms of \(w_7\). Substitution in the first check determines \(w_7\), whose coefficient is three modulo two. Hence every \((p,f)\) has exactly one word. Linearity makes all edit costs independent of the initial word. Flipping one terminal at fixed flags changes four labels (all subsets containing its literal) on all six copies, for 24 physical parity changes. For a single flag the entire column histogram is

| Physical parity changes | 1 | 17 | 19 | 23 |
| --- | ---: | ---: | ---: | ---: |
| Number of the 21 flags | 6 | 3 | 6 | 6 |

For example, the six unused \(c\)'s change only themselves. The other columns follow by substituting the unit flag in the four displayed checks, filling each \(v\) with \(w_s\) and each \(c\) with \(w_s\oplus f_{sj}\). The independent inverse-matrix certificate checks all 42 unit responses against the literal equations. [Clause coordinates and exact edit costs](../experiments/check_soft_copy_clause_coordinates.py)

## A balanced occurrence graph with degree at most three

For each logical variable with \(d\ge1\) occurrences, set \(q=\lceil\sqrt d\rceil\). Start with the looped eight-stub Margulis–Gabber–Galil square on \(q^2\) points. At \((i,j)\) its four forward coordinates are
\[
          (i+2j,j),\ (i+2j+1,j),\ (i,j+2i),\ (i,j+2i+1)\pmod q .
\]
Give each point a cycle through its eight distinct stubs. Match each forward stub to the corresponding reverse stub of its target. This makes \(4q^2\) edges and works even for base loops or parallel edges. Subdivide one cycle edge in each of \(d\) distinct bags. The new vertex in each such bag receives one occurrence terminal. If \(d\) is odd, subdivide one additional cycle edge. All bags are cycles of length 8 to 10. With \(e\) internal edges and \(n\) cloud vertices,
\[
      e=12q^2+d+(d\bmod 2)\le50d,\qquad
      n=8q^2+d+(d\bmod 2)\le34d .
\]
The internal degree is at most three, and each occurrence vertex has two internal incidences and one terminal. Every edge has distinct endpoints after stub replacement.

Each internal edge contributes exactly one pair of new consecutive path parities, one at each endpoint. Give both halves of an edge the same offset \(\sigma_e\). Give precisely half of the even number \(e\) of edges offset zero and half offset one. At each vertex impose one hard table permitting the list of its offsets or its bitwise complement. Include its occurrence \(c\) if present with the signed literal offset given above. This table defines a unique vertex phase \(x_u\). A matching disagreement on an internal edge is exactly a phase change across it. A uniform cloud of either phase has precisely \(e\) odd physical parities. Thus uniform copies of a frequently used variable introduce no coherent field favoring one assignment.

For a set of cloud vertices \(U\), write \(b=|\partial U|\). The base square has \(|\partial D|\ge h_0 |D|\) for \(|D|\le q^2/2\) with \(h_0=2/5\). Indeed the indicator bound for the degree-eight adjacency gives \((8-5\sqrt2)|D|(1-|D|/q^2)\). For \(q=1\) the asserted base inequality is vacuous. Write \(P,F,E\) for the counts of partial, full and empty bags of \(U\). Each partial bag contributes at least two cycle crossings, so \(P\le b/2\). The smaller of the full and empty base sets has at most \(q^2/2\) bags. Its edges to the opposite type cross the cloud cut, and at most \(8P\) further edges can meet partial bags. It follows that
\[
    h_0\min(F,E)\le b+8P,\qquad
    \min(|U|,|U^c|)\le10(P+\min(F,E))\le130b .
\]
Use \(h=1/130\) for every cloud, including clouds for private helpers. The balanced stub construction and the clause-coordinate comparison were supplied independently in the supervisor's checks. [Formalized MGG spectral bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

There are \(3t\) literal occurrences, so all clouds together have at most \(102t\) vertices. The cell and internal-cloud pairs use \(k_0=42t+2\sum_i e_i\le342t\) path edges. Pad to \(k=342t\). The difference is a multiple of four. On each four-coordinate pad impose the disjoint complements \(z_3=1-z_1,\ z_4=1-z_2\), with the usual soft pairs \((1,2),(3,4)\). Every pad has two odd bits. Its four allowed words have either zero or two matching disagreements. Fix the entire padding word in all comparisons below. Its soft factor then cancels, and the same inequalities survive summation over padding.

The hard tables on cell variables, cloud incidences and padding are disjoint. Each has arity at most three. Move the matched pair of the first singleton terminal to positions 1 and 2, with its \(c\) first. Permuting pairs and reversing within this pair preserves the physical consecutive matching. The first path parity equals \(1-x_*\) identically, where \(*\) is the named vertex of the first \(y\) occurrence. All remaining coordinates can be assigned by the same deterministic order at each cell. This construction changes only the observed tables on the fixed path and the indexing of their scopes.

## The full physical law and the two error bounds

Let \(W(z)\) be the unnormalized microscopic weight at a full parity word \(z\), summing all other variables. Two physical estimates have different uses. For Hamming distance \(D\),
\[
       W(z)/W(z')\le R^D,\qquad R=(342/341)^{9a}.
\]
Toggle one specified output among the 24 on each differing edge and keep all other microscopic letters. This is a bijection of the two parity fibers. The output pin and the four guard tables change at most nine distinct private control types, each repeated \(a\) times. Each changed private factor has ratio at most \(342/341\). All other packet, field and spacer factors cancel. This gives the local comparison at any layout, including on damaged cells. [Microscopic output toggle](acceptance-and-second-moment-of-microscopic-xor-flips.md#comparing-the-mean-ratio-with-its-maximum) · [Parity-path application](a-finite-copy-penalty-erases-the-first-path-readout.md)

For a global comparison, in common units \(H(|z|)\le W(z)\le F H(|z|)\), with \(F<2^{k/200}\) and \(H(j)=\sum_b C_b q_b^j\), \(C_b>0,\ 0<q_b\le2^{-89}\). The two charts sum all free parents. The probability law in this theorem assigns mass proportional to \({\bf1}_A(z)W(z)\eta^{B(z)}\), where \(A\) is the hard round and \(B(z)\) counts consecutive matching disagreements. The physical envelope will be charged once when comparing coherent assignments. [Physical parity weights and original-strength constants](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Choose the fixed rational
\[
                 \eta=\big(2^{-20}R^{-27}\big)^{130}.
\]
The bounds also hold for every smaller positive \(\eta\). Round each cloud to its majority phase, breaking ties toward zero. At a fixed padding and a fixed majority assignment \(x\), the coherent word has uniform clouds and zero cell flags. Its odd count, including the pads, is
\[
                18t+24V(x)+\sum_i e_i+(k-k_0)/2 .
\]
For an arbitrary word of this sector, let \(S\) be the union of its minority vertices and \(L\) its set of raised cell flags. Given \(x,S,L\) and the padding, the word is unique by the cell coordinates. Relative to the coherent word its internal-cloud disagreements are at least \(h|S|\), and its cell disagreements number exactly \(|L|\). Changing vertex phases from the coherent word toggles at most three new internal halves per vertex and at most one terminal per vertex. The latter costs at most 24 cell parities at fixed flags. Then setting the flags costs at most 23 more parities per flag. This proves a physical edit distance of at most \(27|S|+23|L|\).

Sum the local ratio bound over all \(S,L\), enlarging to all subsets. At the fixed padding the total mass of this majority sector is between the coherent mass and that mass times
\[
          (1+\eta^hR^{27})^{102t}(1+\eta R^{23})^{21t}
              \le (1+2^{-20})^{123t}<2^{m/100}.
\]
The last bound uses \(t=65m/32\) and \(\ln 2>1/2\). Every wrong-majority coherent word has at least \(24r\) extra odd edges relative to the chosen correct assignment at that padding. Its physical mass is at most \(F2^{-89\cdot24r}\) times the correct coherent mass. Sum over at most \(2^{4m+1}\) logical assignments and divide by the correct coherent contribution at the same padding. The uniform ratio then survives summation over pads. Consequently
\[
  \Pr(\text{wrong switch majority})
       \le 2^{4m+1+k/200+m/100-89\cdot24r}<2^{-58m}.
\]

For the actual first port, condition on any fixed majority sector and padding. If \(*\) has the minority phase, take its entire connected minority component \(D\) in the switch cloud. Flip just \(D\), preserving every cell flag and all other cloud phases. This removes exactly \(|\partial D|\ge h|D|\) internal disagreements. It preserves the majority sector, and its parity edit distance is at most \(27|D|\). For each specified \(D\) this map is injective by the unique cell coordinates, so the total probability of that component is at most \((\eta^hR^{27})^{|D|}\). In a multigraph of maximum degree three there are at most \(9^{j-1}\) rooted connected sets of size \(j\). Fix port orders and use the depth-first tour of a canonical spanning tree inside the set. Its \(2(j-1)\) steps determine the visited set and admit at most three choices apiece. Summing at the specified port gives
\[
   \Pr(x_* \ne \operatorname{majority}_y\mid\text{majorities, padding})
        \le\sum_{j\ge1}9^{j-1}2^{-20j}=(2^{20}-9)^{-1}.
\]
This bound holds on either promise and includes all cell flags. Together with the majority estimate it proves the first-edge claim.

There is a positive floor at fixed \(\eta\). Complement all three parities of the first terminal's cloud table and leave every other parity, including edge two, alone. This involution preserves all hard tables, toggles edge one and changes at most three matching flags. Its weight ratio in either direction is at most \(R^3\eta^{-3}\). Each first-bit value therefore has probability at least \((1+R^3\eta^{-3})^{-1}\). A coherent word and its image also realize an agreeing and a disagreeing first matched pair on each input.

A uniform bounded-error additive-\(1/4\) quantum estimator for this fixed-penalty marginal would put SAT in BQP. Under the external premise \(P=BQP\), such an estimator would give \(P=NP\). Producing the estimator on general inputs remains open.

## Reproduction

Run `python3 -B experiments/soft_matching_expander_first_edge.py`. The checker constructs actual disjoint table scopes and entries on connected guarded YES and NO inputs. Across four paths with 133,380 printed parities in total, it makes 48 full-word comparisons and checks 2,817,120 literal table assignments. It measures the physical parity edits and matching disagreements on coherent, damaged and component-erased words. It checks the cut estimate on all vertex subsets of the one-occurrence cloud and on cuts of nine larger cloud sizes. The option `--print-example yes` or `--print-example no` emits the complete zero-indexed hard table system for a 22,230-edge path. Entry bit zero refers to the first site listed in a table. [Printer and finite controls](../experiments/soft_matching_expander_first_edge.py)
