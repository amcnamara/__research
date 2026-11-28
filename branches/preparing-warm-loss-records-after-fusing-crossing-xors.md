# Preparing a warm record by grouping the XOR that crosses three clause pairs

A uniform polynomial-size quantum circuit prepares the complete signed record
\[
   |\Psi\rangle=Z^{-1/2}\sum_x (7/8)^{V(x)/2}|x,V(x)\rangle
\]
to trace distance \(\exp[-\Omega((\log r)^2)]\) on a growing connected family with a fixed positive density of ordinary ternary clauses. Here \(V\) counts false **printed** clauses, \(Z=\sum_x(7/8)^{V(x)}\), and \(r\) counts the original degree-24 core rows. The input contains the signs and scopes. The guarantee holds for every signing on scopes passing the polynomial test below. The family includes the same satisfiable and far signings on which separate emission for each clause or each overlapping pair gives trace distance \(1-e^{-\Omega(r)}\). A deterministic product of rational local averages also estimates \(Z\) to relative error \(\exp[-\Omega((\log r)^2)]\). [Separate-emission obstruction and both promise classes](why-disjoint-ordinary-clause-pairs-spoil-warm-syndrome-preparation.md) · [Original XOR circuit](preparing-warm-loss-records-by-coherent-syndrome-decoding.md)

## The test on the printed formula

Recognize the six ordinary clauses of each star as three overlapping pairs with disjoint five-site supports. Its center is a retained XOR packet, with one unshared site in each pair. Recognize that packet by its four ternary forbidden corners of the same parity. Require the center packets to cover every pair exactly once and the fifteen-site star supports \(U_j\) to be disjoint. Write \(U=\bigcup_j U_j\). The other signed XOR packets are the exterior rows, with their full ternary scopes. On these sheets each exterior private row can be read from a fresh outside site. More generally remove any exterior row with at least two outside sites each occurring in just this row. After subtracting such rows, delete \(U\) from every remaining row. Call the resulting incidence graph the projected graph. Its row degrees must be two or three, and its old-site degrees at most 24.

1. Require distinct two-site rows to have distance greater than 16 in the graph where projected rows are adjacent if they share an outside site.
2. Let \(N\) be the number of exterior rows plus seven times the number of stars. Put \(\ell=\lceil\log_2(2N)\rceil\), \(j=2\lceil\log_2(1+\ell)\rceil+4\), and \(L=12+2j\). Mark each row whose ball of bipartite radius \(2(L+1)+1\) contains a cycle. Require the **projected** binary vectors of the marked rows to be linearly independent.

Breadth-first search and binary elimination decide this test. It uses only the printed scopes. The two-site rows and all cycle balls refer to the graph *after* removing the stars' sites and the private rows. Any projected graph satisfying the test has the estimates below. In particular the test needs no weight enumerator or minimum-distance oracle. [Recognizer and decoder](../experiments/fusing_crossing_xors_in_warm_loss_records.py)

## What the grouped label must retain

A star emits a single 15-bit symbol \(m\), with real amplitudes \(\alpha_j(m)\) given by the normalized Walsh transform of \((7/8)^{V_j(x)/2}\) on its fifteen bits. Its loss includes the center XOR and all six ordinary clauses. For \(\eta=7/8\), each exterior XOR independently emits either zero or its complete three-site mask. Its relative signed amplitude is \((-1)^{s_i}t\), where
\[
 t=(1-\sqrt\eta)/(1+\sqrt\eta)=15-4\sqrt{14},\qquad
 p=t^2/(1+t^2)<1/896,\qquad \lambda=2t/(1+t^2)=1/15 .
\]
Compute the XOR \(h\) of all emitted masks. From \(h\) outside \(U\), first recover each private row bit, subtract its full mask, and decode all the remaining row errors as described below. Subtract the full masks of the resulting exterior row word from the original \(h\). Its restrictions to the \(U_j\) are the group symbols whenever the row word is correct. In particular a row meeting a star still contributes its third, protected site to the reconstruction. XOR the estimates into the original labels and uncompute the decoder's workspace.

For a label tuple \(a\) let \(c_a\) be its normalized product amplitude and \(h_a\) its syndrome. The ideal Fourier vector before normalization is \(v=\sum_a c_a|h_a\rangle\). Applying old-site Hadamards recovers the product of all printed amplitudes, up to a global factor. In a pair of tuples giving the same \(h\), their exterior row words differ by some subset \(A\). It has zero boundary outside \(U\), and every group-mask difference is forced to be the restriction of its full boundary \(\partial A\) to that group. If \(A\) is empty the two tuples coincide. The absolute off-diagonal collision mass is therefore
\[
 C=\sum_{\substack{A\ne\varnothing\\\partial_{\rm out} A=0}}
        \lambda^{|A|}\prod_j\sum_m
          |\alpha_j(m)\alpha_j(m+(\partial A)|_{U_j})|
 \ \le\sum_{\substack{A\ne\varnothing\\\partial_{\rm out}A=0}}\lambda^{|A|}.
 \tag{1}
\]
The inequality is Cauchy–Schwarz for each normalized local state. A fresh outside site excludes its private row from this sum. In particular (1) is uniform in all literal signs. If \(\delta\) is the error probability of the exterior decoder under the independent row-bit law with noise \(p\), the nonzero garbage part has norm at most \(\sqrt\delta\). The corresponding terms in \(v\) have squared norm at most \(\delta+C\), and \(|1-\|v\||\le C\). The complete trace error after clearing labels, applying Hadamards and computing the actual loss is at most
\[
                         \sqrt\delta+\sqrt{\delta+C}+C. \tag{2}
\]
This compares the joint state with zero ideal garbage, so discarding all work registers preserves the estimate.

## Bounding all collisions by inserting the exterior rows

For a set \(I\) of projected rows, \(S_i\) their outside supports and \(\sigma_v\) independent fair signs, consider
\[
 H(I)=\mathbb E_\sigma\prod_{i\in I}(1+\lambda\chi_i(\sigma))
     =\sum_{A\subseteq I:\,\partial_{\rm out}A=0}\lambda^{|A|},
 \qquad \chi_i(\sigma)=\prod_{v\in S_i}\sigma_v.
\]
Insert all marked rows first. Their rank gives \(H=1\) exactly. In any subsequent step adding \(i\), the ratio is \(1+\lambda\langle\chi_i\rangle_I\), where the expectation uses the positive product weights for \(I\). The complete graph has a tree ball at \(i\). With \(i\) absent and the old spins on its outer tree frontier fixed, its two or three root spins are in independent branches. This holds in every intermediate graph, which only omits more factors. Exterior couplings can give the frontier any distribution. A uniform bound on each conditional root magnetization therefore suffices.

At an old site directed towards a missing parent row there are at most 23 child factors. A child's contribution has magnitude at most \(\lambda\prod |m_a|\), where the \(m_a\) are its descendant spin magnetizations. The site combines incoming signed values \(b_q\) by \(\tanh(\sum_q\operatorname{atanh} b_q)\). Both rules follow by summing the independent child branches at the two possible parent signs. At most one child factor has two sites. From a boundary bound \(u\le1\) the next bound is
\[
  G(u)=\tanh\!\left(22\operatorname{atanh}(u^2/15)+\operatorname{atanh}(u/15)\right).
\]
A site with 23 ternary children satisfies the same bound since \(u^2\le u\). Iterating \(G\) twelve times from one gives less than \(1/8\). An exact rational upper calculation replaces \(a,b\) by \((a+b)/(1+ab)\) when combining positive inputs, rounding **up** to multiples of \(10^{-8}\) after each whole level. The twelfth value is \(3860701/10^8\).

For faster contraction put \(k=23/15\). In one step, summing the incoming magnitudes bounds every message by \(ku\) and a site with only ternary children by \(ku^2\). Across a two-site factor the child has only ternary factors left because two different two-site rows share no old site. In two steps a site with only ternary children has bound \(k^3u^2\), and the other sites have bound \([(22/15)k^2+k/15]u^2\). Both coefficients are below 4. After \(L=12+2j\) layers the bound is \(u_L\le 2^{-2^j}/4\). The marked radius includes these layers even after removing the inserted root. Thus \(|\langle\chi_i\rangle_I|\le u_L\), by conditioning on the frontier and taking the product of the branch means. Telescoping gives
\[
                      0\le C\le H(\text{all})-1
                      \le \exp(N\lambda u_L)-1
                      =\exp[-\Omega((\log N)^2)] . \tag{3}
\]
Short cycles may have long-range communication through their exterior. Their initial partition of one and the conditional frontier estimate cover those couplings.

The normalization also gives a classical warm count. Write \(n\) for the number of old bits, \(R_e\) for the number of exterior XORs, and \(z_j=2^{-15}\sum_x\eta^{V_j(x)}\). By Parseval and the definitions of the normalized factor states,
\[
                Z=2^n[(1+\eta)/2]^{R_e}\prod_j z_j\ \|v\|^2.
\]
The displayed rational product without \(\|v\|^2\) has relative error at most \(C/(1-C)\) when \(C<1\). Both its numerator and denominator have polynomial bit length.

## Decoding independent row errors on the projected graph

At an unmarked row reserve one outside check as parent. Every other check predicts the row bit by XORing its known syndrome with its other incident row estimates. Directed suggestions have errors determined solely by their child subtrees, independent of the true parent row bit. For eight hard rounds, a ternary row takes the majority of its two suggestions and zero. A two-site row outputs zero. On a tree every directed error is at most \(p\) in these rounds: initially it is \(p\), and a ternary update costs at most \((23p)^2+46p^2<p\). On a subtree free of two-site rows, each hard update obeys \(p_{i+1}\le(23p_i)^2+46p\,p_i\). The first reduces the initial bound \(1/896\) by a factor below \(2/3\). Every following factor is below \(1/2\) since \((2\cdot529/3+46)/896<1/2\). Its seven-round bound is below \(1/65536\).

The eight-level ball at a ternary row contains at most one two-site row by the separation test. At least one of its two check branches is therefore free of those rows. With \(p_*=1/896\) and \(q=1/65536\), its eighth-round error is bounded by
\[
                     (23p_*)(23q)+p_*(23p_*+23q)<1/16384.
\]
For soft messages give the predicted bit at a ternary boundary weight 16383 and its opposite weight 1. A two-site boundary uses prior weights \((895,1)\). Every later row multiplies the same prior by the weights supplied by its one or two child checks, which sum products at each allowed parity.

For the ratio \(W\) of wrong to true weight, the mean of \(\sqrt W\) is less than \(1/64\) at a ternary boundary and less than \(1/14\) for a prior. The square root of a parity-check ratio is bounded by the sum of the child square roots: for two children the ratio is \((W_1+W_2)/(1+W_1W_2)\), and induction includes all 23. Independence of the prior and child-error subtrees bounds the row update by \(1/14\) times the product of these sums. These facts use the true row-noise probability, including for the hard boundary predictions. [Detailed ratio proof for ternary rows](preparing-warm-loss-records-by-coherent-syndrome-decoding.md#sparse-error-decoding-at-the-actual-row-weight)

Scale every mean by \(529/14\). Let \(a_i,b_i\) bound these scaled means at ternary and two-site rows. Initially \(a_0\le3/5,\ b_0\le529/196\). At most one of all the row children under a ternary root has two sites. A two-site root has only ternary children. Consequently
\[
   a_{i+1}\le a_i\left(a_i+(b_i-a_i)_+/23\right),\qquad
   b_{i+1}\le(23/14)a_i .
\]
For the first inequality the two factors average up to 23 child bounds each, with absent children contributing zero. Three iterations give \(a_3\le0.03719610,\ b_3\le0.29952334\), with the same upwards rational rounding. From a common bound \(m\le 3/10\), two more rounds have common bound at most \((23/14)^2m^2\). A ternary root first uses two checks each bounded by the largest scaled child, and a two-site root draws its children only from ternary rows, whose one-step bound is \(m^2\). Since \((23/14)^2(3/10)<0.82\), after \(3+2j\) soft rounds each unmarked error is \(\exp[-\Omega(2^j)]\) by Markov's inequality on \(\sqrt W\). The marked radius contains all hard and soft descendants. Subtract the unmarked estimates and solve the independent marked vectors by elimination. This succeeds whenever all unmarked bits were correct, so \(\delta\le N\exp[-\Omega(2^j)]\). Taking \(2^j\ge16\ell^2\) proves the trace guarantee through (2) and (3).

The soft integer weights have polynomial bit length since their unfolded trees have \(46^{O(\log\log N)}\) nodes. Reversing the Boolean decoder after copying its answer clears temporary work. To synthesize a star, start with fifteen uniform old bits, reversibly compute its loss, and filter the local amplitude with a uniform \(q\)-bit comparator and a zero outcome after ancillary Hadamards. The threshold for loss \(v\) approximates \(2^q\eta^{v/2}\) to a constant number of units by integer arithmetic. Uncompute the local loss without measuring it. The conditioned amplitudes differ by \(O(2^{-q})\) after normalization since all seven-factor amplitudes are bounded below by \(\eta^{7/2}\). The squared success norm of each block is bounded below by a positive constant. Apply the fifteen local Hadamards only after this preparation. Use the one-bit signed exterior preparation of the XOR circuit, and \(O(q)\) local retries at precision \(q=\Theta((\log(2N))^2)\). The total preparation error and probability of exhausting a retry cap are \(\exp[-\Omega((\log N)^2)]\). On exhaustion one can return a uniform old word with its computed coherent loss. These finite gates and capped calls preserve the full-record bound.

## A fixed positive density passes the scope test

Use the original three independent partitions of \(r\) core row labels into bins of size 24, with \(r/24\) bins of each color. There is positive limiting probability of a clean connected core, with distinct rows sharing at most one site. The high-probability properties of the previous mixed family can be imposed at the same time. All but \(o(r)\) rows have tree balls of fixed radius 48 in the bipartite graph. Pick centers among them greedily at pairwise row-sharing distance greater than 20. Each exclusion ball has bounded size, so any sufficiently small fixed \(k/r=\gamma>0\), up to rounding, is available. Select the three arms and add the same private rows as in the preceding construction. [Core ensemble and clean probability](core-sign-parity-from-a-balanced-leaf-fourier-outcome.md#a-regular-core-inside-the-private-leaf-construction) · [Star geometry and promise bounds](why-disjoint-ordinary-clause-pairs-spoil-warm-syndrome-preparation.md#disjoint-pairs-meeting-an-untouched-equation)

The core part of one star is a tree of the center and three arms. Each projected two-site row reaches that tree through one erased site and is within two native row steps of its center. A second attachment of the same row, or a projected path of at most 16 row steps between two such rows of the same star, would close a cycle within the radius-48 ball. The connecting path through the erased star and the exterior projected path use different incidences. Between different stars a projected path of that length would put their centers at distance at most 20. Thus every remaining core row loses at most one site and the two-site rows satisfy the separation test.

It remains to establish the *occurrence* of the rank test. In the original graph a radius \(2(L+1)+1\) exploration exposes only \(M=(\log r)^{O(1)}\) slots. Conditional on a collision-free exploration, each next slot has collision probability \(O(M/(r-O(M)))\). The expected number of cyclic roots is \(O(M^2)\), so with high probability fewer than \(\sqrt r\) roots are marked. Projecting rows and deleting sites can only remove such cycles and paths. [Exploration bound](preparing-warm-loss-records-by-coherent-syndrome-decoding.md#removing-the-rows-near-short-cycles)

With high probability every nonempty set of \(h\le\sqrt r\) original core rows has more than \(5h/3\) distinct old neighbors. Indeed, for \(v=\lfloor5h/3\rfloor\), the expected number covered by some \(v\) sites is at most
\[
          {r\choose h}{r/8\choose v}(8v/r)^{3h}
            \le [K(h/r)^{2-v/h}]^h
            \le [K r^{-1/6}]^h
\]
for an absolute \(K\). Sampling without replacement in each color and taking the arithmetic-geometric mean over color counts gives the probability factor. Summing over \(h\) tends to zero. Such a row set has more than \(h/3\) odd neighbor sites because the incidence count is \(3h\).

Suppose a set \(A\) of at most \(\sqrt r\) rows had zero projected boundary. For every two-site row in \(A\) its two outside sites must each meet another row in \(A\). The two other rows are distinct by cleanliness. The resulting three-row neighborhoods for different two-site rows are disjoint by separation. Hence there are at most \(|A|/3\) two-site rows in \(A\). Its native odd boundary lies among the erased sites, with at most one erased incidence for each such row. This contradicts the odd-neighbor bound. In particular the marked vectors pass the explicit rank test. The small-set expansion is used only to prove existence and never needs to be certified by the circuit. With \(\gamma\) also satisfying the preceding mixed-sheet bounds, the very same packed scopes support the earlier SAT and \(V_{\min}>m/16\) obstructions and the present successful fusion.

## Literal controls and the limit of the result

Four full mixed records keep two exterior signed XORs next to an actual printed star. With exterior scopes \((1,16,17),(16,17,18)\), their projected cycle rows are independent. Both sign frames give exact fidelity one after decoding and discarding the actual labels. Changing the second row to \((6,16,17)\) makes the projected vectors coincide. Their native difference occupies the protected sites 1 and 6. In both frames the new test rejects, the absolute collision is positive and at most \(1/225\), and the complete fidelity of the specified elimination decoder is between \(0.997777\) and \(0.997778\). These finite controls use reduced check degrees.

The checker compares 786,432 literal old words and 524,288 labeled entries, including the Walsh transform of each full block and the native norm. It also verifies 2,048 signed conditional tree boundaries, 96 row-insertion identities and 2,072 decoded symbols on a tree with two directly observed private rows. The original XOR-only suite reproduces its previous six complete overlaps. [Exact mixed checker](../experiments/check_fusing_crossing_xors_in_warm_loss_records.py) · [Original regression](../experiments/check_preparing_the_warm_xor_loss_record.py)

    python3 -B experiments/check_fusing_crossing_xors_in_warm_loss_records.py
    python3 -B experiments/check_preparing_the_warm_xor_loss_record.py

The guarantee applies at the stated warm parameter to the certified layouts. General ordinary-clause overlap, a warm-to-cold decision on arbitrary signed inputs and the conditional complexity-class objective remain open.
