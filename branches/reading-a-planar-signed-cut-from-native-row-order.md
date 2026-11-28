# Reading a planar signed cut from native row order

On the unsigned 24-copy physical XOR path, a polynomial-time calculation encloses the odds of the first parity directly from the ordered native rows and two opposed perfect matchings whenever the recovered signed interaction is planar with its field and readout pins. An interval excluding one certifies the favored bit. The calculation includes every cycle orientation, both physical selector phases and the fixed-word microscopic error.

On a growing, fully frustrated square grid, the calculation has two layouts favoring opposite first bits. They have identical matchings, strengths, physical row multisets and \(2^{L^2-1}\) homogeneous orientations in either first-bit sector. The true error probability is \(e^{-\Omega(L^2)}\) at fixed original-admissible strengths. A local count of possible preimages proves the margin even with one copy of the specified reward layout. A separating cut gives a complementary limitation on what the global microscopic error bound can certify. [Native signed-pair estimate](signed-pair-interactions-from-physical-row-order.md)

## Recovering the signed graph

Let \(K\) count physical parity sites and use the one-round buffered crossing printer. In the first perfect matching every pair is opposed. The second matching can impose opposition directly or use positive OR. Each of its pairs must then contain a one, and the first matching supplies exactly \(K/2\) ones, forcing opposition throughout. Traverse the alternating cycles, taking the least numbered site of each as its orientation variable \(x_v\). Record the offsets \(\epsilon_i\) so the parity at site \(i\) is \(x_{v(i)}\oplus\epsilon_i\). The first site's offset is zero. Extra matching rows that are tautologies on these cycles leave these orientations feasible.

Native copy controls are identifiable from the positive selector and negative output of an output pin, or from the copy, Boolean setting and line of the unique native gate in a ternary control. Comparing the recovered candidate against its actual signed tuple distinguishes the 21 controls per copy. Thus one can read the controlling physical site without knowing the latent signed cut. There are 504 distinct controls per site. In an ordinary segment work letters alternate with equality buffers. A paired segment instead gives, for all \(504^2\) ordered control pairs, two consecutive work letters from distinct sites followed by two equality buffers. A unary segment gives the two repeats of each of the 504 controls on one site followed by two buffers. The demanded terminal probe retains its native location. These patterns recover the marked sites and their multiplicities.

For the canonical indexed printer, read the first and last four letters of each complete group, then advance by its known length. This uses \(O(K)\) native row queries under the group-format promise. When given an explicit candidate word one can verify the entire permutation by regenerating it from the inferred groups and comparing each original tuple. The code provides both entry points and checks that every crossed site pair has the matching cross of its complementary mates. [Indexed native printer](../experiments/crossed_control_rows_on_the_xor_path.py) · [Row recognizer and planar readout](../experiments/planar_rewards_from_printed_rows.py)

Two complementary crosses involving sites \(i,j\) yield one reward for \(x_{v(i)}\oplus x_{v(j)}=\epsilon_i\oplus\epsilon_j\). A grouped unary at \(i\) rewards \(x_{v(i)}=1\oplus\epsilon_i\). Write \(S(x),H(x)\) for the satisfied pair and unary multiplicities. For phase \(b\in\{0,1\}\), let \(W_b(x)\) be its actual canonical mass, with all private variables and path parents summed. The native formula is
\[
 \log W_b(x)=A_b+g\{\gamma_b^2 S(x)+\gamma_b H(x)\}+E_b(x),
 \quad g=(2/21325)\theta,\quad
 \operatorname{osc} E_b\le\Delta=Ke+4\,2^{-N}.
\]
Here \(N\) is the original selector count, \(\theta=3/(1024^{k_s+1}-1)\) and \(e\) is the printed fixed-word bound at the chosen work, selector and spacer strengths. At the stated strengths \(\gamma_b>1/2\) in each phase, and \(e/g\) can be made arbitrarily small at fixed admissible choices. The error applies on the entire common-weight slice \(K/2\). [Singleton coefficients and uniform remainder](signed-pair-interactions-from-physical-row-order.md#a-bound-uniform-over-every-word-of-a-common-weight)

## Partition sums with the readout and field anchor present

Set \(q_b=e^{g\gamma_b^2}\) and \(h_b=e^{g\gamma_b}\), and let
\[
 Z_s(q,h)=\sum_{x:\,x_Y=s}q^{S(x)}h^{H(x)}
\]
for the first cycle \(Y\). Introduce one extra vertex \(*\) fixed to zero. A unary at \(v\) is a signed edge to \(*\). Add an edge from \(Y\) to \(*\) to pin its difference to \(s\), including when the two already have an interaction. Require the resulting graph to be planar. Multiply the two entries for parallel physical rewards and take out self-loop constants. Find a planar embedding of each component and triangulate with unit edge weights. The spin differences are precisely those edge sets of even incidence in the dual. Even incidence is necessary by telescoping around each face and sufficient since face boundaries span the cycle space of a connected plane graph. Each difference word has one lift on the component containing the fixed field vertex and two lifts on each other component, including an isolated orientation. Pin the marked edge of the dual sum and use the cubic dual's decorated matching Pfaffian. Singleton and two-vertex components need only direct sums. This calculates \(Z_s\) exactly for positive rational entries. [Planar Ising inference, Schraudolph and Kamenetsky](https://papers.neurips.cc/paper_files/paper/2008/hash/816b112c6105b3ebd537828a39af4818-Abstract.html) · [Repository planar augmentation](../experiments/planar_cold_clause_partition.py) · [Pinned dual partition](../experiments/planar_physical_parity_joins.py)

The canonical odds \(O_b=W_b(Y=1)/W_b(Y=0)\) consequently satisfy
\[
 e^{-\Delta}\frac{Z_1(q_b,h_b)}{Z_0(q_b,h_b)}
 \ \le\ O_b\ \le\
 e^\Delta\frac{Z_1(q_b,h_b)}{Z_0(q_b,h_b)} .                 \tag{1}
\]
Only one oscillation is charged in a ratio. The aggregate physical odds are a convex combination of \(O_0,O_1\), weighted by the two positive sector-zero masses. Taking the smallest lower and largest upper endpoints therefore encloses the original odds with no supplied phase weights.

Directed rational evaluation avoids cancellation in the small parity bias. For \(\lambda=(2559/2560)^a\), use \(p_0=\lambda/(1+\lambda)\), \(p_1=2\lambda/(1+\lambda)^2\), \(t=1-2p_b\). Logarithmic differentiation gives
\[
 \gamma_b=\frac{48(\lambda p_b'/p_b)t^{23}}{\sum_{j=0}^{47}t^j}.
\]
The prefactor \(\lambda p_b'/p_b\) is \(1/(1+\lambda)\) or \((1-\lambda)/(1+\lambda)\), respectively. Interval exponentiation by squaring encloses \(\lambda\). A positive Taylor series encloses \(q_b,h_b\). Evaluate the rational planar sum at the componentwise lower and upper entries since all its coefficients are nonnegative. The code also encloses \(e^\Delta\) and increases its precision with \(K\). All bit lengths, including those of the Pfaffian computation, are polynomial in the explicit input length and requested precision. A positive margin beyond (1) can be certified to any smaller positive numerical tolerance.

## A cut bounds the signal available to the global estimate

For a signed logical edge \(ij\), let \(n_0,n_1\) be its two multiplicities. Give it capacity \(\gamma_b^2|n_0-n_1|\). Give each edge to \(*\) capacity \(\gamma_b|u_0-u_1|\) from its unary multiplicities. Add capacities on any common edge. Flipping all logical orientations on one side of a \(Y\)-to-\(*\) cut bijects the two sectors. The scaled log weight of any word changes by at most \(g\) times the cut capacity. Summation and minimization over cuts yield
\[
 \left|\log\frac{Z_1(q_b,h_b)}{Z_0(q_b,h_b)}\right|
 \le g\,\operatorname{mincut}_b(Y,*) .                         \tag{2}
\]
This includes canceled parallel signs and disconnected anchors. For fixed strengths with \(e>0\), an \(o(K)\) separating capacity in either phase prevents the two-phase test (1) from certifying a strict sign in all sufficiently large sizes. An ordinary bounded-weight grid with a bounded weighted degree at the readout has precisely this limitation. A more local bound on the microscopic error could give additional information. Even with arbitrarily strong planar frustration, removing all unary rewards gives equal *leading* sector sums by global complementation.

## A fully frustrated grid with a certified physical bit

Let \(L\ge2\), \(p=L^2\), and \(m=2L(L-1)\). Include every edge of an \(L\)-by-\(L\) open square grid. Let the upper-left square in clockwise order have corners \(Y,P,F,Q\), with \(F\) diagonally opposite \(Y\). Give its two edges on \(YPF\) multiplicity \(4m\) each and the two on \(YQF\) multiplicity \(m\) each. All ordinary grid edges have multiplicity one. Use \(4m\) unary rewards for \(F=0\). The anchor and readout pin both fit inside this square face. Vertical edges request equality and horizontal edges request the row number modulo two, with the top row zero. For layout \(\sigma\in\{0,1\}\) toggle the requests of both edges incident to \(Y\) by \(\sigma\). Each elementary square has odd sign parity for both layouts. The strong path requests \(Y\oplus F=\sigma\) and the weak path requests the opposite value. The underlying grid has growing treewidth.

Assign one fresh complementary rail pair to each incidence and to each unary reward. Reserve three further pairs per orientation. Printing the paired crosses and unary groups uses the original work and equality inventory. With \(R\ge1\) identical copies of every reward the width is
\[
 K=6p+(52m-16)R\le58Rm .
\]
Changing \(\sigma\) changes only the private row order. Both versions have the same two matchings, variable names and physical multiset. Each first-bit value has \(2^{p-1}\) homogeneous orientations, each with a unique matching word of weight \(K/2\).

The decisive comparison counts all wrong orientations. If \(Y=1-\sigma,F=1\), complement every bit. It yields a distinct word with \(Y=\sigma,F=0\) and gains \(4Rm\) unary rewards with every pair score preserved. If \(Y=1-\sigma,F=0\), set \(Y=\sigma\) and \(P=0\), retaining all other bits. Initially exactly one strong edge fails. Both now pass. The weak path loses at most \(Rm\) and the only possible ordinary edge loss is the remaining edge at \(P\), of multiplicity \(R\). Thus the pair gain is at least \(R(3m-1)\). Each image has at most two preimages in this case, one per previous \(P\). Including the full physical oscillation, in each phase and after summing phases,
\[
 \frac{\Pr(Y\ne\sigma)}{\Pr(Y=\sigma)}
 \le e^\Delta \max_b
 \left\{2e^{-g\gamma_b^2R(3m-1)}+e^{-4g\gamma_b Rm}\right\}.
                                                                    \tag{3}
\]
This accounts for the orientation entropy even when the grid exterior has exponentially many configurations. With \(58e\le g/8\), both \(\gamma_b>1/2\) and \(m\ge4\) give the simpler bound \(3\exp[-gRm/2+4\,2^{-N}]\). In particular \(R=1\) gives exponentially small physical error as \(L\) grows. Equation (3) proves that the exact leading partition comparison in (1) detects the designated sign for all sufficiently large sizes. A concrete finite high-confidence version on a \(3\)-by-\(3\) grid uses \(R=\lceil32/g\rceil\), still with the same original microscopic strengths, and has log correct-to-wrong odds above 276 in either layout.

## Reproduction

Run `python3 -B experiments/check_planar_printed_reward_sectors.py` with NetworkX available. The checker decodes all 2,016 controls at four native sites and checks all 254,016 ordered crosses of two sites. It validates one full 21,293-letter native permutation, detects an interior mutation and rejects a planar logical graph whose field anchor makes it nonplanar. It recovers 2,032 complete groups in six frustrated grids through 16,274 literal row queries, checks 1,058 orientation words and compares 420 sector sums with exhaustive enumeration. The \(3\)-by-\(3\) local maps check 512 wrong assignments including their separate preimage counts. At \(a=200000,\ J=k_s=190\), the directed calculation certifies both opposite unary placements on an actual 24-site path. The finite replicated grid has a 1,927-bit replication and a 1,972-bit native row count. Its checker reads 256 indexed crossed pairs and proves the physical odds floor by rational inequalities. The large count is indexed symbolically. [Planar sector calculation](../experiments/planar_rewards_from_printed_rows.py) · [Native and finite comparisons](../experiments/check_planar_printed_reward_sectors.py)
