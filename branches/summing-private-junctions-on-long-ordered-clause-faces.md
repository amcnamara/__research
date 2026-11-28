# Summing shared private states before fitting the marked differences

At \(t=2^{-256}\), every order of the registered five- and thirteen-clause packets on a connected planar pair core has a deterministic polynomial-time estimate of the original log partition within \(6m\) bits. Here \(m\) counts all printed proper ternary clauses. A private run can follow an arbitrarily long face between rank-one separators. The same estimator also treats an unreset cycle and visits to unrelated core edges in arbitrary order. It uses the printed order and preserves the joint planar core law. With the original bound of \(3m\) named variables it decides the zero-versus-\(m/16\) loss promise on this input class. The construction accepts more general bounded private packets whenever its computed rational distortion meets the budget. [Earlier groups of at most three marked edges](ordered-clause-packets-on-planar-faces.md) · [Executable cycle estimator and explicit face strip](../experiments/hidden_state_strips_on_ordered_clause_faces.py)

Directly fitting each link of a face strip can exceed the tolerance on the actual partition. On a 380-clause satisfiable input with 40 five-row links, the error floors are 2,507 bits in the geometric order and 2,381 bits after optimizing the compatible disk rotations. The budget is 2,280 bits. Summing the shared states between two fits gives a certified error below 16 bits on this same input. The general conditional complexity-class objective remains open.

## Two positive fits and an exact intermediate state sum

Read the literal decomposition into a planar retained pair/field core and a two-state private cycle. A marked link \(i\) touches its own retained edge of difference \(b_i\), consecutive private states \(h_i,h_{i+1}\) and its own helpers. Enumerate all helper fillings at both boundary orientations and verify that the resulting positive matrix depends on the core only through \(b_i\). Denote it by \(K_i^{b_i}(h_i,h_{i+1})\). Unmarked separators use a single matrix and must have rank one. The state cycle closes at the actual printed site. The usual scope and character checks retain every original clause, free spin and multiplicity. Each marked difference belongs to an actual retained edge. A field anchor, if needed, belongs to the planar graph. [Literal decomposition](counting-signed-edge-types-around-a-private-clause-cycle.md)

For a positive two-by-two table \(M=(a,b;c,d)\) in row order, put \(R=ad/(bc)\). The minimum possible maximum absolute log-weight change in a positive rank-one fit is
\[
                         \delta(M)=\tfrac14|\log_2 R|.
\]
Indeed any factor-\(D\) change alters cross odds by at most \(D^4\); multiplying the diagonal by \(R^{-1/4}\) and the off-diagonal by \(R^{1/4}\) attains the bound. For rational arithmetic choose \(s\le R^{-1/4}<(1+2^{-p})s\) by integer fourth-root comparison. Set \(a'=as,\ b'=b/s,\ c'=c/s,\ d'=b'c'/a'\). All four ratios to the real optimum are within \((1+2^{-p})^3\) in both directions. Factor the result as \((a',c')^\top(1,b'/a')\). Preserve rank-one inputs exactly. The program records the actual maximum two-sided ratio \(D\).

First fit \(K_i^b\) separately at each \(b\), obtaining \(\ell_i^b(r)q_i^b(s)\). Charge \(D_i=\max_b D(K_i^b)\) **once** for that packet. At fixed core differences, the private state at each junction now sums independently. Its exact contribution is
\[
            J_i(b_{i-1},b_i)=\sum_{h=0}^1 q_{i-1}^{b_{i-1}}(h)\ell_i^{b_i}(h).
 \tag{1}
\]
This includes the junction across the end of the supplied sequence. A separator makes the corresponding index a singleton. Thus a run following \(R_j=u_jv_j^\top\) starts with \(\sum_h v_j(h)\ell_{\rm first}^b(h)\) and ends with \(\sum_h q_{\rm last}^b(h)u_{j+1}(h)\). Both are exact unary mark weights. Adjacent separators give an exact scalar. All endpoint multipliers, including helper counts, are part of the partition.

Fit each two-by-two \(J_i\) to rank one, at price \(E_i\); keep unary and scalar junctions unchanged. The results give one scalar and unary weights \(w_i(b_i)\) on the marked edges. Multiply those weights into the original retained-edge weights and contract the resulting planar zero-field model by its signed Pfaffian. All activities and fitted tables are positive rationals. Core-difference pins can be added before this contraction. For its answer \(S\), the complete original partition, with the same pins, satisfies
\[
                   S/D_{\rm all}\le Z\le S D_{\rm all},
      \qquad D_{\rm all}=\prod_i D_i\prod_i E_i . \tag{2}
\]
The first product compares the actual private weight pointwise before summing \(h\). The second compares the exact sum (1) pointwise on the complete core word. Both inequalities survive the final core sum. The method uses sparse local fits even when the edge differences have many joint constraints. The native private conditional at a chosen core remains available by the original ordered matrix product. The decision guarantee in (2) does not supply a polynomial full sampling moment.

The algorithm takes \(p=16+\operatorname{bitlength}(\#\mathrm{packets})\). At fixed local packet size the enumerations cost constant time per link aside from rational arithmetic. Each positive table has polynomial bit length, as do the product weights. The previously established planar contraction and rational comparison thus take polynomial time. If \(D_{\rm all}\le2^{6m}\), compare \(S^2\) with \(2^{-13m}\). The true mass is at least one for a perfect input and at most \(2^{3m}t^{m/16}=2^{-13m}\) on a far input. [Planar rational contraction and pinning](ordered-clause-packets-on-planar-faces.md#the-signed-planar-contraction)

## Cost on all native five- and thirteen-row mixtures

The registered matrices have the exact form
\[
             K_i^b(h,k)=t^{(s_i+b)([h\ne a_i]+[k\ne c_i])}M_i(h,k).
 \tag{3}
\]
For a five-row link \(s_i=0,\ a_i=c_i=1\); type \(A\) or \(B\) chooses the helper's exceptional corner \(00\) or \(11\). For a thirteen-row link \(s_i=1\), with \((a_i,c_i)=(0,1)\) or \((1,0)\). In all cases \(M_i\) has value \(1+t\) at its exceptional corner and 2 elsewhere. This follows by summing the fifth or thirteenth row over its one helper. The remaining rows impose the two indicated penalties. [Original five-row print](counting-signed-edge-types-around-a-private-clause-cycle.md#finding-a-shortest-swap-witness) · [Thirteen-row native tables](ordered-clause-packets-on-planar-faces.md#a-growing-pair-with-identical-marked-edge-types)

Write \(F,T\) for the numbers of five- and thirteen-row links and \(n=F+T\). The cross odds in (3) have both-sided ratio at most 2 independently of \(b\). The first fit costs less than one bit per link including rounding. More importantly, it commutes exactly with positive diagonal row and column scalings: the cross odds and \(s\) stay fixed, and the reconstructed fourth entry scales correctly. Thus the fitted matrix is (3) with exactly the same \(\widehat M_i\) for both \(b\). Its entries are between \(1/2\) and 4. In an outer product of \(\widehat M_i\) the ratio between its two row weights, and the ratio between its two column weights, are each in \([1/8,8]\). Changing the outer-product normalization separately at each \(b\) only multiplies the adjacent junctions by mutually canceling unary mark scalars. Their cross odds stay fixed.

At a marked junction write \(u=s_{i-1}+b_{i-1}\) and \(v=s_i+b_i\). Up to such unary factors, the two terms in (1) have state prefactors \(C_0,C_1>0\) with both-sided ratio at most 64. When the incident preferred bits agree, the table has form \(C_0+C_1 t^{u+v}\) after naming the preferred summand first. Its values lie between \(C_0\) and \(65C_0\). With opposite preferences on a five/thirteen junction, \(u_5=b_5\le 1+b_{13}=v_{13}\), so the table after factoring out \(t^{b_5}\) has form \(C_0+C_1 t^{v_{13}-b_5}\) with the same bounds. Both kinds have ideal fit cost at most \(\frac12\log_2 65<4\) bits.

Only an opposed thirteen/thirteen junction can remain. For any fixed value of the second difference, the ratio of the junction weights at the two first differences is a positive weighted average of the two first-link change ratios \(1,t\), up to a common unary scalar. Varying the second difference therefore changes this ratio by at most \(1/t\). The ideal fit costs at most 64 bits. Equivalently, at the level of the minimum loss, this junction charges \(1+\min(b_{i-1},b_i)\). Its nonlinear part differs from \((b_{i-1}+b_i)/2-1/4\) by exactly \(1/4\) in absolute value.

There are at most \(T\) opposed heavy junctions and at most \(n\) marked junctions altogether, even without a single reset. The second-stage dyadic overhead summed over all junctions is below one bit. Consequently
\[
                \log_2 D_{\rm all}<5n+64T+1
                  =5F+69T+1 < 6m,\qquad m\ge5F+13T, \tag{4}
\]
for any nonempty registered mix. Separators and retained rows only increase the available budget. Swapping the two names of a physical private bit changes both incident preferences together. Positive diagonal state gauges \(D_i(h)\) likewise cancel between \(K_{i-1}D_i\) and \(D_i^{-1}K_i\); the changes of outer-product normalization leave (1) equivalent up to unary gauges. These operations introduce no hidden state degeneracy or partition scalar. Arbitrary input tables outside (3) retain the directly computed check (2).

## A strip with the private sites present

Along a cofacial path \((x_0,\ldots,x_d)\), put \(p_i=h_i\oplus x_i\). In the geometric order \((p_i,x_i,x_{i+1},p_{i+1})\) the three consecutive differences are exactly \(a=h_i,\ b=x_i\oplus x_{i+1},\ c=h_{i+1}\). This is a bijection at each fixed core. The start and end states at a separator are distinct original sites, with a weight \(v_{\rm prev}(h_0)\) at the start and \(u_{\rm next}(h_d)\) at the end.

To realize the estimate (2) with these spins present, use a normalized positive distribution \(\pi_i(a\mid b)\) proportional to \(\ell_i^b(a)\), including \(v_{\rm prev}(a)\) at the first link. Keep all previously computed scalar and unary junction weights. The \(i\)-th disk has table \(w_i(b)\pi_i(a\mid b)\). At the last link multiply by \(u_{\rm next}(c)/\sum_s u_{\rm next}(s)\). The endpoint sums themselves already occur in \(w_i\). Summing the \(p_i\) recovers exactly the value of the folded planar calculation at every core. Each table has form \(P(a,b)Q(c)\), which satisfies the four-terminal identity in the displayed geometric order: its two complementary-product sums both equal \(Q(0)Q(1)[P(0,0)P(1,1)+P(0,1)P(1,0)]\). Thus all these disks fit simultaneously along the same ribbon on the supplied face. Independent signs in \(p_i=h_i\oplus x_i\oplus g_i\) just permute the corresponding state values. This is an explicit strip representation of the fitted mass. The two-stage fit prices the native conditional **after** the shared state is summed and need not approximate every original hidden filling pointwise.

## Why the best direct link fits can still miss the native partition

Take a core cycle of \(d+1\) edges, \(d\) even. Print four equality clauses per edge using a free complementary pad. Mark the first \(d\) consecutive edges with type \(A5\) and insert one actual sixteen-row rank-one separator, which prefers both ends one at strength two. There are \(m=9d+20\) clauses and \(4(d+1)\) bits. All-zero core bits, all private states and helpers one, give a perfect word.

For one link in geometric order, the complementary-product ratio used by the optimal positive disk repair is
\[
        D^4=\frac{(1+t)(1+t^2)}{4t},\qquad D>2^{63.5}.
\]
This follows from \(K^0=(1+t,2;2,2)\) and \(K^1=\operatorname{diag}(t,1)K^0\operatorname{diag}(t,1)\). The real optimum multiplies \(a\ne c\) entries by \(D\) and \(a=c\) entries by its reciprocal. Each positive term must attain the corresponding extreme to equalize the two sums at this optimal price. In the order \((p_i,x_i,p_{i+1},x_{i+1})\), complementary states toggle both hidden labels at fixed \(b\). The ratio of the diagonal to off-diagonal sums becomes \((1+t)/2\), so the optimal distortion is \(D_e=(2/(1+t))^{1/4}<2^{1/4}\). [Four-terminal optimal fit and rational realization](ordered-clause-packets-on-planar-faces.md#a-positive-four-terminal-table-and-its-optimal-planar-replacement)

The complete compatible direct-fit cost on this cycle is \(d\log_2D\) in the fixed geometric order, and \((d-2)\log_2D+2\log_2D_e\) when optimized. To see why interior rotations are forced, call their four ports \(A=p_i,B=x_i,C=x_{i+1},D'=p_{i+1}\). After removing that disk, the previous and next disks give disjoint paths \(A\!-\!B\) and \(C\!-\!D'\). The retained edge \(B\!-\!C\) is also disjoint from a path \(A\!-\!D'\) through the preceding disk, the rest of the core cycle via the unmarked closing edge, and the following disk. Neither of these two pairings may alternate at that disk. Only the geometric rotation remains, up to reflection. At an end, the cap edge and the neighboring disk still force the first pairing. Moving the degree-two end state around its incident disk-to-core edge realizes the cheaper alternative; these two moves are independent. In both allowed rotations the two state differences \(a,c\) are side differences. Multiplying by unary state gauges therefore gives the same factor to every complementary product and leaves these prices unchanged. The rational repairs alter the total log price by less than one bit.

The error of the resulting *mass* also grows faster than \(6m\). In the all-zero core choose alternating private states starting and ending at one. The exact helper-summed entries on these unequal pairs are all 2. Every interior optimal disk multiplies its entry by \(D\); both optimized end entries are at least their true weights divided by \(D_e\). The rank-one end weight at the chosen states is at least one. The true complete mass is at most \(2^{4(d+1)}\), since every printed weight is at most one. Even after rounding, the log of the fitted-to-true ratio is at least
\[
       d+(d-2)\log_2 D-2\log_2 D_e-4(d+1)-1
                        \ \ge\ 60.5d-O(1).
\]
The direct method's original budget is \(54d+120\). This lower bound uses an actual term of the contracted partition. Diagonal state gauges telescope in that term. The conclusion applies to direct linkwise minimum-worst-error disk fits in their supplied or least-cost compatible rotations; the positive construction above uses the junction sum.

The same input prices a proposal that retains both the core and private-state tracks of a direct fitted strip. Let \(E\) be the all-zero core cycle with all state sites one, summing its free pads and all original helpers. Its native unnormalized weight is \(2^{2d+2}\), so \(P(E)\ge2^{-2d-2}\). On this word every geometrically forced interior disk scales its true entry by \(1/D\). End disks in either of the two methods contribute only a constant ratio, and rational rounding costs less than a further factor two. Dividing by the actual partition comparison gives
\[
     Q(E)/P(E)\le 2^{O(1)}D^{-(d-2)} Z/Z_{\rm fit}
                 \le 2^{-124d+O(1)}.
\]
Consequently the full reverse second moment is at least \(P(E)^2/Q(E)\ge2^{122d-O(1)}\). This event also applies to any mixture of these gauge choices and either of the two direct fitting rules, with arbitrary completion on the remaining sites. The finite event bound for \(d=40\) is at least \(2^{4760}\). The observable uses the returned private states and core together. Resampling the private states conditional on a fitted core is a separate proposal.

## Opposite promises on long mixed faces

On an oriented core cycle of length \(d+1\) print the two complementary-pad clauses charging just the \(1\to0\) corner of each edge. The sum is half the number of changing edges on the cycle, so every edge has a genuine pair coefficient. Attach a side-\(s\) square grid outside the cycle at one common vertex, with four equality clauses and a fresh free pad at each grid edge. The inside face still contains the long marked path and the retained planar width grows with \(s\).

Use \(d=160s^3\), and put \(T=15d/16\) thirteen-row links in one contiguous interior block. Split the remaining five-row links between its two ends, in the same order in both printings, and retain the sixteen-row separator. In the first printing alternate \(A13,B13\) throughout the block. In the second place all its \(A13\) links first and then all its \(B13\) links. The types have identical multiplicities. The all-zero core makes both five-row endpoint penalties vanish and every marked \(b\) zero. In the alternating order the private preferences can be satisfied simultaneously. In the two-run order exactly \(T-2\) interior state sites meet opposing preferences. Each such site pays at least one on every assignment. Choosing the previous right preference at each conflict, setting both reset ends to one and all helpers to one attains the lower bound at the all-zero core. Thus the native minima are \(0\) and \(T-2\). The row count is
\[
                m=7d+8T+18+8s(s-1),\qquad 16(T-2)>m .
\]
For the inequality the difference is \(d/2-50-8s(s-1)>0\). Both the run without an interior separator and the consecutive five-row stretches have unbounded length. The folded algorithm also applies directly on the thirteen-row Euler-order triangle family, independently of the more detailed native sampler proved for that core. [Euler layouts and exact sampler](affordable-cuts-on-an-expander-order-of-cold-triangles.md)

The checker compares 512 rational local fits under diagonal gauges, 128 literal packet assignments, 512 ordered conditional masses, and 12 pinned core sums representing 196,608 native words after restoring free pads. It evaluates 72 explicit strip contractions across the two state gauges and the folded, fixed-disk and compatible-disk choices. Two unreset orders also pass 32 complete conditional checks and six pinned core sums. For the 40-link adverse example, direct two-state transfer with the closing core parity gives both reported global errors. The native mixed controls at 2,338, 2,818 and 3,778 original clauses have far minima 148, 178 and 238. Both 2,338-clause cold decisions were computed by planar contraction. [Exact checker](../experiments/check_hidden_state_strips_on_ordered_clause_faces.py)

    python3 -B experiments/check_hidden_state_strips_on_ordered_clause_faces.py
    python3 -B experiments/check_ordered_clause_packets_on_planar_faces.py
