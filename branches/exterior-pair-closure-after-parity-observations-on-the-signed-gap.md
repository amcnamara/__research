# How many exterior names can a parity transcript correlate?

On the repaired degree-thirty signed SAT lift, a positive transcript of rank \(t\le H/48\) can change singleton and pair moments on at most
\[
                     \frac{10928}{143}\,t<77t
\]
**exterior names**. Both endpoints of each changed exterior pair are in this set. On the same sources some rank-\(t\) named pins expose at least \(60t\) exterior names on every outcome. For \(1\le t\le4\) the maximum is exactly \(60t\). One parity can expose precisely \(0,1,2,4\) or \(60\) names. These statements concern the canonical zero-loss moments and their conditional Gaussian rounding. The earlier all-site theorem bounds every raw pair by allowing \(2688Dt\) names at \(t\le H/(8192D)\). The distinction matters for the ordinary verifier, which can optimize its pivots after the exteriors are drawn. [All-site conditioning theorem](conditioning-zero-loss-native-moments-on-a-few-parity-observations.md) · [Native moment construction](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md)

Write \(P=mL\) for the number of pivots, \(s=30P\) for the number of ordinary rows, \(D=3{,}571{,}320\) for the exterior degree and \(N=2s/D\) for the number of exterior names. Every row contains one pivot and two distinct exterior names. The sixty exterior ports at a pivot are distinct. On the successful spaced-repair event use
\[
   H=\lfloor(100D)^{-64}L\rfloor,\quad
   g=\lfloor\log_D(L)/16\rfloor\ge320,\quad d=\lfloor171H/580\rfloor .
\]
The pivot-to-exterior graph has girth greater than \(g\). Each nonempty set \(F\) of at most \(H\) rows has more than \(39|F|/20\) occupied sites and more than \(9|F|/10\) odd sites. We use the latter set, denoted by \(\partial F\), as a binary vector. The same geometric assumptions hold independently of the row signs. [Proof of the two expansion bounds and degree transfer](near-tree-boundaries-in-the-repaired-signed-socket-lift.md)

## Which measured characters can change a low moment?

Let \(V\) be the binary span of the supports of the observations, after substituting the raw spins for the native spins. Set \(t=\dim V\) and \(w=\max_{v\in V}|v|\le d-1\). Direct reads in the native truncated table additionally need the corresponding printed width to be at most \(d-1\). For adaptive observations take the queried list on each fixed transcript. The same result holds for any nonnegative likelihood on that list with positive pseudoexpectation.

For \(|A|\le2d\) the moment \(M(A)\) is the product of row signs in the unique representation \(\partial F=A\) with \(|F|\le4d\), or zero if no such representation exists. Every such representative lies inside \(H\), even when \(4d>H\), by the row-deletion bound in the degree transfer. A nonempty representative has \(|F|<(10/9)|A|\). If \(2|F|\le g\), the incidence graph on its rows and occupied sites is a forest. Replacing each ternary incidence node by the two pivot-to-exterior edges preserves cycle rank. A component with \(k\) row nodes has at least \(k+2\) variable leaves, so a nonempty forest has \(|\partial F|\ge |F|+2\). In particular all unconditioned exterior singletons and distinct exterior pairs have zero moment. [Finite row-deletion bound](short-row-boundaries-and-signed-parity-moments-in-lean.md)

Let \(V_{\rm det}=\{v\in V:M(v)\ne0\}\). Addition of two representatives is symmetric difference of their row sets. This proves that \(V_{\rm det}\) is linear and that its signs form a character. For an exterior singleton or distinct pair \(Q\), the set \(V_Q=\{v\in V:M(Q+v)\ne0\}\) is empty or one coset of \(V_{\rm det}\). Indeed the difference of two witnesses for \(Q\) represents their measured difference, and adding any deterministic measured witness preserves membership. All intermediate row counts here are at most \(2(10/9)(w+2)<H\) when \(t>0\). Growth then restores the short bound at each final boundary. A nonempty \(V_Q\) is a nonzero quotient class, since \(M(Q)=0\).

Expanding a hard transcript indicator in characters gives probability \(2^{-(t-\dim V_{\rm det})}\) for each assignment consistent with the deterministic signs, and zero for the others. The numerator for \(Q\) has Fourier support \(V_Q\); its signs differ there by the deterministic character. Thus on every positive hard outcome the changed entries are exactly the \(Q\) with \(V_Q\ne\varnothing\), and their values are signs. For a general likelihood all entries from one coset have one common conditional expectation up to their fixed signs. Its vanishing can remove a whole class. For an adaptive protocol the probability of each allowed path equals the atom probability for its realized list. The square of an indicator times a linear form is permissible because the indicator is idempotent and the product before squaring has degree at most \(w+1\le d\). This gives positive semidefiniteness for hard conditional rounding and hence for any nonnegative mixture of the hard outcomes.

Choose one \(v_Q\in V_Q\) per exposed low support and keep a basis \(v_j\) from these choices together with their \(Q_j\). Set \(V_0=\operatorname{span}\{Q_j\}\), \(S=\bigcup_j Q_j\), and \(n_0=|S|\le2t\). All names in \(S\) are exterior. For each exposed \(Q\), express \(v_Q\) in that basis and add the representatives of \(Q_j+v_j\) to the one for \(Q+v_Q\). The intermediate boundary size is at most \(w+2+2t\). Before an addition has been shortened by growth, the row count is at most \((10/9)(2w+4+2t)\le H\), using \(t\le H/48\), \(d\le171H/580\), and \(t>0\), hence \(H\ge48\). The final boundary is \(Q+u_Q\) for some \(u_Q\in V_0\); its size is at most \(n_0+2\). Its representative is short. We retain the space \(V_0\) as well as its union of names because \(\dim V_0\le t\), even if \(n_0=2t\).

## Count the pivots implied by the exterior observations

Call a pivot \(p\) fixed for this counting argument if \(\partial F_p=p+u_p\) for some short representative and \(u_p\in V_0\). Choose one witness for each of the \(h\) fixed pivots. Starting with the known sites \(S\), adjoin their row sets, retaining all sites of every adjoined row. Each row enters the union only once.

Suppose a witness has \(k>0\) new rows, with at most \(j\) fresh odd sites, where \(j=1\) at this stage and \(j\le2\) for the exterior witnesses below. A site is fresh if it is outside the known set just before adjoining the witness. At most \(j\) of the variable leaves on the new rows can be fresh. If \(2k\le g\), their incidence forest has at least \(k+2\) leaves, hence at least \(k+2-j\) old incidences. Each fresh site consumes two remaining incidences except for at most \(j\) odd sites. There are consequently at most \(k+j-1\) fresh sites. For \(2k>g\) and \(k\le H\), the number of leaves is at least \(2|U|-3k>9k/10\), where \(U\) consists of all occupied sites on the new rows. The same count gives fewer than \(21k/20+j\) fresh sites. Thus a unary witness adds at most \(a k\) sites for \(a=169/160\). An exterior pair or singleton adds at most \(3k/2\), with the one possible exception \(k=1\) and two fresh exterior sites. A witness with no new rows adds no sites.

Let \(\lambda=39/20\). For \(q_1\) rows accumulated in the pivot stage their occupied-site lower bound and the known-site upper bound give
\[
                         q_1\le \frac{n_0}{\lambda-a}
                             =\frac{160}{143}n_0.
\]
We justify staying inside \(H\) for this and the next stage below.

There can be more fixed pivots than the dimension of \(V_0\). To bound the excess, send a basis vector at \(p\) to \(u_p\in V_0\). Each vector in the kernel gives, by adding the corresponding \(F_p\), a row set with even incidence at every exterior. The map into row sets is injective since the pivot part of the boundary recovers the selected vector. Regard each selected row as an edge joining its two exteriors. Take the union \(R'\) of the supports of all these even subgraphs and put \(q'=|R'|\le q_1\). Every nonempty component contains a cycle. A simple cycle of length \(\ell\) gives a closed trail of \(2\ell\) distinct pivot-to-exterior edges in the native graph, since a pivot has distinct ports. Hence \(2\ell>g\) and there are at most \(2q'/g\) nonempty components. The occupied-site bound on \(R'\), with at most \(q'\) pivots, gives more than \(19q'/20\) exterior vertices if \(q'>0\). The binary cycle-space dimension is edges minus vertices plus components. Including the empty case,
\[
              h\le t+\left(\frac1{20}+\frac2g\right)q'
                 \le t+\frac9{160}q_1 .
\]

## Count the exterior names on the second union

Continue the same union by adjoining a chosen short witness \(F\) for each low exterior \(Q\) with \(\partial F=Q+u\), \(u\in V_0\). In the exceptional increment above, the single new row has two fresh exteriors. Each is odd on the chosen witness, since all other rows of the witness are old. They must be exactly \(Q\). Deleting this row from the witness gives a short representation of \(p+u\), with \(p\) its pivot. The first stage therefore fixed \(p\). Each of its thirty rows enters the union only once. Relative to the usual upper bound \(3k/2\) on fresh sites, these increments cost at most \(15h\) extra sites in total.

For \(q\) accumulated rows after the first stage the set of known names has size at most
\[
           n_0+a q_1+\tfrac32(q-q_1)+15h .
\]
When \(q\le H\), comparison with \(\lambda q\) gives
\[
       q\le \frac{n_0+(a-3/2)q_1+15h}{\lambda-3/2}
          \le\frac{17060}{429}t <40t .
\]
After substituting the bound on \(h\), the coefficient of \(q_1\) in the numerator is \(2/5>0\). These estimates hold throughout the construction by induction. Each next witness has at most \((10/9)(n_0+2)\le40t/9\) rows. The first-stage bound on \(q_1\) is already below \(40t\); starting at either stage with its preceding bound, \(40t+40t/9\le H\) before the next comparison. All fixed pivots are known by the end, so the known *exterior* names number at most
\[
    \frac{\lambda}{\lambda-3/2}
          [n_0+(a-3/2)q_1+15h]-h
       \le \frac{10928}{143}t .
\]
For the last substitution the coefficient of \(h\) is \(15\lambda/(\lambda-3/2)-1>0\); after substituting its upper bound the coefficient of \(q_1\) is positive as well. Every exposed exterior name belongs to the known set, including a name already in \(S\). For \(t=0\) the unconditioned forest calculation gives the asserted zero count.

## Exact small ranks and a construction at every rank

Two distinct low exterior supports \(Q,Q'\) in the same nonempty measured class have a common \(v\in V_Q=V_{Q'}\). Adding representatives gives a short one for \(Q+Q'\). Its boundary has size at most four, so it uses at most four rows by strong growth and is a forest. Its row count is even since its pivot boundary vanishes. The leaf bound forces exactly two rows, four distinct exterior endpoints and a common pivot. Thus \(Q,Q'\) are disjoint pairs. Two distinct exterior sites are incident to at most one common pivot by girth. All possible partners of \(Q\) consequently belong to one star. If \(Q\) is a row pair there, its partners are all the other twenty-nine row pairs. If it meets two different rows at that pivot, its only possible partner consists of the two other endpoints. Adding the two named row representatives establishes each stated partner. Thus a nonzero class exposes either a singleton, one pair, two crossed pairs on four names, or thirty row pairs on sixty names. Measuring the corresponding support attains each alternative (use a pair with no common pivot for the isolated pair). A measured deterministic row gives zero exposed names. A soft likelihood can make the common class expectation zero, in which case it erases all entries in that class. The singleton, ordinary pair and deterministic cases can all be realized on the same growing host.

Write \(h'=\dim(V/V_{\rm det})\). Each sixty-name class is characterized by a distinct pivot \(p_i\), whose singleton is congruent to a measured representative \(v_i\) by one row toggle. If \(t\le4\) there are at most \(h'\) such classes. In fact a dependence among at most \(h'+1\) of them would give a short representative for a nonempty set of \(u\le5\) pivot names. To see this, add the representatives of \(p_i+v_i\) and then the representative of their deterministic measured sum. As before the boundary stays within \(w+u\), and each new term uses at most \((10/9)(w+1)\) rows. The provisional row count is below \(H\), and the final support gives at most five rows. Every one of the \(u\) pivot names requires a distinct row. A forest on at least \(u\) rows has at least \(u+2\) odd sites, a contradiction.

If there are \(t\) such classes, they form a quotient basis. Compose any exposed \(Q\) with the indicated subset of their pivots, including its deterministic measured difference. This yields a short representative for \(Q\) plus \(u\le t\) distinct pivots. The same size estimate applies, now with at most \(w+u+2\) intermediate sites and at most six final rows. The forest leaf inequality and at least \(u\) rows force \(|Q|=2\) and exactly \(u\) rows. Each row belongs to one of the chosen pivots, so the endpoints of \(Q\) were already covered. If there are fewer than \(t\) large classes, there are at most \(2^t-1\) nonzero classes altogether, each remaining one exposing at most four names. The total is at most \(60(t-1)+4(2^t-t)\le60t\) for \(1\le t\le4\).

For the converse, greedily pack \(t\) pivots with disjoint exterior neighborhoods. Each chosen pivot excludes at most \(1+60(D-1)\) pivots, so there are enough for every \(t\le H/48\). No nonempty subset \(A\) of these pivots has a short representative. If it did, its length would be less than \((10/9)|A|\). It uses at least \(|A|\) rows at the packed pivots; their exterior incidences are distinct, and an even exterior boundary needs at least as many incidences on other rows. This would require at least \(2|A|\) rows. The distribution of these \(t\) pivot pins is therefore uniform. On every one of their \(2^t\) positive outcomes, the row toggle fixes the signed product on each of their thirty exterior row pairs. Their neighborhoods give at least \(60t\) distinct exposed names. This proves exact optimality for \(t=1,2,3,4\) and linear growth at all the registered ranks.

## Passage at the printed verifier

The conditional Gaussian coordinates on the unmarked exteriors are independent standard normals, jointly independent of the marked **exterior** coordinates and the optional constant-coordinate anchor. Cross moments with a pivot are immaterial when the pivot is chosen afterwards. Orienting the Gaussian signs by the anchor preserves the independent fair word on the unmarked sites. Couple to a fully independent fair exterior word by replacing the marked sites. Each replaced site, and each further informed exterior edit, changes the optimally completed ordinary loss by at most \(D\). The independent word's mean optimal loss exceeds the cutoff \(3s/32\) by \(\Delta s\), with \(\Delta=44390042645669/288230376151711744>10^{-4}\). Its \(N\) coordinates satisfy \(ND=2s\). Bounded differences consequently gives, after \(e\) further informed exterior edits,
\[
    \Pr(\text{strict pass})\le
       \exp\!\left[-\frac{\big(\Delta s-D[(10928/143)t+e]\big)_+^2}{sD}\right].
\]
Use \(60t\) in the formula through rank four. In particular \(t\le H/48\) and \(e\le\Delta N/8\) retain the bound \(\exp[-\Delta^2s/(4D)]\) on typical YES inputs. Both printers and arbitrary subsequent pivot and private completions are covered. Fresh conditional draws chosen adaptively obey the trial union bound. This is a property of Gaussian rounding from the indicated family of conditioned moments. An all-input way to select a different informative feasible solution or decode its higher moments still requires an argument. [Fair-word mean and printed verifier](rounding-an-exterior-correlation-row-at-the-original-verifier.md)

A different readout first averages many conditional matrices and then draws a single Gaussian. Its sharp log inverse pass probability on typical YES is $\Theta_D(\min\{N,N^2/(rT)\})$ at mean rank $r$ and maximum $T\le H/48$. The attaining signed construction takes a good exterior word as input. [Averaged matrices and the verifier](gaussian-rounding-after-averaging-conditioned-signed-moments.md)

## Reproduction

Run `python3 -B experiments/check_exterior_names_changed_by_parity_observations.py` with NetworkX installed. On a signed chain of five literal thirty-pair stars, 43,956 exterior supports gave respectively 296, 34,810, 4,350 and 5 classes of sizes one, two, four and sixty names. Exhaustive perfect-word fibers on a smaller chain checked 11,605 hard conditional entries on 211 attainable outcomes and 1,730 soft zeros. A mixed measurement menu attained maxima 60, 120, 180 and 240 over 255 choices through rank four. Six disjoint-pivot ranks exposed 60 through 360 names. An eleven-pivot exterior cycle with three rows per pivot fixed all eleven from ten independent pivot readings; this tests the need for the cycle-space correction when the row union can contain a cycle.

The checker also validates 1,122 literal row-union steps on 241 proxy families, including 58 two-fresh-endpoint charges. The 150-row padded Petersen fixture has contradictory total charge and five literal thirty-row stars. Using its degree-four local table directly on every named pin checked 12,447,525 exterior conditional entries. Its 290 exterior pins each marked one name and its five pivot pins each marked sixty. The two rational coefficients are checked by exact arithmetic. [Executable checks](../experiments/check_exterior_names_changed_by_parity_observations.py)


