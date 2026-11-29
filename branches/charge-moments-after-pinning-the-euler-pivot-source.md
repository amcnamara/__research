# Charge moments and perfect completions on the signed Euler pivot source

The growing four-regular Euler family admits a perfect ordinary and native word at **every prescribed pivot vector**. When the total charge is odd, each assignment has at least one even-parity row. On the expanding family a genuine sum-of-squares pseudoexpectation makes every row odd through degree linear in the number \(n\) of pivots. On the periodic two-track order the first even refutation degree is four. The computations below use the actual signs of the printed input. [Earlier matrix with one exterior factor](conditioning-one-exterior-gram-on-pivot-monomials.md)

On the odd expanding family there is an explicitly countable sector of \(n2^{29n}\) perfect words. A polynomial algorithm extends **every positive cylinder on a sufficiently small linear number of arbitrary named bits** to a perfect word in that sector, including pins on the private printed sites. The uniform sector and the pseudoexpectation have distinguishing advantage of order \(t/n\) for \(t\) adaptive bit reads, starting at three reads. The independent Gaussian hyperplane of the same conditional exterior Gram still has exponentially small chance of passing after an affordable linear pin budget and unrestricted reoptimization of the pivot bits. The word and sampling results cover this signed Euler family. The general 15+15 reduction still requires a constructor on every YES input. [Complete reduction](growing-incidence-girth-at-the-hard-repair-shore.md)

## Two graphs read from the signed rows

Use spin \((-1)^x\) for a raw bit \(x\). Each of the \(n\) pivot stars has fifteen occurrences of each sign on sixty distinct exterior names. Two rows at pivot \(v\) come from the two visits of one Euler tour of a connected four-regular host \(H\). The other 28 rows have private exterior pairs. Repeated exterior names are edges of \(H\). At the two visits the odd-literal equations are

\[
 Z_v X_aX_b=s_v,\qquad Z_v X_cX_d=s'_v,\qquad
 X^{\delta_H(v)}=\tau_v=s_vs'_v .
\]

The sign of an odd equation with three raw names is \((-1)^{1+\#\{\text{negated literals}\}}\). Either visit can have either pivot sign. Choose the first visit by a fixed input-dependent order. In the graph \(B\) with a vertex for each of the \(2n\) visits, the repeated exterior names form the tour cycle and the pivots form a perfect matching. The full core is exactly the signed degree-three vertex equation system of \(B\). Contracting the matching gives \(H\). The exterior degree distinguishes the private and core rows after recovering the source and its signed name map from a bare or decorated print. Fix the resulting port order and gauge when interpreting pins. The designated pivot names may be supplied. [Received-input decoder](../experiments/recovering_signed_five_row_paths.py)

For any supplied pivot bits, start at any exterior cycle site and propagate all the required two-site parities. The circuit closes precisely when \(\prod_v\tau_v=1\), independently of the pivot word. For negative product, reverse the requested parity on any chosen tour row and propagate again. The circuit closes and this is the unique even row. Complement all core exterior bits if the chosen row is ordinary-false. It becomes ordinary-true and every other row of the cycle stays odd. Fill each private pair to its odd parity. The resulting old loss is zero, and the minimum even count at those pivots is exactly \((1-\prod_v\tau_v)/2\). The ordinary path completion returns an actual word with zero failed original clauses under either printer. All steps after recognizing the source are linear in its length. The same componentwise argument works when the entire exterior row graph is a pseudoforest, with one even row per negatively signed cycle after substituting the pivot vector.

## The degree of the full parity test

Use boolean spin relations \(X_i^2=1\). A normalized degree-\(D\) linear functional is nonnegative on squares of all polynomials of degree at most \(D/2\) and annihilates each stated row equation times every multiplier fitting the degree budget before multilinear reduction. For the cubic graph \(B\) and the complete old odd-row system, feasibility at each degree is equivalent. Restriction gives one direction. For each private row of sign \(s\) give its two spins values \(T,sZ_vT\) with an independent fair spin \(T\). Conditional on all these signs, every old site is constant or a signed core site. Substitution preserves degree and squares. Averaging preserves positivity, enforces every private row identically and leaves all core constraints. This also works if equations on both sides are given by the four forbidden corners.

The four-edge equations on \(H\) give another quantitative comparison. Given a host functional through degree \(2D\), set \(Z_v=s_v X_aX_b\). For a private row of sign \(s\) one may set its spins to \(X_aT,ss_vX_bT\). The second visit equation becomes the host charge, all private equations hold identically, and each site has host degree at most two with the private signs fixed. This gives the whole old degree-\(D\) functional. In the other direction write \(A=X_aX_b,\ C=X_cX_d\). The identity

\[
 AC-s_vs'_v=(Z_v A-s_v)Z_v C+s_v(Z_v C-s'_v)
\]

shows that the old degree-\(D\) functional restricts to a host functional at degree \(D-2\), since a multiplier of degree at most \(D-6\) fits both old constraints. The private substitutions in these two descriptions give the same independent uniform private completions at fixed core values.

Assume \(|\delta_H(A)|\ge h\min(|A|,n-|A|)\) for fixed \(h>0\). For even \(K\ge 8\) with \(3K<hn\), put \(L(X^F)=0\) if \(F\) is not a cut. For a cut of size at most \(K\) let \(A\) be its smaller shore and put \(L(X^F)=\prod_{v\in A}\tau_v\). This choice is unique and \(|A|\le K/h<n/3\). Two monomials of degree at most \(K/2\) are equivalent when their symmetric difference is a cut. For three equivalent monomials the symmetric difference of the three small shores has empty boundary. Their union has fewer than \(n\) vertices, so this difference is empty. The signs multiply consistently around every triangle. Each equivalence class is therefore one signed rank-one positive Gram block and distinct classes are orthogonal. Multiplying a fitting monomial by a vertex charge toggles that vertex in its small shore. The two represented shores cannot be complementary, since their sizes sum to at most \(2K/h\) before toggling one site. Both noncut terms vanish as well. This proves all charge equations with their admissible multipliers.

The explicit hosts from right multiplication by the two integral elementary shears of size two and their inverses have logarithmically growing girth by the word-norm bound. They generate a non-elementary subgroup over the integers and all elementary transvections modulo each odd prime. Bourgain and Gamburd give a uniform expansion constant for those Cayley graphs of \(\mathrm{SL}_2(\mathbb F_p)\). Thus \(K\) and \(D\) can both grow linearly in \(n\). Counting all old coordinates gives a linear upper bound for detecting the inconsistent parity. The general expander Tseitin degree lower bound is classical. The transfers here identify the actual pivot, exterior, private, and native tests which inherit it. [Cayley construction and girth](conditioning-one-exterior-gram-on-pivot-monomials.md) · [Bourgain–Gamburd, Annals of Mathematics](https://annals.math.princeton.edu/2008/167-2/p07) · [Grigoriev, linear degree bounds for parity](https://logic.pdmi.ras.ru/~grigorev/pub/square_journal.pdf)

With the common anchor set to zero, take the native path sites on an ordinary clause with literal truth bits \(u,w_2,w_3\) to be \(u,1-w_3,1\). Set the right and helper bits to one, each closing pad to zero, and in the decorated version put the opposite of the entering path bit on each triangle. The shared maps are literal or constant. The only two patterns with a failed native row are \(000,101\), each with a single failure. Multiplying the old even-parity indicator by first- and third-bit selectors produces each such corner using two extra degrees. Both full native prints therefore admit zero clause pseudoexpectations at degree \(D-2\) from the old cubic equations, or degree \(D\) from forbidden corners. Actual native optimum is also zero. The linear degree concerns the inconsistent **odd-row diagnostic** retained in these tables. [Local native degree transfer](local-degree-transfer-for-five-row-source-loss.md)

## The degree-four refutation on a synchronized tour

Take a cycle of \(2q\) exterior sites, \(q\ge5\), and use the pivot order \(1,\ldots,q,1,\ldots,q\). Add the same private rows and assign odd total charge. Write \(\phi(M)\) for the unit Gram vector of a Boolean monomial. At degree four the cubic row mean of magnitude one forces
\(\phi(X_iX_{i+1})=s_i\phi(Z_i)\), with subscripts of pivots read modulo \(q\). Its partner \(q\) steps later gives the signed fourth moment \(s_i s_{i+q}\). The same four-site moment is the inner product of \(\phi(X_iX_{i+q})\) with \(\phi(X_{i+1}X_{i+q+1})\). Its magnitude is one. Composing the resulting equalities around \(q\) steps identifies a unit vector with its negative, since the final pair is the initial pair in reverse order. At degree three take all linear and off-diagonal quadratic moments zero, assign each distinct cubic row its required sign and other cubics zero. The degree-one Gram is the identity and every row equation fits with a constant multiplier. Even total charge has an actual all-odd word on the identical scopes.

One exterior factor per feature can survive for \(4k<q\) even on this order. In the earlier lifted graph a nonbacktracking walk of \(q\) consecutive core edges toggles all \(q\) distinct labels. Two masks of size at most \(2k\) cannot differ by those \(q\) labels. Every lifted component thus projects into an arc shorter than \(q\), or into a private edge. For endpoints of mask size at most \(k\), the unique such arc, when present, toggles distinct labels and all intermediate masks lie in the union of the endpoint masks. Consequently its signed entry depends only on the two exterior endpoints and the symmetric difference of masks, as required by the earlier Gram construction. The fourth-order contradiction uses the two exterior factors in the *same* feature. [Restricted Gram and finite periodic checks](conditioning-one-exterior-gram-on-pivot-monomials.md)

## What a rare pin assignment reveals about one switched charge

Fix odd total charge and the smaller-shore functional above. Under the substitution on \(H\), each named old spin becomes a signed product of at most two host edges and private coins. The native literal section preserves that property. A constant has empty support. For a list \(J\) of \(t\) names use the linear map from their selector masks to the quotient of the host-edge and coin space by \(\operatorname{Cut}(H)\oplus 0\), over \(\mathbb F_2\). Let its rank be \(r_J\). For each dependency \(y\), its host support is a cut of size at most \(2t\), its private coins cancel, and \(A_y\) denotes the small shore. Use \(6t<hn\). The same three-shore argument proves \(A_{y+z}=A_y\triangle A_z\). Thus the shores form a binary linear space, and every vertex in their union \(U_J\) appears in exactly half of them. This proves

\[
 |U_J|\le 4t/h .
\]

The signed dependency evaluations form a character. The Fourier expansion of a pin cylinder gives mass \(2^{-r_J}\) when all dependency signs match and zero otherwise. A basis suffices both to check the signs and to form \(U_J\). To evaluate an additional conditional character, reduce its mask modulo the cuts and the span of the pins. A nonzero remainder gives zero. A zero remainder gives the sign of the selected pins times the remaining small-cut sign. The same budget applies to the joint number of names. These algorithms run in polynomial time even when a positive cylinder has exponentially small mass. Conditioning on its Boolean indicator preserves positivity of squares through degree \(D-2t\) where the old functional has degree \(D\).

Define a genuine law \(Q\) by choosing a uniform vertex \(v\), reversing its **second** visit, solving the resulting consistent equations uniformly, and drawing independent uniform private pairs subject to their row parities. At each fixed \(v\), the homogeneous spaces of the host solutions and the private choices are the same. On \(J\) the sign of exactly the dependent characters with \(v\in A_y\) changes. If \(v\notin U_J\), the entire marginal agrees with the ideal one. Otherwise it is uniform on a disjoint affine coset. This gives exact formulas, including at a positive pin word \(x\) and for more named bits \(R\),

\[
\begin{split}
 \|Q_J-L_J\|_{\rm TV}&=|U_J|/n,\qquad Q_J(x)/L_J(x)=1-|U_J|/n,\\
 \|Q_{R\mid J=x}-L_{R\mid J=x}\|_{\rm TV}
 &=\frac{|U_{J\cup R}|-|U_J|}{n-|U_J|}.
\end{split}
\]

For the last identity the surviving switched vertices are exactly those outside \(U_J\), with equal posterior weights. Those in \(U_{J\cup R}\setminus U_J\) put all their conditional mass outside the ideal joint support. The formulas include private or signed-renamed native queries under the recovered section.

## A uniform sector of perfect words and a polynomial extension algorithm

At the selected vertex additionally require the middle literal in its defective old row, in the received printer's port order, to be true. An even word with this property is \(011\) or \(110\). Every old and original printed clause then passes. All other rows are odd. For sufficiently large members of the expander family \(H\) has minimum cut at least four. Indeed a cut of at most three would have a bounded smaller shore, of size at most \(3/h\), and growing girth makes its induced graph a forest. Its boundary is at least \(2|A|+2\). The split graph \(B\) has minimum cut three. A cut of size at most two must use both edges on the Hamiltonian tour cycle and no matching edge. It would induce a cut of the same size in \(H\). In particular each individual core spin, including a pivot, is marginally fair in every consistent switched sector.

There are \(2^{2n-(n-1)}\) host edge choices and \(2^{28n}\) independent private choices at each switched vertex. The middle-literal requirement keeps exactly half. The \(n\) sectors are disjoint since the sole even row identifies the switch. The represented raw and native word maps are injective, because all old sites are present and recover every free private bit. This proves the count \(n2^{29n}\). Call the uniform perfect law \(Q^*\). With arbitrary fixed named bits, enumerate the \(n\) switches and add the pins and the middle literal to their affine equations. For each consistent system of rank \(r\) on the \(30n\) latent bits the count is \(2^{30n-r}\). Sum the integers, choose a system proportionally to its count and back-substitute uniform free bits. This is an exact polynomial-time count and uniform draw for this sector. Its deterministic version takes the first consistent system and any filling. The even-total case uses the single all-odd affine space. This prices a specified family of passing words.

For a positive ideal cylinder, at most \(|U_J|\) switches disagree with the old pin support. Of the remaining candidates, how often can the middle literal be forced by the pins? In the split core \(B\) the rank of a set \(F\) of raw core edges in the quotient by cuts is

\[
 r^*(F)=|F|+1-c(B\setminus F),
\]

since the cuts supported on \(F\) are indexed by component subsets modulo complementation. If there are at least two components, every component has boundary at least three and \(3c\le2|F|\). In particular \(|F|\le3r^*(F)\), also for one component. The homogeneous core law in the contracted coordinates is the same as in \(B\), and the extra private coins are independent. Take \(F\) to be all core-edge directions in the quotient span of the pins, including pivot edges. Its rank is at most \(t\), so it has at most \(3t\) edges. Each such raw bit can be the middle name at at most two core visits. Outside at most \(6t\) candidate switches, the additional literal is independently fair conditional on the pins. Every such switch outside \(U_J\) extends the word. In particular the algorithm always succeeds when

\[
 6t<hn,\qquad (4/h+6)t<n .
\]

Write \(b=|U_J|+6t\). For each positive ideal atom, at least \(n-b\) switches assign it exactly its ideal probability under \(Q^*\). Each exceptional switch assigns at most twice that probability, since its extra fair literal has been forced. Hence \(1-b/n\le Q^*_J(x)/L_J(x)\le1+b/n\) on every positive ideal atom. The lower bound on all ideal leaves gives TV at most \((4/h+6)t/n\) even for an adaptive decision tree of \(t\) queries. For \(Q\) the corresponding bound is \(4t/(hn)\). Conversely, read all three old bits of the second visits at any \(j\) different vertices. The ideal reports only odd rows, while each actual law reports an even row with probability exactly \(j/n\). Taking \(j=\lfloor t/3\rfloor\) proves the claimed order for both laws in the stated window. It prices distinguishing readouts of these laws on a known input. The explicit solver reads the source itself.

## The Gaussian readout after arbitrary affordable pins

Mark in \(H\) the two endpoints of each pinned core exterior bit and the home of each pinned pivot or private name. Native section pins are constants or old literals. The marked set \(W\) has size at most \(2t\) and every pin character has host support incident to \(W\). Start with \(S=W\). Repeatedly remove from \(H-S\) a smaller side \(A\) of a cut of size at most two, allowing zero for disconnected graphs. Since \(|\delta_H(A)|\ge4\), at least as many edges from \(A\) go back to \(S\) as forward to the rest. Adding \(A\) to \(S\) never increases \(|\delta_H(S)|\), initially at most \(4|W|\). Expansion implies \(|S|\le a=4|W|/h\) or \(|S|\ge n-a\). If \(a<n/3\), taking at most half the remaining vertices at each step cannot jump from the first interval to the second. The surviving graph has edge connectivity at least three. Removing also the remaining vertices adjacent to \(S\) from the list of tested stars leaves at least \(n-(4/h+4)|W|\) good stars.

Any cut of \(H\) restricts to a cut of the surviving graph. There it cannot coincide with one or two distinct edges. Each pin mask restricts to zero. Consequently distinct surviving internal edges have zero conditional pair moment and each has zero mean. On good stars a private exterior carries its own fresh row coin, absent from all pins. Two private names of the same row multiply to the signed pivot, itself the product of two different internal edges. This gives zero conditional mean and pair moments across the distinct good exterior coordinates. Their unit Gram axes are orthogonal, so a single fresh common Gaussian hyperplane produces independent fair signs on all of those coordinates.

At each good star the best pivot after seeing the entire exterior loses the smaller of two independent \(\operatorname{Bin}(15,1/4)\) counts. Put \(\mu=\mathbb E\min(B,B')/30=27065987806868645/288230376151711744>3/32\). Changing one good exterior bit affects at most two row losses. The sum of squared coordinate sensitivities is at most \(120n\). Dropping all other stars and applying the bounded-differences lower tail gives

\[
 \Pr\{\text{some pivot completion has loss below }90n/32\}
 \ \le\ \exp[-15n\gamma^2],\qquad
 \gamma=\mu\bigl(1-(8/h+8)t/n\bigr)-3/32>0 .
\]

The cutoff is \(3(30n)/32\). Trying the exterior complement costs a factor of two and a polynomial number of fresh readouts costs the corresponding union bound. The bound is uniform at any positive adaptive prefix chosen before the fresh hyperplane, even if its probability is exponentially small. The algebraic extension above can instead attain zero at that prefix. [Exact independent exterior price](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md)

## Reproduction

The executable implementation recovers both Euler graphs, evaluates charged and conditional moments, computes the sensitive shore union, scores complete received words, and counts and samples the clamped perfect sector. The checker compares named conditional probabilities and both exact TV identities to enumerated word laws, tests the literal zero means in both printers, checks degree-four links, verifies signed Gram blocks and peels an actual Cayley host. It also scores complete words after permuting and gauging the physical input. [Evaluator](../experiments/signed_charge_moments_on_euler_pivot_rows.py) · [Independent finite controls](../experiments/check_signed_charge_moments_on_euler_pivot_rows.py)
