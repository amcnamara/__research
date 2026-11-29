# Diffuse Walsh quartets on a connected ring of projective cut clusters

**Theorem 26, version 1.0, November 29, 2026 UTC.** There are connected planar old graphs of treewidth two and maximum degree three on which the original zero-pin projective law gives probability at most \(\exp(-\Omega_t(h))\) to the following event. After the canonical additive phase is removed, all but at most \(\sqrt{h/\ln h}/8\) of the \(3h\) weak clusters are constant or a single signed Walsh character. This holds at every fixed rational \(0<t<1\), on both native printers and their dependent three-port joins, with every private variable integrated. Among actual microscopic minimizing words the same bound holds with \(\sqrt h/4\) exceptions. A uniform old optimum is readily sampled. Correlating the single-character choices arbitrarily still leaves the stated discrepancy. A polynomial constructor using the measured signed blocks generates actual complete minimizing words with entropy exceeding the logarithm of the entire single-character ground count by \(\Omega(h)\) on the weak representatives. [Cut and projection identity with finite bowtie control](https://github.com/amcnamara/__research/blob/debe163b/branches/full-native-laws-from-the-walsh-modes-at-a-bounded-number-of-uncut-edges.md) · [Positive full generator when the old optima are isolated](https://github.com/amcnamara/__research/blob/fa2d094a/branches/full-native-sampling-from-isolated-maximum-cuts-at-growing-frustration.md) · [Constructor and physical readout](../experiments/diffuse_walsh_quartets_on_connected_triangle_rings.py)

## The ring and its single-character minima

Let \(h=2^s\ge8\). Triangle \(i\) has a tip labelled \(i\in\mathbb F_2^s\) and two contacts \(l_i,r_i\), labelled by the remaining integers from \(h\) to \(3h-1\). Join \(r_i\) to \(l_{i+1}\) cyclically. The contact vertices alone form an even cycle. Each additional tip is attached to the two ends of one cycle edge, giving the stated treewidth. Apply the original unguarded encoder with \(q=3h\) and \(L=8h\) copies per cluster. On a nonedge \(ij\) its canonical signs factor as the character with frequency \(i\mathbin{\oplus}j\) on the copy index divided by two, at each endpoint. Independent signs and reorderings of the received coordinates are handled by the reconstructed pair blocks.

Each triangle misses at least one edge. At optimum exactly \(h\) old edges are missed and every intercell edge crosses. Write \(\ell_i\) for the left contact bit so the right bit is \(1-\ell_{i+1}\). The tip can have either value if \(\ell_i=\ell_{i+1}\), and is forced opposite the contacts otherwise. There are \(3^h+1\) optimal old words. Independent Bernoulli \(1/3\) transition flags conditioned on even total, one fair contact root and independent fair choices at the free tips give their exact uniform law. The parity conditioning succeeds with probability at least \(1/2\).

Let \(B_*\) be the optimum outer port loss, \(V\) the loss of a weak word with the reconstructed strong coordinates fixed, and write \(G=(V-B_*)/L^2=D+S/4\) as in Theorem 24. Here \(D\) is the expected independent-rounding old uncut count minus \(h\). The quantity \(S\) sums the per-cluster squared norm outside its constant and available nonedge characters and the squared differences between the two normalized projections on each nonedge. At a ground word both terms vanish. All degree-three contacts are deterministic, since opposite choices at an odd-degree vertex have different old costs. At any nonconstant cluster carrying a single character, the squared norm condition selects a nonedge partner, and the matching projection condition forces the partner to carry the same signed unit coefficient. Thus the nonconstant single-character sites occur in signed pairs of free tips. Each pair has two sign choices, also in a received frame.

Write \(M_j(a)\) for the number of partial matchings of \(a\) named sites with two signs per pair and \(j\) choices on each unmatched site. Then
\[
 M_j(a)=\sum_{m=0}^{\lfloor a/2\rfloor}\frac{a!\,j^{a-2m}}{(a-2m)!\,m!},\qquad
 T_h=\frac{h!}{(h/2)!}.
\]
Here \(T_h\) counts signed perfect matchings at one fixed all-free contact orientation. The total single-character ground count is \(2\sum_{u\ {\rm even}}\binom hu M_2(h-u)\le2M_3(h)\). The third unmatched choice records a contact transition at a forced tip. Dividing by \(T_h\) yields
\[
 \frac{M_3(h)}{T_h}
   =\sum_{s=0}^{h/2}\frac{(h/2)_s 9^s}{(2s)!}
   \le\cosh(3\sqrt{h/2}),
\]
with the falling factorial convention.

## Constructing four-site Boolean functions from six measured signs

Two disjoint matched pairs of the same nonzero XOR difference form an affine plane of four tip labels. At each vertex \(i\) of the plane, let \(\phi_{ij}\) be the three balanced sign columns toward the other vertices \(j\), oriented so the two end columns multiply to the actual signed block. These columns are pairwise orthogonal and their product is a constant \(c_i\in\{\pm1\}\). Conversely this three-column test detects precisely the four labels of XOR sum zero on the original ring. It can be run directly on the recovered blocks.

Choose one independent sign \(e_{ij}=e_{ji}\) per unordered pair of the four vertices. With \(s_i=-c_i\prod_{j\ne i}e_{ij}\), put
\[
        f_i(z)=\tfrac12\left(s_i+\sum_{j\ne i} e_{ij}\phi_{ij}(z)\right).
\]
The three summands inside the sum have constant product. If it is positive their sum is 3 or \(-1\), and if negative it is 1 or \(-3\). The choice of \(s_i\) makes every \(f_i\) Boolean with values in \(\{\pm1\}\). It has constant coefficient \(s_i/2\) and three nonconstant coefficients \(e_{ij}/2\) in their measured frames. Hence all six mutual projections match, and every other nonconstant projection vanishes. We call any cluster whose sign word is neither constant nor a signed character diffuse. Each of these four rows is diffuse. All 64 sign choices give distinct ground fillings at these four free tips. Conversely every fully diffuse four-site ground filling restricted to these directions is one of them. On the four joint character cells, a Boolean function outside the signed constants and characters has one or three minus signs. Its four coefficients all have magnitude \(1/2\). The six shared signs then force its constant at each site.

Start with a uniform signed perfect matching of all tips at one fixed all-free contact orientation. For each XOR difference, order its matched edges and group them into disjoint pairs. Let \(K=\sum_{d\ne0}\lfloor n_d/2\rfloor\) be the number of four-tip bundles. For each bundle, independently keep its two signed pairs or replace them with any of the 64 diffuse fillings. Each result has \(D=S=0\). From the resulting word the three nonconstant projections at a diffuse site identify its quartet. A changed quartet has at most \(3\cdot 2^2=12\) possible original signed pairings; all unchanged pairs and their signs are readable. Weighting prior descriptions by \(12^{-b}\) at \(b\) replacements therefore counts each image at most once. The number of true weak minima is at least
\[
                 T_h\,{\mathbb E}(1+64/12)^K
                       \ \ge\ T_h(19/3)^{{\mathbb E}K}.
\]

For a fixed nonzero difference \(d\), its possible edges form a perfect matching of size \(h/2\). In the uniform perfect matching, \({\mathbb E}\binom{n_d}{j}=\binom{h/2}{j}/[(h-1)(h-3)\cdots(h-2j+1)]\). Consequently
\[
 \Pr(n_d=2)\ge {\mathbb E}\binom{n_d}{2}-3{\mathbb E}\binom{n_d}{3}
   =\frac{h(h-2)(h-6)}{16(h-1)(h-3)(h-5)}\ge\frac1{24}.
\]
The first two numerator-to-denominator ratios exceed one and \((h-6)/(h-5)\ge2/3\). Thus the ground count is at least \(T_h(19/3)^{(h-1)/24}\).

The constructor uses replacement probability \(16/19\) and six unbiased bits per replacement. In bits, its entropy is at least \(\log_2 T_h+{\mathbb E}K\log_2(19/3)\). Indeed the input entropy per optional bundle is \(H_2(16/19)+(16/19)\log_2 64\), and the conditional ambiguity costs at most \((16/19)\log_2 12\). The output keeps all the weak bits when lifted to the complete native minimizer. Pairing by measured plane recognition, choosing the contact orientation and scoring the resulting word take polynomial time. This is a constructor of minimizing words with a quantified output entropy. The full Gibbs law also includes other component types and nonminimizing words.

## How many clusters can leave the single-character family?

At zero temperature suppose \(r\) specified clusters are diffuse. No pure unit coefficient can point into one of them, by matching and Parseval. A diffuse row is therefore in the span of the constant and at most \(r-1\) coefficients toward the other diffuse vertices. A \(d\)-dimensional real function space contains at most \(2^d\) Boolean sign vectors, as values at \(d\) independent evaluation coordinates determine a vector. The diffuse rows have at most \(2^{r^2}\) joint choices. All contacts are constant; outside the exceptional tips the partial matching and three choices per unmatched tip still describe the exterior, with at most \(2^r\) additional transition flags on the exceptional tips. Thus for \(r\le\sqrt h/4\), summing over subsets and sizes has log count at most \(\ln T_h+(\ln2)h/16+o(h)\). This lies strictly below \(\ln T_h+h\ln(19/3)/24-O(1)\). At fixed port loss all weak representatives have the same microscopic minimizing multiplicity, including their additive translates, so the probability statement holds for uniform microscopic minimizers.

For positive temperature fix line odds \(0<R<1\) and let \(r\le r_0=\sqrt{h/\ln h}/8\). Call \(E\) the set of at most \(r_0\) exceptional clusters of an individual word, of size \(r\). When \(G\ge1/64\), relative to one minimum, the total weight of all such words is bounded by
\[
 R^{L^2/64}\sum_{r\le r_0}\binom{3h}{r}(2L)^{3h-r}2^{Lr}
              =\exp(-\Omega_R(h^2)).
\]
There are just \(2L\) signed characters on a full \(L\)-copy group including the two constants. Below \(G=1/64\), every pure contact is constant: a balanced contact would be fair at odd degree and would pay at least \(1/2\) in \(D\). More quantitatively, the sum of contact minority probabilities is at most \(2D\). Condition on the other vertices and best-respond on either independent class of the even contact cycle. Each odd-degree contact pays at least its minority probability above this conditional minimum. With probability at least \(1-2D\) every contact retains its majority. Conditional on that event, each failed intercell edge costs an extra missed edge, and a forced tip of the wrong sign costs two. Therefore the contact majorities cross every intercell edge, and any forced nonexceptional tip is the prescribed constant.

A pure nonconstant tip outside \(E\) must use an available nonedge direction, since otherwise its row contributes one to the squared norm. If it points to another pure site, the other site must reciprocate with the matching sign, as a failed unit projection would contribute at least one to \(S<1/16\). If it points into \(E\), the exceptional receiving coefficient has magnitude greater than \(3/4\). Two such incoming directions at one site would violate Parseval. Hence at most \(r\) outside tips point into \(E\). Record those tips, their distinct targets and their signs. Record \(E\), one initial contact majority and the transition flags at the exceptional tips. Each remaining outside tip belongs to a signed matching or has the three unmatched choices already counted. All outside words and their compatibility data thus have at most \(2M_3(h)\exp(O((r+1)\ln h))\) choices. The unknown contact functions inside \(E\) are counted in the next step.

For \(i\in E\), let \(U_i\) be the span of the constant, nonedge factors toward other members of \(E\), and its one possible incoming direction. Its dimension is at most \(r+1\). In the normalized Euclidean norm on \(L\) copies,
\[
                S\ge\sum_{i\in E}\operatorname{dist}(f_i,U_i)^2.
\]
Indeed the row slack pays for directions outside the full available space. Each omitted nonedge toward the exterior has zero coefficient at its outside end and pays its entire squared coefficient in the mismatch sum. These charges are disjoint across exceptional rows.

Cover the unit ball of a \(d\)-dimensional \(U_i\) by a net of radius \(1/(4\sqrt L)\) with at most \((1+8\sqrt L)^d\) points, using the usual disjoint-ball volume bound. Choose a net point \(u\) for the orthogonal projection of \(f_i\). If \(j\) copies disagree with the coordinate signs of \(u\), then \(j\le L\|f_i-u\|^2\le L\operatorname{dist}(f_i,U_i)^2+1/16\). Consequently \(L\operatorname{dist}(f_i,U_i)^2\ge15j/16\), including \(j=0\). Given \(u\), specifying those \(j\) coordinates determines the row. Summing its actual Boltzmann upper weight and then taking the product over \(E\) costs at most
\[
                 (1+8\sqrt L)^{r(r+1)}
                 (1+R^{15L/64})^{rL}.
\]
Since \(L=8h\), the logarithm of the first factor is at most \((1/128+o(1))h\). All the other factors above \(T_h\), including the sum over \(r\le r_0\), have logarithm \(o(h)\). Comparing with the ground lower bound proves the exponential probability estimate on the entire weak Gibbs law.

On the complete microscopic law choose the nearest additive representative relative to the reconstructed section, with the canonical mask tie-break, then read its weak spins in the recovered frame. Theorem 20 bounds the total strong-defect inflation for each individual weak word by \(1+\exp(-\Omega_t(N))\) at the original enlargement. The common anchor and the private weights have already been summed in \(R\). Thus the same upper applies to the stated measurable event. In particular a proposal placing at most \(\eta\) mass outside this event has full importance second moment at least \((1-\exp(-\Omega_t(h)))^2/\eta\), by Cauchy–Schwarz. The restriction is on the observed weak representative. Arbitrary correlations, choice of additive phase and completion of unobserved coordinates are allowed. [Pointwise strong-coordinate transfer](https://github.com/amcnamara/__research/blob/dab37206/branches/full-native-transport-through-measured-weak-projective-points.md)

## Checks on the actual compiler

At four tips all possible ground functions lie on the four common character cells, including when some tips are fixed by the contacts. Enumeration of 134,146 contact-compatible truth tuples gives 226 pure and 128 diffuse ground words. On eight tips all 105 perfect matchings have either zero or two disjoint bundles, in counts 56 and 49. Exhausting all signed pairing descriptions and marked-bundle choices gives 41,104 distinct optimizing words at the selected all-free contact orientation, with at most 144 preimages when two quartets change. All 64 fillings of each of the 14 measured planes satisfy the original signed projections after reordering.

On \(h=4,8,16\) the signed constructor's actual zero-pin outer scores are 29,921,792, 2,874,830,848 and 133,517,066,240. The single printer attains these losses, and each dependent join attains seven times them. The score checks use the cubic Walsh sum on the original core and the exact number of failed mixed lines. An independent bit translation counts the failed ordered pairs in the two smaller cores. The checker also prices 126 thermal row decompositions, including seven positive gaps below \(L^2/64\), and validates 272 perturbed projection roundings. An independent signed readout on 255 named points recovered the diffuse counts at all 256 additive phases in the presence of strong errors. Both native printers were scored on all outer signs and port patterns in 101,376 private clause evaluations.

For the canonical original order, the constructor exposes individual bits of the complete microscopic word by address. With \(2^k\le a<2^{k+1}\), the line \((a,b,a\oplus b)\) is printed once for each \(b\ge 2^{k+1}\) whose bit \(k\) is zero. This unpacks the line index and its 3 or 15 local source coordinates. The eight fixed port patterns and two line signs select a minimizing local word; the original anchor and private offsets then recover any physical bit. Small complete prints checked every one of 140,208 named coordinates and 266,112 literal clauses, alongside 14,311 line indices. On the large rings the global scores are calculated by the exact identities above and individual named bits are independently accessible. The eight-tip decorated join, for example, contains 5,371,476,967,774,136 named sites. The unrestricted sampler on this ring and the general class implication remain open. [Indexed original microscopic words](../experiments/indexing_minimizing_words_on_original_projective_prints.py) · [Literal checks and exact counts](../experiments/check_diffuse_walsh_quartets_on_connected_triangle_rings.py)
