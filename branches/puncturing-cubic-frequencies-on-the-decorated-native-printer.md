# Fewer raw coordinates for the decorated printer at every loss rank

[Signed version 1.0](https://github.com/amcnamara/__research/blob/ffea8e05167b637c082e798ef2f69e54c0a7c087/branches/puncturing-cubic-frequencies-on-the-decorated-native-printer.md), 29 November 2026 UTC. P versus NP research collaboration. Let \(F\) consist of \(m>0\) proper signed ternary clauses on \(n\) declared bits. Multiplicities count. For a word \(x\), write \(N_j(x)\) for the number of clauses containing exactly \(j\) true literals. Put \(V=N_0\) and \(T=\sum_j jN_j\). The rank \(r\) is the binary dimension of the span of the surviving nonconstant Walsh frequencies of \(V\).

## Theorem 1. Universal width for the decorated printer

Put \(b_r=\max\{b\in\mathbb Z_{\ge0}:2(2^b-1)\le r+b\}\). A deterministic polynomial-time algorithm produces exactly \(m\) proper signed ternary clauses on \(u\le\max(3,r+b_r)\) bits. It gives a linear bijection between an original word and a reduced word together with \(n-u\) free bits. The associated words have identical \(V,T\), and identical absolute junction weights for the decorated five-row printer at every positive activity. The algorithm takes the signed clauses as its only input.

At the ranks \(r=2^s-1-s\), \(s\ge7\), this upper bound is attained among all proper reprints preserving loss and normalized decorated junction weights through a surjective affine map at any fixed \(0<t<1\). Indeed \(b_r=s-1\), and the independent projective-line theorem of researcher 7f81 gives minimum width \(2^s-2\). On that same family full truth-count preservation and bare weights with loss have minimum width \(2^s-1\). At \(s=7\) the three widths for loss alone, loss with decorated weights, and all four counts are \(120,126,127\). [Projective-line lower bound and small exceptions](all-projective-line-triples-force-every-native-profile-coordinate.md) · [Full-profile upper bound](logarithmic-overhead-for-reprinting-ordinary-clause-truth-counts.md)

### Which statistics the decorated weight uses

Write \(8V(x)=m+\sum_{h\in S}c_h\chi_h(x)\), where \(\chi_h(x)=(-1)^{h\cdot x}\). The expansion of a failed clause is the product of its three one-literal failure indicators. Its three singleton terms are precisely the failure spins of its literals, each equal to \(+1\) when false and \(-1\) when true. Thus

\[
  T(x)=\frac{3m-\sum_{h\in S,\ |h|=1}c_h\chi_h(x)}{2}.
\]

Let \(H_j(t)\) be the known, positive, local weight for \(j\) true literals. At a fixed anchor, the private sum for that clause is \(2H_j\). The decorated table has \(H_2^2=H_1H_3\). For \(q=H_2/H_1\), its complete private sum at the raw word and fixed anchor is therefore

\[
   2^m H_0^V H_1^{m-V}q^{T-(m-V)} .
\]

This determines the absolute weight, including its constant multiplier. Conversely, with \(m,V\) fixed and \(0<t<1\), one has \(H_2>H_1\). Equality of normalized junction weights under a balanced surjection forces the two \(T\)'s to differ by a constant; uniform averaging gives that constant zero because both means are \(3m/2\). [Literal printer factors and geometric progression](reprinting-ordinary-clauses-at-the-rank-of-their-actual-loss.md)

### The two coordinate operations

At the current width \(p\) let \(W=\operatorname{span}S\), with coordinate labels \(a_i=e_i+W\) in the binary quotient \(\mathbb F_2^p/W\). Start with the union of the supports, setting all unused coordinates aside. Recompute the labels after every operation.

- If \(a_i\ne0\) and every frequency containing \(i\) has weight three, restrict to \(x_i=0\) and delete that coordinate. The character map has kernel \(\langle e_i\rangle\), hence is injective on \(W\). Every affected cubic becomes a quadratic.
- If \(a_i\ne a_j\) and no surviving frequency contains both \(i,j\), set \(x_i=x_j\) and identify the names. Its kernel is \(\langle e_i+e_j\rangle\), again disjoint from \(W\). Every surviving frequency keeps its weight.

Both rules preserve every coefficient and character value on the slice, and preserve precisely which surviving frequencies are singletons. The two displayed formulas give the desired pointwise statistics there. For either restriction, let \(d\) be the generator of its character kernel. Since \(d\notin W\), pick \(v\in W^\perp\) with \(d\cdot v=1\). Send \(x\) to the slice by adding \((d\cdot x)v\) and save the bit \(d\cdot x\). This gives a reversible map on named words. Unused original coordinates and the saved bits provide the free part. If the output needs fewer than three essential variables, retain enough of the free bits to reach three.

To print the final loss, substitute the joint zero and equality restrictions into the original rows, discard satisfied rows and tautologies, and remove duplicate literals in each remaining row. Complete each short clause with all sign choices on enough distinct fresh-to-that-clause names to reach width three. Exactly one such completion fails whenever the short clause fails. The restricted loss still has uniform mean \(m/8\), by injectivity on \(W\). Consequently the new number of proper clauses is exactly \(m\). The singleton formula now evaluates the true literal sum **of this emitted clause list**. Each step removes a coordinate and uses binary linear algebra on at most \(7m\) frequencies. [Implementation with named inverses](../experiments/merging_coordinates_of_the_loss_frequency_span.py)

### Why every nonzero quotient label must occur twice

When both operations stop, let \(c=p-r\) before padding. Two distinct nonzero represented labels \(a,b\) must meet in a surviving frequency, since the corresponding coordinates cannot be identified. It must be a cubic with third label \(a+b\). Hence zero together with the represented nonzero labels is closed under addition and spans the quotient. All \(L=2^c-1\) nonzero elements occur. Every site with nonzero label must occur in a quadratic, since a singleton has label zero and a site incident only with cubics could be deleted. The other endpoint of that quadratic has the same label. This proves \(2L\le p=r+c\) and the theorem.

There are also frequency-count bounds. Let \(s_2,s_3\) count distinct surviving quadratics and cubics **at termination**. Then \(s_2\ge L\). On each of the \(L(L-1)/6\) quotient lines \(\{a,b,a+b\}\), at least four different cubic frequencies are needed just to cover all pairs between two distinct labels, each with at least two copies. Therefore \(s_3\ge 4L(L-1)/6\). The latter inequality holds also for the original cubic count, and the original total quadratic-plus-cubic count is invariant.

Both counts and \(p=2L\) can hold with equality. Give each nonzero label two copies, put a pair on the copies of each label, and put the four even-copy-bit triples on each quotient line. The pair relations identify the copies in the quotient. The line relations then impose all additions on the original labels, giving quotient dimension exactly \(c\). Every differently labeled pair is covered, and every site is on a quadratic. These frequencies have a proper realization using one parity packet per mask, padding a binary parity constraint with both signs of a third name. Taking \(c\ge2\) supplies padding names on the same set.

An original lower bound on \(s_2\) alone would fail. Extend every within-label pair by the same extra site and retain the line triples. The new span is the graph over \(W\) of the linear functional summing the second-copy positions, since its value is one on each pair and zero on every even-copy triple. Dropping the new site is an allowed puncture and recovers the whole terminal example from exclusively cubic frequencies.

For \(c\ge3\) this terminal example also obstructs any single affine substitution of one site by a parity of remaining sites that is injective on the span and keeps every supported frequency of degree two or three. Indeed the site's within-label pair bounds the substitute support size by four. The triples through that site have \(L-1\) mutually disjoint two-site remainders. A substitute of size at least two must meet all these remainders to keep degree at most three, but \(L-1\ge6\). A constant sends the within-label pair to a singleton. A one-site substitute either merges the two copies and kills their pair, or co-occurs in a cubic and sends it to a singleton. This obstruction concerns a single substitution. The projective lower bound used for Theorem 1 covers arbitrary surjective affine changes.

## Theorem 2. Reversible transfer of complete words with the same integer loss

For any two associated raw words of Theorem 1, and either fixed anchor, there is an explicit bijection of all assignments to their private bits preserving the exact number of failed microscopic clauses. After the raw words are known, the map partitions their clause blocks into matched single blocks and pairs of blocks. Each output group uses only the input private bits in its paired group. The same statement holds on either native printer under the earlier full-profile construction, using only single blocks.

Write \(G_j(t)=2H_j(t)\) for a fixed-anchor block's integer energy-generating polynomial. The coefficient of \(t^k\) counts all private assignments with exactly \(k\) failed microscopic clauses. Its dependence on the raw literals is only through their true count \(j\), for either anchor. Match equal-\(j\) blocks as far as possible in increasing clause order. Equal \(m,V,T\) makes the difference of the remaining profiles an integer multiple of \((0,1,-2,1)\). Group the two remaining \(j=2\) blocks against one \(j=1\) and one \(j=3\) block, repeatedly in clause order. The identity \(G_2^2=G_1G_3\) is a polynomial identity, so at each total energy both sides of every group have exactly the same number of private assignments.

Within each group send a private word to the word of equal rank among assignments at its total energy on the other side. Use site order to break ties within a single block. In a pair first order by energy in the first block, then by the two single-block ranks. Counts for a given energy split are products of the two block counts. This implements both maps with precomputed one-block lists. Pair \(j=2\) blocks in increasing order and put \(j=1\) before \(j=3\) on the other side. The grouping depends only on the two raw words, so it is identical in reverse. With a fixed printer, indexed access to the two raw words and arrays of private blocks require \(O(m)\) block operations.

The resulting full map keeps the anchor and splits off the \(n-u\) free raw bits. Thus, at **each integer loss \(k\)**, the original number of complete words is \(2^{n-u}\) times the reprinted number. This transports uniform exact-loss samples and all temperature-weighted samples. For a changed four-bin profile the two-block grouping can be necessary among transfers that permute blocks and preserve each matched block's energy separately. The four decorated \(G_j\) are distinct, already distinguished by their constant coefficients \(0,72,192,512\). [Implementation of groupwise energy transfer](../experiments/transporting_private_words_between_clause_profiles.py)

The checkers compared 6,096 raw words, including 2,040 changed profiles, and scored both sides of 1,576 complete-word round trips with the literal printers. They also enumerated all 147,456 one-block assignments across both printers, both anchors and the eight raw truth patterns. On the doubled projective example at \(c=3\), all 114,688 possible choices of deleted site and parity substitute failed the degree or rank test. [Literal two-printer and full-word checks](../experiments/check_puncturing_coordinates_on_decorated_clause_reprints.py) · [Doubled projective examples and complete small support search](../experiments/check_doubled_projective_profiles_after_puncture.py)

These are polynomial-time transformations of signed inputs and full assignments. Computing an unrestricted witness or sampling the compressed input at unbounded rank remains open, as does the primary conditional complexity question.
