# The exact lookahead radius on a wired NAE chain

Give the uniform opposed-pair sampler the entire printed source and an exact feasibility test. At each native NAE clause it considers each of its three literal pairs. The chosen pair must be opposite in a **single** word satisfying every committed pair equation and every unprocessed native clause within incidence distance \(r\) of the current clause. Choose uniformly among eligible pairs. A completed run returns a solution of its equations. A dead end returns an independent fair raw word. Use the public order below and allow arbitrary fixed switches of the literal signs at individual raw sites.

For every \(k,L\ge1\) there is a connected bounded-occurrence YES family with \(k\) blocks and wire arms of \(L\) links. Its one-attempt completion probability is **exactly**
\[
 s_{k,L}(r)=
 \begin{cases}
 (8/27)^k,&0\le r<4L,\\
 (5/9)^k,&4L\le r<4L+2,\\
 1,& r\ge4L+2.
 \end{cases}                                                        \tag{1}
\]
All distances count incidence edges, with variable and clause nodes alternating. A source with \(L=k\) has quadratic size, and the lower regime includes radii of order its square root. Even a radius of order the source size divided by its squared logarithm can leave superpolynomial full physical importance cost. Here the output must be one of the individual attempted words. A direct repair of the same prefix always returns a passing word once \(L\) exceeds a gap-dependent constant. [Original three-row block](greedy-opposed-pairs-on-a-connected-nae-source.md) · [Clamped physical passing test](completing-raw-words-on-the-full-spin-reduction.md)

## Occurrence leaves and sign switches

Use the logical variables \(v_0,u_1,v_1,\ldots,u_k,v_k\). In block \(i\), write three NAE rows on the ordered logical triple \((v_{i-1},u_i,v_i)\), negating respectively its first, second and third entries. Replace every entry of each row by a fresh occurrence leaf. The \(9k\) leaves are all distinct. Give each logical variable its own hub. Join each leaf to its hub through a private path of \(L\) equality links. On a link from \(a\) to \(b\) print
\[
              \operatorname{NAE}(a,\neg b,w),\qquad
              \operatorname{NAE}(a,\neg b,\neg w)
\]
with a new helper \(w\). Together these rows incur exactly \([a\ne b]\) failures, for either helper. Apply any additional bit switch to all occurrences of each raw site. In the coordinates undoing these switches the links are ordinary equalities. The actual rows publicly specify the required relative parity on each link, even when the two endpoint switches are unknown.

The wire forest has \(W=9kL\) links. The source has \(2k+1+2W\) raw variables, \(3k+2W\) native triples and \(m=6k+4W\) ordinary clauses after expanding each NAE row into two complementary OR clauses. Each triple uses three distinct sites. A hub belongs to at most twelve native rows, and every other site to at most four. The usual incidence graph is connected. Duplicating a clause node into its complementary ordinary pair preserves all distances between distinct native scopes. Print the \(3k\) core rows first in three rounds ordered by block, then the two rows of each wire link consecutively in any fixed arm order. At a perfect word each arm agrees with its logical hub in the switched coordinates. The three tests prohibit precisely the three nonconstant complementary profiles. Thus all hub values must agree along the chain and all helpers are free. There are \(2^{W+1}\) witnesses.

## Which equations the incidence ball enforces

From a core clause the hub of one of its three leaves has distance \(2L+1\). Any other occurrence of that hub is at distance \(4L+1\). Its own core clause is at distance \(4L+2\). The final wire row on the way to that other occurrence is at distance \(4L\). These are minimum distances. Removing all core clause nodes leaves disjoint subdivided stars, one per logical variable, with a pair of rows and a pendant helper at every link. Reaching a different core node requires traversing a star between two leaves. Each pair of link rows has the same distance from a core, since their variable neighborhoods coincide.

* For \(r<4L\), the wire rows in the ball of the current core impose equalities only in its three stars and touch none of the other occurrence leaves. There are no other core clauses in the ball. Previous pair equations use disjoint core leaves. Each candidate can be extended by satisfying its own row, filling its three partial stars, and independently satisfying the earlier pair equations. Every core therefore chooses one of the three pairs with probability \(1/3\), even conditional on all prior choices. In the unique relative witness profile, just the two pairs involving the row's negated logical entry are opposite. Exactly \(2/3\) of the choices preserve a witness, independently for each of the \(3k\) rows.

* At \(r=4L\) or \(4L+1\), exactly the three full stars through the current row have all their wire equalities enforced. No other core row is tested as a future clause. Within the current block this identifies each prior occurrence with its hub, so eligibility is exactly ordinary parity consistency with earlier choices in the block. A different block shares at most one of these three logical variables. Each previously committed equation of that block contains at most one leaf in the three stars. Its other leaves are private to its particular row and unconstrained by the ball. Such equations extend for either value of the one shared hub. For the local ordered triple write \(a,b,c\). At the row negating \(a\), one choice kills the witness, one sets \(a=b\), and one sets \(a=c\). In the first surviving case the row negating \(b\) has two safe choices out of three. In the other case the unsafe pair \(a,c\) is already equal and both eligible choices are safe. On these surviving branches the last row admits only safe choices, since \(a=b\) is already enforced by then or all three are equal. The block survival probability is \((1/3)(2/3)+1/3=5/9\). The block tests use independent coins and the other blocks do not affect eligibility.

* For \(r\ge4L+2\), all three full stars and both other core rows of the current block are available. An earlier row is enforced by its own selected opposed pair and a later one is included as a clause. Hence every eligible pair extends to the unique relative witness profile in that block. It also extends to a global witness on every viable history, since the two orientations differ by simultaneous complementation and the required hub parities agree throughout the chain. Every safe choice has the global witness as a certificate to the full lookahead test. Induction gives survival probability one.

After all core choices, a globally viable prefix always completes the wire stage, at any radius. At a fresh link, fixing either globally correct endpoint orientation allows every first-row pair by choosing the free helper appropriately. Any jointly feasible choices for its two rows imply endpoint equality in switched coordinates. Their local solutions project onto both equal endpoint orientations by complementation, and the helper occurs nowhere else. Thus every eligible second-row choice still admits a global witness. Conversely an unsafe core choice cannot be part of a completed attempt, since opposed pairs for every row certify a witness. This proves (1). All early choices at \(r<4L\) remain jointly consistent at the end of the core rounds, including histories which have lost all witnesses.

## Fair fallback, retries and the actual ordinary loss

For a fair raw word the wire disagreement bits in the switched coordinates are independent and fair. On each star, its hub bit together with the differences on its links is a bijective encoding of the nonhelper wire spins. The helpers do not affect the wire loss. Thus the number of failed ordinary clauses is at least \(\operatorname{Bin}(W,1/2)\). Each failed native row loses exactly one of its two ordinary clauses. For the proper native NO gap \(g\le1/4\) the ordinary gap is \(\gamma=g/2\le1/8\). Write \(A=\{f<\gamma m/2\}\). Since \(W\ge9k\),
\[
 \gamma m/2\le W/4+3k/8\le7W/24,\qquad
 P_{\rm fair}(A)\le\exp(-25W/288).
\]
This bound prices the full diluted threshold. The one-attempt passing probability is \(q=s_{k,L}(r)+(1-s_{k,L}(r))P_{\rm fair}(A)\). For at most \(T\) attempted words including fair fallbacks, any reported choice has \(Q(A)\le Tq\). The physical target for this satisfiable printed source at the original separation constants has \(\pi(A)\ge1-0.55^N\), where \(N=\lceil\sqrt{8k+1+6W}\rceil^2\). Cauchy–Schwarz on the raw event gives, for arbitrary physical completion,
\[
             C(\pi,Q)\ge
        \frac{(1-0.55^N)^2}{T[s_{k,L}(r)+e^{-25W/288}]} .             \tag{2}
\]
This uses a satisfying word for the positive compiler. It does not require these particular sources to be the literal outputs of a fixed PCP transformation. [Physical passing mass](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

For \(r\le4L+1\), (2) grows as \(\exp(\Omega(k))/T\). With \(L=k\) this rules out polynomial moment under every polynomial retry budget for \(r=4k+1\). More sharply, take \(L=2^{\lceil\sqrt{k}\rceil}\). The source size \(m=\Theta(kL)\) has \(k=\Theta((\log m)^2)\), and \(r=4L+1=\Theta(m/(\log m)^2)\). The resulting cost is at least \(\exp(\Omega((\log m)^2))/T\). The successful regime in (1) proves a perfect raw word on this family. Returning only perfect words would itself omit positive physical atoms, so that conclusion is about passing the raw loss test.

## Two constructive controls on the same input

The wire pair with opposite helper literals certifies a signed endpoint equality. Contract these visible relations and gauge their parities by traversal. In the contracted incidence graph all three core rows of a block are within distance two. The preceding common-word test at radius two therefore preserves the two complementary witness orientations and completes with probability one. Lifting the solution along all wires and choosing helpers freely gives a perfect raw word on the original source for every switch.

There is also a polynomial-time repair which keeps **every chosen core equation** and does not require the three rows of a block to be combined. Pick any bits at the hubs and propagate the actual signed equalities to all leaves. Test the selected pair at each core row. If it agrees instead of opposing, flip either of its two leaf bits. Each leaf occurs in just that core row and is incident to just one wire link. Each flip can therefore introduce only one ordinary failure, regardless of all helpers. All chosen equations and all core rows now hold, at total loss at most \(3k\). For \(L>(1-\gamma)/(6\gamma)\) this is strictly below \(\gamma m/2=3\gamma k+18\gamma kL\). Thus the inconsistent choices rule out exact witnesses after the early rounds but leave an explicitly constructible passing word in every prefix. The exponential bound in (2) applies to exact completion with fair dead-end fallback.

Exact literal incidence-ball checks cover 72 choices of radius, length, size and switch and 6,012 eligible continuations. All 72 switched wire continuations and 4,536 prefix repairs match the bounds. Enumerating the 4,096 nonhelper words when \(k=L=1\) gives fair passing probability \(97/2048\) at \(\gamma=1/8\). [Exact checks](../experiments/incidence_lookahead_wired_nae.py)

    python3 -B experiments/incidence_lookahead_wired_nae.py
