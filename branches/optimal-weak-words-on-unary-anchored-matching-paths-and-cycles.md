# Optimal weak SAT words on unary-anchored matching paths and cycles

Take the signed fixed-phase matching print with one or two triples per element, and at least one unary element at every triple. Join the two triples of each binary element by an edge. For a component on `n` triples, the following are **exact compact OR losses with all private bits free**. The regular print and either complete native print attain fifteen times the sum over components. A deterministic algorithm constructs the minimum-loss word from the signed regular clauses alone. [Anonymous inverse](recovering-the-matching-and-a-boolean-word-from-the-fixed-phase-sat-print.md) · [Received-clause algorithm](../experiments/optimal_words_on_unary_anchored_binary_matching_sat.py)

| Binary component | Unrestricted compact optimum | Best old triple selection and its section |
| --- | ---: | ---: |
| Isolated triple | 0 | 0 |
| Path on \(2k+1\) triples | \(k\) | \(k\) |
| Path on \(2k\) triples | \(k\) | \(k+1\) |
| Cycle on \(2k\) triples, including a double edge | \(k\) | \(k\) |
| Cycle on \(2k+1\) triples | \(k+2\) | \(k+2\) |

The last column optimizes over **every** selection, allowing overlapping triples. It also grants a separate choice on every connected component. An even path gives an additive saving of 15 failed regular rows at every size. On every such input the earlier public algorithm already passes the ordinary strict \(3/32\) threshold. Its general loss guarantee is at most one regular row in 475. This improvement determines the exact objective on a tractable source family. [Prior nominal section and passing guarantee](recovering-the-matching-and-a-boolean-word-from-the-fixed-phase-sat-print.md)

## Removing the private minimization

A label at a triple consists of its selected bit \(t\) and level \(c\in\mathbb Z/3\). A unary element costs \(1-t\). The binary price for two labels is zero for opposite roles at the same level, one for equal roles at different levels, and two otherwise. Write \(E\) for the sum of these terms. Giving every triple the same level recovers exactly the earlier nominal section. A clean unary block forces the selected role at one common level on both of its banks. Its three cyclic roots contain a transition from one to zero, which imposes the selected role and that level. In a clean binary block the two roles are opposite at a common level. At one anchored bank at each end, even with every other variable free, the binary block costs at least the indicated price. Any two distinct element blocks incident at a triple share one six-site bank in the three-occurrence construction. In particular, two clean incident blocks prescribe the same full label. [Literal partial-bank lower bounds](the-unrestricted-loss-of-the-four-even-rainbow-triples.md) · [Fixed signed block templates](../experiments/five_use_sat_with_the_received_majority_rainbow_gauge.py)

Fix an arbitrary compact word with loss \(C\). Keep its labels at triples touched by any clean element. At each of the remaining \(U\) triples use the selected role and an independent uniform level. A unary term at a touched triple is bounded by its actual clause loss. At an untouched triple every unary block previously lost at least one and now has label cost zero. A binary block with both ends touched is covered by the partial-bank lower bound. If an end is untouched, the block previously cost at least one. The mean new price is \(4/3\) for either role and every level at its other end. This also holds for two distinct untouched ends by conditioning on the other level. Each untouched triple has at most two binary incidences and at least one unary element. Thus

\[
  \min E\ \le\ \mathbb E E\ \le\ C-U+\tfrac13(2U)= C-U/3.
\]

In particular, every compact minimizer has a clean incident element at every triple once the upper bound below is used. The half-loss cut rounding for purely binary elements had no unary term to pay for this assignment. Lean checks all 49 endpoint states with both independent free levels and the integer charging inequality. [Earlier binary cut rounding](cut-rounding-on-the-received-binary-matching-sat-print.md) · [Lean declarations](../lean/UnaryAnchoredMatchingWeakLoss.lean)

For attainment give both banks at each triple the full six-bit word \(1[a_t=c]\), indexed by ordered unequal pairs \(a\). Use the prior binary slice through as many compatible off-diagonal root orbits as possible. Disable the remaining incompatible orbits, each at exactly one failed signed clause. The unary section already costs exactly \(1-t\). On sheet \(s\), add \(s\) to every level and rotate each chosen slice by the same amount. Every unmodified private bit is true on one sheet. Disabling an orbit only adds true roots and internal guard bits, and every overwritten bank bit also becomes true on a sheet. Using the same section on all five repetition indices therefore satisfies every actual padding clause, including the shifted indices. The fifteen compact copies separately obey the lower bound. The received inverse certifies the local signed coordinates, aligns the sheet levels and restores the physical switches. The pointwise native completion attains the source loss and gives the matching lower bound for arbitrary native private assignments and either anchor. [Binary orbit section](the-unrestricted-loss-of-the-four-even-rainbow-triples.md) · [Numbered native pointwise theorem](lean-pointwise-loss-for-both-five-row-printers.md)

## Computing the minimum

The number of unary incidences at a vertex is three minus its binary degree. Domains of size six on disjoint paths and cycles admit the usual endpoint dynamic program. Here the component formulas also give explicit labels in one traversal after ordering the vertices. Disjoint consecutive pairs give a lower bound of one per pair, charging their mutual edge and one unary per vertex. Two selected vertices pay at least one on that edge, otherwise a unary pays. Alternating roles at one common level attain this bound on even cycles and odd paths, with selected path endpoints.

On a path on \(2k\) vertices use roles \(1,1,0,1,0,1,\ldots,1\). Give the first vertex level one and all other vertices level zero. Exactly \(k-1\) unselected interior vertices and the initial equal-role edge pay one each. For an old nomination to attain \(k\), each paired edge must have opposite roles since equally selected ends would cost two. All unpaired edges must also have opposite roles, and both extra endpoint unaries must be satisfied. An alternating even path has opposite endpoint roles. The old optimum is therefore at least \(k+1\), attained by ordinary alternation.

For a cycle of odd length \(n=2k+1\), let \(a\) be the number of unselected vertices and let \(B,A\) count edges with both ends selected and both ends unselected, respectively. Counting ends gives \(B-A=n-2a\), so the cost is at least \(a+|n-2a|\). Cost at most \(k+1\) requires \(a=k\), a single equally selected edge, and zero cost on every other edge. Removing the single edge leaves a spanning path of opposite-role, equal-level edges. Its endpoints then have equal levels and the closing edge costs two. Alternating at a common level around this cycle with just one equally selected edge attains \(k+2\). Distinct binary elements on the same pair of triples form an even two-cycle. The isolated triple selects itself and satisfies all its unary elements.

## Literal comparison

One connected even path can use three shores of equal size at every length \(n=6j+4\). Color its consecutive edges cyclically by shore, then complete each unused shore at each vertex by a distinct unary element. Each edge color occurs \((n-1)/3\) times. The triple of shore elements at each vertex gives an actual distinct 3DM triple. The checker switches signs, permutes the names, reverses each signed tuple and shuffles the clauses before calling the received algorithm. It separately enumerates all old selections and runs the established public word constructor on exactly those clauses. The full-word check rebuilds every native private site on both layouts. [Signed comparisons, compact caps and independent dynamic programs](../experiments/check_optimal_words_on_unary_anchored_binary_matching_sat.py)

At four triples all 1,983 compact clauses are jointly inconsistent at a cap of one and attain two with no named or private bit pinned. The local checker rules out every satisfied unary block outside the prescribed codes, tests all 12 single-bank pins, and checks 126 complete rotated unary and binary words along with every site used by the sheet padding. Independent dynamic programs enumerate all six labels and all common-level nominations on each of 127 path and cycle lengths through 64.

At ten triples the equal-shore path contains 12 unary and nine binary elements. All 1,024 nominations were evaluated on the received chart. On 117,450 regular rows the optimum is 75, the best nominal word and unchanged public entry both score 90, and the observed-majority word scores 990. Even this last word is below the ordinary strict cutoff of 11,010.9375. All six assembled native words were rescored on the original clauses.

| Received word | Bare, 2,231,550 clauses | Decorated, 2,936,250 clauses |
| --- | ---: | ---: |
| Six-state optimum | 75 | 75 |
| Best old triple selection | 90 | 90 |
| Unchanged public entry | 90 | 90 |

A separate 85,500-row switched list combines an isolated vertex, a doubled edge, a triangle and a two-vertex path. Its optimum is 75, both old constructors give 90, and the observed majority costs 720.

Pinned Lean 4.19 checks `UnaryAnchoredMatchingWeakLoss.fair_level_cost` without axioms and `UnaryAnchoredMatchingWeakLoss.charge_untouched` with `propext` and `Quot.sound`. The SAT checks supply the signed block interface. The unrestricted weak OR optimum for general mixtures with unanchored degree-three vertices or ternary elements remains open.
