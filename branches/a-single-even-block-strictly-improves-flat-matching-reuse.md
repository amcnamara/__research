# A single even block strictly improves flat matching reuse

Let \(F\) be a disclosed matching of positive clauses in a signed proper 3-CNF with distinct unsigned scopes. Suppose there are \(q>0\) other clauses. A deterministic polynomial-time algorithm returns an assignment with **strictly fewer than \(q/8\) total failures**, including the clauses of \(F\). This holds for every signing and every optimum. In the exact host embedding with filler extension, it rules out the entire disjoint-reuse mechanism for producing a NO instance at the three-quarters budget. The constructor takes the ordinary clauses and the addresses of the matching. The existence statement also applies to undisclosed decompositions. [Host accounting and affine mean](which-hard-rows-can-be-retained-on-the-untouched-regular-host.md)

## Locating one improving retained triple

Write \(A\) for the assignments with odd parity on every triple of \(F\). Each block is uniform on its four odd patterns and all unmatched sites are independent fair bits. Any paid triple has three independent fair bits under this law. It uses at most two sites from one matched triple, and any two sites of an odd triple are independent. Thus the exact total mean is \(q/8\). Grouping Walsh coefficients modulo the retained parity equations decides whether the actual loss is constant on \(A\). If a nonconstant coefficient survives, pin its favorable sign and round by conditional expectations to get a strict improvement, using the original site names. [Signed quotient algorithm](../experiments/pricing_reused_hard_rows_on_the_untouched_regular_host.py)

Assume henceforth the loss on \(A\) is constant. Then \(q/8\) is an integer. Every paid row contains two sites of one matched block, its *owner*. Indeed a row using three distinct matching blocks or unmatched sites has a nonzero cubic character on precisely those three factors. A different monomial of degree at most three with the same character must use one site in each of these factors. The three singleton characters of an odd triple are distinct. Simplicity makes the original cubic unique. This contradicts flatness.

Fix an owner \(B\) and an arbitrary assignment \(x\) on its exterior, odd on all other matched blocks. For a site \(l\in B\), look at the paid rows on the pair \(B\setminus\{l\}\). Define \(A_l(x)\) to be the sum of the products of their two internal literal signs over those rows whose exterior literal is false. Positive literals have sign \(+1\), negative literals sign \(-1\). For any even pattern \(b\) on \(B\), the exact change from the constant loss is
\[
 V(b,x)-q/8={\bf1}_{b=000}+\frac12\sum_{l\in B} A_l(x)(-1)^{b_l}.      \tag{1}
\]
For the identity, write a paid failure indicator as one eighth of the product of the three factors \(1+s_i(-1)^{w_i}\). On odd \(B\), the product of the two internal spins equals minus the omitted spin. On even \(B\) the change in this identity is twice the omitted spin. The term with the two internal spins therefore changes the paid loss by half their sign product times the omitted spin when the exterior literal is false. All terms of degree zero or one in the spins of \(B\) are accounted for by the constant odd-space loss. An affine function on the three singleton spins is determined by the four odd patterns. The free row adds exactly the first term in (1).

If none of the four even patterns improves the loss at this exterior, put \(S=\sum_l A_l(x)\). The zero pattern gives \(S\ge-2\). The three patterns of weight two give \(2A_l(x)\ge S\) for every \(l\), hence \(S\le0\). The change in (1) is integral, so \(S\) is even. For \(S=0\) all \(A_l\) are zero. For \(S=-2\) they are \((-1,-1,0)\) in some order. In particular each \(A_l(x)\) lies in \(\{-1,0\}\).

The all-one word belongs to \(A\) and fails exactly \(q/8>0\) clauses. Take any such all-negative paid row, its owner \(B\) and its omitted site \(l\). Suppose that \(B\) cannot improve at any odd exterior. If \(k\) paid rows use the internal pair \(B\setminus\{l\}\), they have \(k\) distinct exterior sites because the unsigned scopes are simple. Their exterior false indicators are pairwise independent fair bits under the odd product. Consequently
\[
                         \operatorname{Var}(A_l)=k/4.
\]
A variable in \(\{-1,0\}\) has variance at most \(1/4\), forcing \(k=1\). But the selected row has two negative internal literals, so on half the exteriors its sole contribution to \(A_l\) is \(+1\). This is the required contradiction. The argument works for **every** owner of an all-negative paid row.

The proof directly constructs the desired word. Minimize and maximize the single integer linear form \(A_l\) over the odd exterior. Its minimum or maximum lies outside \(\{-1,0\}\). Every unmatched bit can be optimized independently. In each matched block take its unconstrained best bits and, if their parity is even, reverse a bit of least absolute coefficient. At the chosen extremum evaluate the four even patterns in (1) and score the best on the original formula. The loss improves by at least one. This argument allows all three sites of any exterior block, simultaneous interactions in both directions, and arbitrary site occurrence.

## Combining several improvements

On the flat class, suppose each site occurs in at most \(D\) paid clauses. Each owner has at most \(3D/2\) paid rows, since every owned row uses two of its sites. The \(q/8\) failures at all-one therefore supply at least \(q/(12D)\) distinct owners. Make the graph on matched blocks and unmatched single sites, with one adjacency for each charged interaction between an owner and its exterior. Its maximum degree is at most \(3D\). Greedily take candidate owners at pairwise distance at least three. Each choice excludes at most \(1+9D^2\) candidates including itself.

Their closed neighborhoods are disjoint. Install the exterior choices from the previous construction on these neighborhoods and keep every other block odd. Each selected owner can be changed independently, since every interaction touches at most two blocks and no two selected blocks are adjacent. Summing the integer gains in (1) certifies
\[
                      V\le q/8-\left\lceil\frac{q}{12D(1+9D^2)}\right\rceil.
\]
In particular the saving on the flat bounded-occurrence family is a fixed fraction of its paid clauses. The preceding strict theorem for the nonflat class uses only a single surviving coefficient.

## Direct signed controls

Two six-site controls have two positive retained triples. All three sites of each one occur as exterior sites of the other, and the two directed restricted interactions both have nonzero mixed coefficients. Their mixed coefficients cancel on the all-odd space. With eight paid rows the baseline is one and the algorithm constructs a perfect word. With sixteen paid rows the baseline is two, the formula is unsatisfiable, and the algorithm constructs a word with the exact optimum one. Enumeration checks all 64 words on each instance and all sixteen even site gauges with the free clauses restored to positive.

A connected ring joins \(k\) of the positive-optimum units using \(k\) additional disjoint positive blocks. Each link's eight tests lose exactly one when its own block is odd. Each can be simultaneously satisfied on the printed coherent choices at the neighboring units. The full optimum is exactly \(k\) on \(27k\) rows and its constant odd-space loss is \(3k\). At \(k=64\) the constructive search changes 32 blocks and returns a word losing 160 of the 1,728 rows. The displayed global optimizer loses 64. The experiment additionally checks the four even costs, all signed exterior variances on two triples and a singleton, and ordinary nonflat inputs. [Constructor](../experiments/strict_improvement_from_one_even_matching_block.py) · [Literal checks, signs and attained losses](../experiments/check_strict_improvement_from_one_even_matching_block.py)

Thus an exact-extension hardness embedding on the untouched host would have to use overlapping positive hard clauses at equality. The earlier critical-density obstruction also applies to overlapping embeddings of that particular lift. The complexity at equality on the full untouched host remains open.
