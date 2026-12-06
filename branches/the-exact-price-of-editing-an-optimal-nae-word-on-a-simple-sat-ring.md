# The exact price of editing an optimal NAE word on a simple SAT ring

On the connected simple five-use ring of \(k\) cells, let \(d=\lfloor k/16\rfloor+1\). A passing word must fail strictly fewer than \(15k/16\) of its \(15k\) signed OR clauses. Measure the number of changed bits among the \(9k\) named source variables. Each private print permits exact optimal completion at either anchor value, so this distance also prices the named source edits needed to pass either print when private completion is free. [Ring and all NAE ties](all-exact-nae-ties-miss-on-simple-five-use-sat-scopes.md) · [Pointwise private completion](sat-loss-at-five-row-private-junctions.md)

| Choice of exact Boolean NAE optimizer | Exact extremal edit distance to a passing SAT word |
|---|---:|
| Most favorable optimizer, with either orientation | \(d\) |
| Least favorable optimizer, allowing its global complement for free | \(3d\) |
| Least favorable optimizer with its orientation fixed | \(4d\) |

These are attained for every \(k\), including at the integer boundary \(16\mid k\). An input-only procedure finds a favorable optimizer and a word at distance \(d\) on the received, arbitrarily renamed and switched formula. For a supplied individual optimizer a two-state dynamic program returns a closest passing word, with free complement if requested. The signed-majority method already returns a perfect SAT word on this family after one improving sweep. Here the starting point and the distance constraint are the changes under test.

## Local prices and the global lower bounds

In each home retain nine local names. The sixth of its fifteen signed clauses substitutes the following home's first name for its first literal. In the numerical coding below, the lowest of the nine local bits is the home boundary, and bit ten is that following name. Enumerate all \(2^{10}\) settings through the displayed fifteen signed clauses. For the four boundary values the minimum sum of OR failures of a word and its complement is two, with one failure in each orientation. This is exactly its NAE loss. The sixth clause passes at every such minimizer. The failing clauses in the \(k\) homes are therefore disjoint in their named variables. A strict pass requires at least \(d\) of the homes to become perfect, even when an edit can affect clauses in two homes. Every initial minimizer and its complement have distance at least \(d\).

For a local minimizer \(x\) let \(F(x)\) be its distance to a perfect local word when the two boundary bits stay fixed. Let \(L(x)\) minimize the distance on the nine home bits when the following boundary bit can vary for free and the home's own boundary can be edited at unit cost. Every home made perfect uses at least \(L(x)\) of its own disjoint edits. The distribution of the upper price \(F\) is as follows.

| Own, following boundary | \(F=1\) | \(F=2\) | \(F=3\) | \(F=4\) | \(F=5\) |
|---|---:|---:|---:|---:|---:|
| 0,0 | 3 | 5 | 6 | 3 | 0 |
| 0,1 | 6 | 7 | 8 | 1 | 0 |
| 1,0 | 3 | 7 | 6 | 4 | 2 |
| 1,1 | 4 | 5 | 7 | 1 | 0 |

Jointly over all 78 minimizers, \(\min(F(x),F(\bar x))\le3\). Choose the global orientation with at least \(\lceil k/2\rceil\) such cheap homes. Repair \(d\) of them, leaving both boundaries fixed, for an upper of \(3d\). With orientation prescribed, only a \(1,0\) transition can cost five. At most \(\lfloor k/2\rfloor\) transitions of a cyclic binary sequence are \(1,0\). Repair \(d\) of the remaining homes at price at most \(4d\). This last count uses the displayed gauge of the source; transporting words, distances and clauses by the same switch preserves the bound. Both inequalities use \(d\le\lceil k/2\rceil\).

Three homogeneous ties attain all endpoints. The tabulated integers have both boundary bits zero before complementation. The lower and upper prices agree.

| Repeated local word \(x\) | \(L(x)=F(x)\) | \(L(\bar x)=F(\bar x)\) |
|---|---:|---:|
| 108 | 1 | 1 |
| 114 | 3 | 3 |
| 370 | 4 | 2 |

For example, the word made of copies of 114 and its complement cannot improve even one original failure in one or two edits. A strictly improving single-bit sweep stalls on both. Three coordinated changes in any chosen home suffice, giving exactly \(3d\) to pass. In a fixed orientation the repeated word 370 blocks all improvements by at most three changes. The earlier equality for the minimum increase in NAE *loss* to reach the cutoff charges a different operation. The three distances here count actual named bit changes.

## Acquire the homes and return a word

Connect two received variable names when they co-occur in at least two unsigned clauses. The edges in one open nine-site home are
\[
13,\ 14,\ 18,\ 25,\ 29,\ 35,\ 38,\ 46,\ 47,\ 48,\ 58,\ 67,\ 69,\ 79.
\]
Here \(13\) means names 1 and 3. These edges connect all nine names. Between different homes each unordered pair occurs at most once, including a two-cell ring. Thus the connected components recover the homes. The home containing two names of a crossing clause owns it, and its third name gives the following home's boundary. When there is only one home its complete table has 512 states. This recognition uses only the rows and their literal signs. Site permutations, changes of literal order, row shuffles and arbitrary variable switches preserve the construction.

To return a favorable optimizer, fix every recovered boundary bit at zero in the received coordinates. Every signed boundary sector has a minimizing internal choice one internal edit from a perfect local word, as recorded in the first numerical column. Choose these minimizing words and apply their respective edits in \(d\) homes. The result has \(k-d\) failures at Hamming distance \(d\) from a global NAE minimizer. For a supplied optimizer, sorting the fixed-boundary prices and choosing the \(d\) least expensive repairs attains the advertised worst-case bounds. Both procedures take a linear number of constant-sized local table evaluations.

For the exact distance on a supplied optimizer, enumerate all local words and retain the cheapest home edits and a realizing patch for each pair of boundary values and local OR price. Traverse the received cycle twice, once per starting boundary bit. Store the smallest accumulated distance for each next boundary bit and total OR loss up to \(\lfloor(15k-1)/16\rfloor\). Each transition charges the nine current home bits exactly once. Close the cycle on the starting value, choose the smallest terminal distance and backtrace its actual word. There are \(O(k^2)\) states and constant local tables. Comparing a second run at the complementary center implements the free choice of orientation. [Word constructors](../experiments/minimum_named_edits_to_pass_on_simple_sat_rings.py)

As an independent check, multi-source breadth-first search from every strictly passing word in the full \(2^{18}\) two-cell Hamming cube reproduced all 1,546 oriented optimum distances. Exactly 77 obtain a strictly cheaper word by allowing a boundary to move than by freezing both boundaries. One such oriented center is 23,149. Its closest pass 23,276 changes two bits, while the best frozen pass needs three.

At \(k=64\) the old cutoff is 60 and \(d=5\). On the renamed inputs the three centers need respectively 5, 15 and 20 fixed-orientation edits; free complementation changes the last price to 10. The returned words, including the acquired favorable tie after its five edits, each fail 59 clauses on the 18,240-row bare print and the 24,000-row decorated print, under both anchor choices. The stalled optimizer and its complement fail 64. One sweep from signed majority instead changes 64 original bits and returns zero physical failures. These are exact costs for this family. [Independent finite prices and original-printer checks](../experiments/check_minimum_named_edits_from_exact_nae_ring_words.py)
