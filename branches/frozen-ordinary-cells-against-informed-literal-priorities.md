# Frozen ordinary cells against informed literal priorities

There are connected 3-CNFs with one perfect word, degree 15 at every variable, and at most one shared variable between any two clauses, for which **the minimum over all global priorities is eight row exceptions per 31-variable cell**. The priority may inspect the signed input, use the perfect word and have unlimited computation. An exception changes which literal is deleted in one row. Below that budget the resulting 2-CNF is inconsistent. The perfect word still passes the original source verifier. A second, degree-30 construction has a short analytic proof and needs one exception per 17 variables.

## What an exception pays for

Fix a perfect word \(x\). A critical row has just one true literal, whose variable owns that row. With an ordering \(\pi\) from earliest to latest, dropping the earliest name loses the row at \(x\) precisely when the owner precedes both peers. One exception suffices for each such row by deleting a false literal. Hence the exact cost of an ordering for \(x\) is the number of critical rows with an earliest owner.

Equivalently, exempt some critical rows and remove any owner with no unexempted critical row wholly in the remaining set. Those zero-cost removals can be performed immediately, since they only make later removals cheaper. An empty remainder gives an admissible priority. If a nonempty remainder survives, its earliest variable under any proposed ordering owns a still-whole critical row and loses it. A queue with one counter per owner and lists of rows touched by each peer performs the test in linear time. When a formula has multiple perfect words, the minimum cost of a satisfiable binary projection is the minimum of these objectives across all its perfect words. [Implementation and bounded exception search](../experiments/frozen_cells_for_ordered_binary_projections.py) · [Priority rule on the signed covers](two-literal-projections-of-signed-ordinary-covers.md)

## A linear 31-variable cell

Use the following translation orbits on \(\mathbb Z_{31}\). For each displayed triple and each \(i\), add \(i\) to its coordinates modulo 31. An indicated owner occurs negated and its two peers occur positively. The last two orbits have three negative literals.

| Base coordinates | Negated owner coordinate |
|---|---:|
| \(0,4,24\) | \(24\) |
| \(0,8,17\) | \(17\) |
| \(0,12,10\) | \(0\) |
| \(0,16,3\) | all three |
| \(0,1,6\) | all three |

The six ordered differences in each orbit together cover all 30 nonzero residues exactly once. Thus every unordered pair occurs in one triple, giving 155 proper distinct clauses, variable degree 15 and incidence girth six. The all-zero word is perfect. It remains the only perfect word after deleting the **entire last orbit**.

Here is a reproducible finite proof of uniqueness. Rotate a putative nonempty one-set to contain site zero. Given a partial one-set \(W\), reject it when it contains a triple of the fourth orbit. Otherwise take the first among the 93 critical rows, in the displayed orbit and translation order, whose owner is in \(W\) and whose peers are both absent. Every satisfying extension must add at least one of its peers. Branch on the two additions. A state with no such row would itself give a nonempty satisfying word for the four orbits. The exhaustive search visits 5,290 distinct masks, with 2,548 terminal contradictions and no surviving state. All additions strictly increase the mask. [Exact recurrence and literal tables](../experiments/check_frozen_cells_for_ordered_binary_projections.py)

To certify the eight exceptions, fix the first site at zero by translation invariance of the critical rows. For a set \(S\) of earlier sites, write \(c(v,S)\) for the number of the three rows owned by \(v\) with both peers outside \(S\). Add any free owners until none remain. Branch on every remaining \(v\) with \(c(v,S)\) at most the remaining budget, deduct that cost, and repeat. The zero-cost exchange argument above proves exhaustiveness. At budget seven the search rejects all 106 cached states. At budget eight it returns a complete ordering using eleven cached states. In the printed zero-based row order the eight paid rows are \(7,8,34,35,45,46,62,63\). Repairing these rows gives a verified satisfiable 2-CNF. The checker compares the recurrence against all 1,500 orderings on thirty smaller signed instances.

Take \(m\) copies in a ring. In the zero translate of the last orbit, send the third port of cell \(j\) to its corresponding variable in cell \(j+1\). Each site keeps degree 15. Distinct cells share at most one site in any pair of clauses, and the intact four orbits force every cell to zero. The source is connected. The exchanged rows are all negative, so each has three true literals at the unique perfect word. The three critical orbits stay inside each cell. Restricting any global priority to the individual cells costs at least \(8m\), and concatenating optimal cell priorities attains \(8m\). The exception fraction is \(8/155\) of all source rows.

## A 17-variable cell with one forced exception

At site \(i\) on \(\mathbb Z_{17}\) put the critical row \((\neg x_i,x_{i+1},x_{i+2})\). Also put all-negative clauses on \((i,i+a,i+a+b)\) for \(a,b\in\{2,3,4\}\). The cyclic gaps distinguish all the negative scopes, since their remaining gap is at least nine. The source has 170 distinct proper clauses and degree 30.

If a nonempty one-set satisfies the successor rows, every one has a next one within two forward steps. The gaps around the circle are at most two, giving at least nine ones. From each one take four successive jumps of length one or two and retain the starting, second and fourth positions. These three ones occupy one of the forbidden negative triples. Different starts give distinct triples because the long remaining gap identifies the start. Removing one negative clause still forces all zero. Enumeration of the \(2^{17}-1\) nonempty masks finds 3,571 surviving the successor tests and an exact minimum of 28 violated negative rows among them.

Join copies by the same exchange of one negative port per cell. In each cell the earliest site loses its own successor row. In descending cyclic order every site except the first has an earlier successor, so one exception is also sufficient. The exact minimum over all rankings is \(m\) on \(m\) cells. Both constructions also admit arbitrary numerical relabelings, row and port permutations, and consistent sign rotations of each variable.

## Full native cost and scope

In both five-row printers the exact cold target on these YES inputs has source passage probability greater than \(1-2^{-18s}\). For a uniform word on the \(n\) regular source bits, the expected loss is \(s/8\). Changing one bit can change at most \(D=3s/n\) rows. Bounded differences at a loss decrease of \(s/32\) gives \(\Pr[V<3s/32]\le\exp(-n/4608)\). Thus a proposal that requires a satisfiable binary projection and uses a fair source fallback below the exception threshold has
\[
       C_{\rm full}\ge (1-2^{-18s})^2\,e^{n/4608}.
\]
Arbitrary helper completion and any number of informed priority attempts are allowed. For a menu of \(T\) sign-blind fallbacks, independently rotate the original site signs. Each fixed candidate is uniform relative to a uniform rotation after averaging over rotations. A union bound gives a rotation with the same lower bound divided by \(T\), even for informed selection among dependent candidates. These estimates measure the stated fallback. The displayed zero word and its rotated version provide direct verifier controls. [Native source passage and absolute loss identity](sat-loss-at-five-row-private-junctions.md)

The reproducible checks exercise \(m=1,2,5\), inspect 20,800 projected binary clauses, and verify complete minimizing words on 114,400 original native rows in the two printers. The 31-variable proof is linear in its clause intersections. The 17-variable construction has some two-variable intersections. [Finite cases and exact certificate budgets](../experiments/check_frozen_cells_for_ordered_binary_projections.py)

    python3 -B experiments/check_frozen_cells_for_ordered_binary_projections.py
