# Exact SAT on a full prime cyclic addition table

For a prime $p$ take the $3p$ Boolean sites $A_i,B_j,C_k$ indexed by $\mathbb Z/p$. Every one of the $p^2$ cells $(i,j)$ prints **one** proper ternary clause on $(A_i,B_j,C_{i+j})$ by specifying its forbidden corner. Satisfiability on these explicit tables is NP-complete. In fact every proper 3CNF has a deterministic polynomial-size table in which the minimum number of failures over extensions of **each given source word** is exactly its original number of violations. Thus the optimum in absolute units survives printing the complete table. The resulting fraction of violated cells is diluted by the new denominator. No constant-gap transfer is used.

## Thirteen cells for a clause

Give each source variable its own formal address $a_v$ in the first array. For one source clause with three distinct variable addresses $a_0,a_1,a_2$, put $u=a_1-a_0$, $v=a_2-a_0$ and choose a private shift $t$. Write
$$
 B(x,y)=B_{t+xu+yv},\qquad C(x,y)=C_{t+a_0+xu+yv}.
$$
A cell with first site $A_{a_j}$ connects a displayed $B$ to the $C$ at offset $(0,0),(1,0),(0,1)$ respectively. Use the hexagon
$$
 B(0,0),\ C(1,0),\ B(1,0),\ C(1,1),\ B(0,1),\ C(0,1)
$$
with its endpoints connected cyclically. Add its translate by $(-1,-1)$. The two have disjoint vertices. A single edge connects the first hexagon's $B(0,0)$ to the second's $C(0,0)$. Inspecting the six $B$ addresses against the three offsets shows that these are precisely the thirteen incidences between the displayed sites using a source address. In formal free coordinates no outside source address occurs as another difference. Each hexagon uses every guard color twice.

On each edge put its source literal in disjunction with a binary clause on that edge. Orient each cycle starting at its bridge endpoint. Along the first five edges the binary implications are “if the current bit is one, the next bit is one”; on the closing edge the next bit must instead be zero when the current bit is one. All six together force the bridge endpoint to zero. At the bridge forbid both endpoints zero. If every guard literal is false there must be a violation, and setting all private bits to zero leaves exactly the bridge false. If a guard literal is true it deletes both occurrences of that color from each cycle. The remaining graph is a forest. On a tree any root value extends through binary constraints each forbidding just one pair, by choosing a permissible child value at each edge. Thus the local minimum is exactly the original clause indicator.

## Placing all the clauses in a single group

Use $n$ distinct raw addresses and $m$ separate shifts. The required equalities hold as formal integer linear identities. For a collision-free placement, first assign the raw addresses. Preserve every inequality between distinct raw addresses, every nontrivial within-module difference between same-part sites, and every inequality between a candidate $C-B$ difference in the module and a raw address other than its required value. Each is a nonzero linear form in the raw addresses, with bounded integer coefficients. There are $O(n^2+mn)$ such forms. Over a prime field of size larger than that count and the coefficient bound, choose addresses sequentially; when the last variable with nonzero coefficient in a form is assigned it excludes just one value. This also proves that the choices can be found deterministically.

Assign the shifts next. Against each earlier module exclude equality in either private array and exclude every new cross-module $C-B$ difference from every raw address. Each such equality excludes one shift, giving at most $72(n+1)$ exclusions per earlier module. A prime of size $O(n^2+mn)$ suffices for both stages, with a sufficiently large fixed multiplier. After omitting unused variables $n\le3m$. A larger fixed linear lower bound for the prime can also be imposed. A sieve supplies the prime in polynomial time.

Call the $n$ raw sites and twelve private sites per module active. All triples of active sites are precisely the printed gadget edges. Complete the table by giving every other cell a forbidden corner that takes value one at some inactive site of that cell. Set all inactive sites to zero. For every raw word, independent optimal private extensions then achieve its exact loss. Conversely the gadget lower bound holds for any assignment of all unmentioned sites. Checking a candidate on the whole table is polynomial in the printed length. The shape and every unsigned scope are fixed by $p$ alone. Universal factor graphs for SAT have also been studied with other prescribed supports. [Feige and Jozeph, *Universal Factor Graphs*](https://arxiv.org/abs/1204.6484)

The [finite checker](../experiments/compiling_sat_to_cyclic_clause_tables.py) tests all 32,768 local guard/private assignments and all 16 source assignments on each of two complete prime-order tables, one satisfiable and one unsatisfiable. The 37,249 cells of each table are checked after placement.

This gives a worst-case input on the same support as the [planted decoder](recovering-planted-latin-clause-words.md). The latter's inference relies on which forbidden corners the construction prints. A uniform method for choosing sound pins with the required local error bound on any satisfying table from this reduction would give P=NP if deterministic polynomial time, or SAT in BQP if uniformly implemented with sufficient probability in quantum polynomial time. Only in the latter implication is P=BQP needed to conclude P=NP. Neither construction supplies such a method.
