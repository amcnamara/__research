# A clause forest after bounded exact variable elimination

On a connected family of satisfiable degree-four inputs, complete bounded variable elimination followed by a uniform satisfying draw on **any** maximal incidence forest passes the original verifier with probability below \((97/100)^k\). Here \(k\) is the number of cells and the input size is linear in \(k\). The family includes square grids whose residual incidence graphs have unbounded treewidth. Every residual variable occurs in at least three distinct tables before the forest draw. A polynomial number of retries, arbitrary choices of minimizing ties, and arbitrary completion of the emitted centers give exponential full physical relative second moment. On the same inputs, eliminating components of at most four variables together gives a deterministic perfect center word. [Earlier signed-quotient sampler](sampling-clause-forests-after-signed-implication-contraction.md) · [Original physical verifier](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

The proposal contracts the signed binary implication SCCs, sums the literal failure counts on each distinct scope, and repeatedly minimizes over a bit occurring in at most two tables if the resulting cost has at most three effective neighbors. It saves a minimizing value for every original boundary assignment, removes constant offsets, and combines identical scopes. In public order it exhausts these operations, greedily keeps whole residual tables while preserving incidence acyclicity, and draws uniformly among assignments of zero retained cost. It then reconstructs eliminated bits in reverse, lifts the signed classes, copies each old variable to its printed occurrence clones, chooses any private padding and applies the public gauge. On the counterfamily the result holds for every public variable order and every table order. [Numerical eliminator and reconstruction](../experiments/forest_after_bounded_elimination.py)

## What happens to the earlier opposite pairs

In the earlier \(D=40\) cell, each third bit \(c_i\) occurs in precisely \((a\lor l\lor c_i),(a\lor r\lor\neg c_i)\) after the signed contraction. Minimizing the pair costs one exactly at \(a=l=r=0\). In switch-first public order the costs group to \(D{\bf1}_{a=l=r=0}\). The remaining incidence graph has a single cycle of binary links with trees attached. Every individual value of every variable occurs in a perfect word. To see this, take \(a=0,l=r=1\) in every cell and freely choose the switches. A single \(a\) may instead be set to one with its neighbors zero. Either side hub may be set to zero with the other one, the appropriate constant switches, and the helpers at the zero hub free. These choices also realize both values at every helper. Exact minimization preserves this property, so no effective unary costs can arise. A tree of factors of arity at least two has an eligible variable leaf. A unicyclic component with no leaves is a cycle of binary factors and can be reduced at any variable. Eliminating at degree one or two preserves the pseudoforest property by deleting a leaf or contracting the two incident factor nodes through the variable, then discarding redundant edges. The process empties the graph.

This control also holds in other public orders for \(D\ge3\). Until a first hub in a cell is removed, outside operations can touch only its interface \(a\), and each private field attaches at just one hub. The uneliminated switches retain their two original tables. Previously eliminated switches contribute a single three-hub cost if any have been removed. With two or more switches left, every hub has at least three scopes, using \(D\ge3\) when no switch has yet been eliminated. With one left, only a side hub can be the first hub removed. Its two incident tables must then be its remaining petal and the accumulated three-hub cost. Setting that hub to one cancels both identically. The other petal is now a pendant table with a private switch. Formally replace each still-unresolved petal collection by a single incidence star on its three hubs, hiding the switches. Ordinary switch eliminations leave this projected graph fixed. On the exceptional early side removal the star exchanges its leaf at that side for the remaining private switch. All other eliminations contract or delete in the projected graph, initially unicyclic. At any fixed point every unresolved switch would itself be eligible. The resulting graph is therefore a pseudoforest and empties by the preceding argument. Full reconstruction has **zero** old loss, including the link that selective pair elimination followed by a forest could omit. The previous degree-four presentation contracts to the same calculation. [Original cells, helpers and omitted link](sampling-clause-forests-after-signed-implication-contraction.md#an-exact-distribution-and-two-positive-controls)

## A minimum-degree core

Use any connected simple cell graph \(H\) of maximum degree four, with \(k\ge3\) vertices and \(e\) edges. In each cell use three hubs \(a,l,r\), and \(D=768\) switches \(c_i\). Print the two opposite petal clauses above for each switch. Partition the switches into triples and print \((c_i\lor c_j\lor c_s)\) for each triple. For each hub \(h\), make \(R=10\) disjoint attachments. Each has four new variables \(u,v,w,t\), the binary bridge \((\neg h\lor u)\), and four ternary clauses
\[
 (\neg u\lor v\lor\neg w),\quad
 (\neg u\lor w\lor\neg t),\quad
 (\neg u\lor t\lor\neg v),\quad (v\lor w\lor t).
\]
For every cell edge print \((\neg a_i\lor\neg a_j)\). The word with all \(a=0\) and every other bit one passes. Every name has both signs. The binary implication arcs run from positive hubs to positive attachment roots or negative neighboring hubs, and from negative roots to negative hubs. They produce no nontrivial SCC. All scopes are distinct. Each switch and nonroot attachment site has degree three, each root has degree four, and the hubs have higher degree. Every literal in each table is effective, so exact bounded elimination makes no move.

There is also an input of maximum occurrence four *before* the public occurrence split. Divide the occurrences of each high-degree hub into pairs and a possible last singleton. Give each chunk its own name, with a directed cycle of binary implications through all chunks of the same hub. The SCCs restore exactly the original hubs, since contracting the added cycles recovers the binary digraph above. This presentation has the identical residual tables and the identical forest laws. [Public splitting and ternary padding](passive-and-no-sampling-on-the-augmented-port-window.md)

## Conditional hub probabilities on every forest

Each attachment bridge is a cut edge of the primal graph between the attachment and the rest. Its binary table belongs to every maximal incidence forest. Exactly one of its four ternary tables is retained. Any two share two variables, and any single one can be added if none was retained. At \(h=0\) there are 14 allowed interior words. At \(h=1\) the bridge fixes \(u=1\), giving six words if the retained table reads \(u\) and seven otherwise. Thus changing any one hub from zero to one reduces its attachment weight by a factor at most \(2^{-R}\).

The forest keeps at most one petal of each sign, since two of the same sign share both hubs. If both signs occur, their switches differ, since the two on one switch share \(a,c_i\). Remove the two possible petal conditions temporarily and draw uniform switches subject only to the retained triple clauses. This factors over disjoint triples, each uniform on eight or seven words. At three zero hubs at most two distinct switch values must be imposed. Within one triple any required mixed pair has a completion and probability at least \(1/7\) (at least \(1/4\) when unrestricted). In different triples each required marginal is at least \(3/7\), giving \((3/7)^2>1/7\). Consequently the all-zero hubs retain at least \(1/7\) of the free switch weight, and any other hub assignment has at most the full free switch weight.

Fix the forest and any extendible values in the other cells. All retained external links allow \(a=0\). Summing the interior attachments and switches before conditioning on the current hubs gives the uniform lower bound
\[
 \Pr(E_j\mid\text{exterior, forest})\ \ge\
 p=\frac{1}{1+7[(1+2^{-R})^3-1]}
   =\frac{1073741824}{1095783431}>0.9798,\qquad
 E_j=\{a_j=l_j=r_j=0\}.
\]
This estimate still holds after averaging the exterior conditional on previous hub events. On \(E_j\) one of each opposite pair fails for **every** switch word. There are at least \(D\) native losses per such cell.

## Accounting for the public lift

There are \(T=(7D/3+12R)k\) ternary rows and \(3Rk+e\) original binary rows. Write \(h_H=\sum_j\lceil\deg_H(j)/2\rceil\). The degree-four presentation adds
\[
 L=(2D+3R/2)k+h_H
\]
binary implications, using the three hub occurrence counts \(2D+R+\deg_H(j),D+R,D+R\). In the direct presentation take \(L=0\). Every old name occurs at least twice. The public split therefore contributes one consistency implication per work occurrence, and each binary work or consistency clause prints two proper ternaries. Thus
\[
 m=7T+6(3Rk+e+L).
\]
All printed clauses are distinct and proper, and printed degree is at most six. Coherent clones satisfy all consistency clauses. A false binary row loses exactly one of its two padded rows for either pad value. The public zero gauge preserves the loss. Since \(e,h_H\le2k\), the direct bound is \(m\le13576k\), and the degree-four bound is \(m\le22894k\). On a cycle these become exactly \(13570k,22882k\). On the \(q\)-by-\(q\) square grid (\(q\ge2\)) the degree-four count is \(22894q^2-12q-24\).

The residual incidence graph contains the cell graph as a minor by retaining the \(a\)'s and their distinct subdivided links. In a tree decomposition of a \(q\)-by-\(q\) grid, each row–column cross meets a connected subtree of bags. Any two crosses share a vertex, so all these subtrees meet one common bag by the Helly property of subtrees (root the tree and choose the deepest of their nearest-to-root vertices). A set of fewer than \(q\) vertices misses an entire row and column, so that bag has size at least \(q\). Contracting a minor edge preserves any width upper bound by identifying its endpoints in the bags. Thus the residual widths grow on these linear-size constructions.

Let \(S=\sum_j{\bf1}_{E_j}\). The original verifier has \(s=7m\) and \(gs\le m/32\), so passing requires \(DS<m/32\). For \(0<t<1\), successive conditioning gives \(\mathbb E t^S\le(1-p+pt)^k\). In the direct presentation \(13576/(32D)<9/16\). In the degree-four presentation \(22894/(32D)<14/15\). At \(t=1/16,1/4\), respectively, the resulting per-cell bounds satisfy
\[
 16^{9/16}(1-15p/16)<2/5,\qquad
 4^{14/15}(1-3p/4)<97/100.
\]
Both inequalities are rational comparisons after clearing the displayed powers. They permit arbitrary random forest choices and polynomial retries even if later forest orders use previously drawn words. The failures counted in \(DS\) are distinct original ternaries on pairwise disjoint occurrence clones. Changing up to \(\delta k\) printed center bits after the lift can remove at most that many of them. The margin \(Dp-22894/32\) exceeds 37. For every fixed \(\delta\) below this margin the required event still has probability at most \(\exp(-c_\delta k)\), by using \(t<1\) close to one.

An independent fair draw of the entire printed center word gives a full-support alternative within the same bound. Along each occurrence fiber take disjoint alternating consistency arcs, \(\lfloor d/2\rfloor\) for a fiber of size \(d\). Their number equals half the total work occurrence count less half the number of odd-size fibers. The latter is at most \((D+9R+1)k\), since the odd-degree sites can only be switches, three nonroot sites per attachment, and one hub or hub chunk per cell. This gives at least \(2400k\) disjoint arcs in the direct presentation and \(3900k\) at degree four. Each fails independently with probability \(1/4\). The respective passing probabilities are bounded by \([(4/3)^{425}(15/16)^{2400}]^k\) and \([(4/3)^{716}(15/16)^{3900}]^k\), each below its forest bound. A mixture with this printed fallback and any completion therefore also obeys the event bound.

On every sufficiently large YES, the physical center marginal passes with probability at least \(1-8\,2^{-3N/64}\), with \(N\) the original selector count. For any full proposal using one of at most \(A\) such degree-four attempts, its relative second moment is at least
\[
       \frac{(1-8\,2^{-3N/64})^2}{A}\,(100/97)^k
\]
by Cauchy–Schwarz on the passing event. The independent fair fallback here is on **printed** centers. The scope of the reconstructed proposal is the stated coherent occurrence lift. [Full-law event transfer](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

## A four-variable component decoder on the same input

In the quotient, mark the variables occurring in at least five tables. Removing them from the primal graph leaves disjoint switch triples and four-variable attachments with at most three marked boundary sites apiece. Evaluate every component's minimum cost at each boundary word and save the minimizers. For a switch triple the exact cost is \((1-a)(1-r)(3-2l)\). Indeed, at three zero hubs every switch costs one. At \(a=r=0,l=1\), choosing three zero switches loses one triple clause, and any one switch equal to one loses its negative petal. Every other hub assignment admits zero loss. The projected zero test is the binary clause \(a\lor r\). Each four-site attachment has cost zero at either hub value, attained by its four ones. Only binary tests remain, including the original cell links. Solving their implication graph and restoring the saved local words gives a perfect word on every cell graph above, including the grids.

The implementation detects the components from the actual cost scopes, derives the essential variables of each zero indicator, and solves the resulting binary feasibility instance. Its operation is invariant under signed variable relabeling and does not require the cell coordinates. The checker compares 2,616 conditional optima to literal enumeration, replays 27 perfect reconstructions of the previous cells, checks 344 conditional hub tables, and scores ten full forest draws against 1,472,504 printed clauses. Sixteen component witnesses include twelve signed and relabeled inputs. At \(k=16\) the final grid draw fails 12,491 of 366,232 native rows. [Executable checks](../experiments/check_forest_after_bounded_elimination.py)

    python3 -B experiments/check_forest_after_bounded_elimination.py
