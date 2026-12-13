# Boolean gates in the matching errors of four-row lifts

Given connected proper signed ternary OR clauses, deciding whether some raw word has site-disjoint *even-literal-parity* rows is NP-complete. This holds on linear tripartite four-row lifts of maximum raw-site degree sixteen even when a perfect ordinary OR assignment and the intended fiber pairs are supplied. Counting the distinct realizable error lists is $`\#\mathrm P`$-complete under parsimonious reductions. Every wire valuation supplies a locally matched error list. Exactly the satisfying valuations extend to the original raw parity equations.

There is also a hard inference problem on **always feasible** inputs. Supply a perfect ordinary word that already realizes a known matching. Under the uniform distribution on realizable matchings, the probability that a specified signed row is selected is zero on NO and at least \(2/3\) on YES. The same marginal holds under the uniform distribution on raw words whose discrepancies form a matching. Computing the ordinary loss at the supplied word is immediate on both promises.

## One gate

Write all parity equations over \(\mathbb F_2\). A fiber has sites with bits \(a_i\) and \(a_i+d_i\). Each base triple uses the physical rows \(t\in\{000,011,101,110\}\). Its observed parity right-hand side is $`b_t=1+\#\{\text{negative literals}\}`$. A row is an error exactly when the XOR of its raw bits differs from \(b_t\).

Use six disjoint clean modules \(M_0,\dots,M_5\). In each module print the twenty triples \((a,b,2b-a)\), \(a\ne b\) in \(\mathbb Z/5\), with the four even lifts and all \(b_t=0\). In a matching explanation, all four rows in each clean group are correct. The clean module forces a common twin difference \(u_i\) and three constant first-site values, one per shore, of even parity. Conversely every such choice satisfies its clean groups. [Clean-module proof](matching-and-global-lift-constraints-for-four-row-fibers.md)

For \(i,j\in\{0,1\}\) add a group on modules \(M_i,M_{2+j},M_{4+(i+j\bmod2)}\). Use a different active fiber at every incidence. The active shore is the first for modules 0 and 1, the second for 2 and 3, and the third for 4 and 5. Each of these four crossing groups has an odd table

\[
 b_{ij,t}={\bf1}_{t=p_{ij}}+c\,{\bf1}_{(i,j)=(0,0)} .
\]

Here \(p_{00}=(1,0,1)\), the three other \(p_{ij}\) are zero, and \(c\) is the gate polarity. Write \(d=(d_1,d_2,d_3)\) for the differences on a crossing group and \(\sigma=d_1+d_2+d_3\). After subtracting the linear terms \(t\cdot d\) from the observations, the candidate error is their unique minority. Its address is \(p_{ij}+d+\sigma(1,1,1)\). Evaluation at \(p_{ij}\) gives the required sum of the three active high bits,

\[
 U_{ij}=c\,{\bf1}_{(i,j)=(0,0)}
       +p_{ij}\cdot d+\sigma+d_1d_2+d_1d_3+d_2d_3 .
\]

Indeed \(1+{\bf1}_{d_1=d_2=d_3}=\sigma+d_1d_2+d_1d_3+d_2d_3\). The four active-high equations on six module bits have only one dependency, their sum. This follows because each module occurs twice and the resulting row adjacencies connect all four rows. Thus consistent high values exist exactly when the sum of these four \(U_{ij}\) vanishes. Its quadratic part is \(XY+XZ+YZ\) with \(X=u_0+u_1,\ Y=u_2+u_3,\ Z=u_4+u_5\). The four \(\sigma\)'s sum to zero, and the exceptional address adds \(u_0+u_4\).

Give the six modules the wire labels \((R,x,R,y,z,z)\), identifying twin differences on equal wire labels as below. Then \(Z=0\). A logical bit on wire \(w\) is \(u_w+u_R\), so wire \(R\) is the logical constant zero. The one consistency condition says

\[
 (u_z+u_R)=c+(u_x+u_R)(u_y+u_R).
\]

It implements AND at \(c=0\) and NAND at \(c=1\), including repeated inputs. The budget per gate is 124 base groups and 496 original signed rows.

## Sharing signals without constraining their high bits

For every wire, list its module occurrences in an arbitrary fixed path. Connect consecutive occurrences by identifying one fiber on a shore passive at both modules. Such a shore exists because each module exports on only one of three shores. Use coordinate 3 for the outgoing fiber and 4 for the incoming one. Active groups use only coordinates 0 and 1. No fiber is glued twice. The clean components are exactly the wire paths, so their twin differences agree precisely as required.

Fix any satisfying logical valuation and either choice of \(u_R\). On every gate choose any of its \(2^3\) solutions for the six active high values. In each wire's first module, choose one passive high bit freely. Its other passive bit is fixed by the even high parity. Continue along the path. The preceding module fixes one passive bit and the prescribed active value fixes the other. This satisfies both raw sites of the identified fiber even when an interior module uses different shores for its two seams. Thus high bits at different gates impose no further constraints. This argument also counts all choices, including wires with only one occurrence.

If there are \(G\) gates and \(v\) distinct wire labels including \(R\), the construction has \(84G+v\) fibers. Indeed it starts with \(90G\) and makes \(6G-v\) single-fiber identifications. The odd groups have mutually disjoint fibers, so their local matching tests impose no restrictions at all. The complete local address list determines the valuation. On each triple, its address gives all three pairwise differences. The four triples connect all six modules of each gate, and every gate includes the common reference. The only remaining freedom in \(u\) is its global complement. The \(2^{v-1}\) logical valuations therefore biject with local lists. Every globally realizable list has exactly

\[
 2^{3G+v+1}
\]

raw realizations, counting three high bits per gate, one passive choice per wire, and the global twin complement. Solving each four-row high system and propagating the passive values constructs an actual word in polynomial time from a satisfying valuation. The inverse reads two relative bits at each marked group. [Compiler, extractor and constructor](../experiments/boolean_gates_in_four_lift_matchings.py)

The base is tripartite and linear. A seam joins only one fiber between its incident modules. The odd groups use private active fibers, so a clean row contains at most one of the three active fibers in any odd group. The four physical rows over one group share at most one raw site in pairs. An ordinary base fiber belongs to four clean groups and at most one odd group. An identified fiber belongs to eight clean groups. Each raw site occurs twice per incident group, giving the degree bound sixteen. The clean modules are connected, the four crossing groups connect the six modules in a gate, and the reference wire connects all gates.

## Exact complexity and ordinary signs

Compile a Boolean verifier circuit to NAND gates and impose output \(o=1\) by the extra constraint \(R=1+o^2\). Unused declared input bits can be included by tautologies \(x=x^2\). Each input assignment fixes every intermediate value uniquely. Thus the number of realizable lists equals the number of accepting inputs exactly. For decision, a raw word certifies the property by evaluating the signed rows and checking disjointness. For counting, guess its *error list* as one indicator per row, check disjointness and solve the corrected raw linear system in deterministic polynomial time. This gives one accepting witness per list. Applying the circuit construction to the deterministic predicate of any fixed-length polynomial-time witness relation gives the parsimonious $`\#\mathrm P`$ hardness statement. [Standard SAT decision theorem](https://www.claymath.org/wp-content/uploads/2022/06/pvsnp.pdf)

The RHS controls only the parity of the three literal signs. Choose any nonzero sign vector of the required parity on every row. Then raw zero satisfies all the ordinary OR clauses. To make a second prescribed raw word perfect, also exclude its three row bits as the sign vector. At least two of the four sign vectors of the required parity survive these exclusions. The construction preserves the exact parity tables throughout. Therefore a perfect ordinary word is available even on parity-matching NO instances. Both native witness printers have zero-loss extensions of that ordinary word. [Native extension](recovering-a-hidden-matching-from-four-row-fibers.md)

## One named row with a supplied feasible matching

Given a formula \(\phi(x)\), add a selector \(y\) and \(h\) padding bits. When \(y=0\) require all \(x\) and padding bits zero. When \(y=1\) require \(\phi(x)\) and allow all padding. The guard has a deterministic circuit with a unique derived-wire extension for each passing input. Append the tautology \(y=y^2\). Its \(00\) crossing group has module labels \((R,R,y)\) and \(p=(1,0,1)\). Its minority address equals \((1,0,1)\) for logical \(y=0\) and \((0,1,1)\) for \(y=1\), regardless of the global twin complement. Designate the latter row.

Set \(y,x\) and the padding to zero, evaluate the circuit, and use the high-bit construction to obtain a known raw word and matching. The literal choice above makes both this word and the all-zero word perfect. The number of realizable matchings and the designated-row probability under their uniform law are exactly

```math
 1+2^h\#\mathrm{SAT}(\phi),\qquad
 \frac{2^h\#\mathrm{SAT}(\phi)}{1+2^h\#\mathrm{SAT}(\phi)} .
```

The raw-word multiplicity is independent of the list, so sampling uniformly among all raw matching explanations gives the same marginal. Take \(h=1\). Let \(A\) be the event that a reported list is globally realizable and contains the designated row. Its validity, including the global check, is decidable in polynomial time. For a raw report, test disjointness of its actual discrepancies and the named row directly. On NO the event is empty, even for a proposal that reports invalid outputs. On YES the target gives \(A\) mass at least \(2/3\). A proposal of reverse second moment \(C\) has \(Q(A)\ge4/(9C)\) by Cauchy–Schwarz. The bound also applies to any target completion that preserves the named raw word or the reported list, by projection. A uniform classical polynomial-time proposal with polynomial \(C\) on this always-feasible family would put SAT in RP. A uniform quantum polynomial-time proposal with the same guarantee would put SAT in BQP. These statements price sampling the matching-conditioned law. The unconditioned native sampler and the project's implication from \(P=\mathrm{BQP}\) remain open.

## Literal checks

~~~sh
python3 experiments/check_boolean_gates_in_four_lift_matchings.py
~~~

The checker tests the four complete local tables at all 32 choices of the reference, three input/output bits and polarity. It solves the received raw parity equations for 104 candidate lists on six finite networks, recovers 24 explicit raw words across the two global choices, and checks the raw kernel dimension against \(3G+v+1\). The equal-size 4,960-row guarded examples give seven lists versus one, and designated-row masses \(6/7\) versus zero. For these two inputs, the public matching words and all-zero words both score zero on 872,960 printed clauses counting the two words and both printers. Empty and contradictory clause controls give \(8/9\) and zero. Independent row, literal, site and sign switches preserve the known error sets. [Reproducer](../experiments/check_boolean_gates_in_four_lift_matchings.py)
