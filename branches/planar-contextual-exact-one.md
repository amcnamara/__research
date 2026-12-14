# A pinned planar exact-one SDP that is perfect on every input

For every SAT formula one can print a planar proper positive exact-one instance with a supplied satisfying guard-zero word. A satisfying word with guard one exists exactly on YES. On **every** input there is an explicitly constructible common real Gram matrix of rank at most ten saturating all of the exact-one apex MaxCut constraints, with the guard pinned to one. The construction preserves the number of satisfying guarded assignments, also allowing free padding on the guard-one branch. It is a specified complete reduction image, not a claim about the Gram matrices of another fixed planarizer. The new ingredient is a planar crossover that preserves the first two moments of genuinely noncommuting binary projectors. The use of quantum-contextual input data and the distinct task of extracting a classical assignment have precedents in operator-valued constraint systems. [Atserias, Kolaitis and Severini](https://arxiv.org/abs/1704.01736) · [Explicit real magic-square context tables](contextual-plane-relaxation.md)

## The vector equations

Let $r$ and $`v_i`$ be unit real SDP vectors for the apex and the literal sites. The six-edge contribution of $`K_4(r,a,b,c)`$ is $`4-\|r+v_a+v_b+v_c\|^2/4`$, so equality means $`u_a+u_b+u_c=r`$, where $`u_i=(r+v_i)/2`$. At every site $`\|u_i\|^2=\langle r,u_i\rangle`$. Within a row these equations imply pairwise orthogonality: summing the two off-diagonal products incident to any one member gives zero, and the three resulting equations force all three products to vanish. Conversely a common decomposition into three orthogonal vectors at each row gives the unit vectors $`v_i=2u_i-r`$. A Boolean true site has $`u_i=r`$; a false site has $`u_i=0`$.

## A parsimonious contextual source before imposing planarity

Convert the circuit for $`(t=0,\ x=y=0)`$ or $`(t=1,\ F(x)=1)`$ to CNF by gate equivalences and an output pin. Use $q$ free $y$-bits on the second branch if a sampling gap is desired. Every accepted input extends uniquely. For each resulting clause $C$, compute its bit $d=C$ by an ordinary deterministic Boolean circuit. Allocate nine private square bits. If $d=1$ require them all zero. If $d=0$ require the six Mermin–Peres parity tests: even on three rows and two columns and odd on the last column. Classically their XOR is a contradiction. Thus every satisfying assignment of the pre-guarded CNF lifts with all its private square values uniquely zero, without admitting any new classical word.

Expand this description into proper positive exact-one rows with unique auxiliary values. Three rows $(A,B,C'),(A,B,D),(A,C',D)$ uniquely force $`A=1,\ B=C'=D=0`$. Complement a wire $x$ by $`(x,\bar x,B)`$. For an AND with output $`z=x\land y`$, use four distinct new truth-row indicator bits and the rows
```math
  (x,p_{00},p_{01}),\quad(\bar x,p_{10},p_{11}),\quad
  (y,p_{00},p_{10}),\quad(\bar z,p_{11},B).
```
Exactly the indicator for the actual inputs is selected. A requested assertion is checked by a triple with two distinct zeros. Split repeated operands by explicit equality copies when necessary. For the guarded parity tests, build a separate Boolean check on $d$ and the three variables of **one** context per test. For the zero setting use one check per square variable and $d$. This prevents any logical gate from receiving noncommuting inputs in the following assignment.

Set $t=1$ and choose any fixed scalar values for the other variables of the original CNF, even when it is unsatisfiable. Compute all $`d`$'s honestly. Where $d=1$, use zero projectors for the private square bits. Where $d=0$, use $P=(I-M)/2$ for the real four-dimensional square of sign observables
```math
 \begin{pmatrix}
 X\otimes I&I\otimes X&X\otimes X\\[0pt]
 I\otimes Z&Z\otimes I&Z\otimes Z\\[0pt]
 X\otimes Z&Z\otimes X&-(XZ)\otimes(XZ)
 \end{pmatrix}.
```
Here $X,Z$ are the real Pauli matrices. Each context consists of commuting involutions and has the required product. All gates in one local check can be evaluated on the simultaneous spectral atoms of its own context. The indicators, complements, deterministic output bits and constants are then real symmetric projections, produced by summing the atoms on which the appropriate Boolean function is one. Every positive exact-one row consists of mutually orthogonal projections summing to $I$. An occurrence shared by different contexts uses the original identical square projection. Give the real symmetric matrices the inner product $`\mathop{\mathrm{Tr}}\nolimits(PQ)/4`$. The identity becomes a unit anchor, and all variables have a common realization in dimension ten, with $`u_t=I`$.

## Crossing two wires without enlarging the Gram rank

One odd-parity ternary test on external variables $x,y,z$ can be placed at a disk with all three terminals on its boundary. Put three exact-one vertices on the sides of a triangle of private variables $p,q,s$, giving rows $(x,p,q),(y,q,s),(z,s,p)$. It has a unique Boolean extension for exactly those boundary assignments of odd sum: $111$ sets every private bit to zero, and a single true input selects the private site shared by the other two rows.

For alternating boundary ports $a,b,d,e$, impose odd parity on $(a,b,c),(b,c,d),(a,c,e)$ with one shared central variable $c$. Place these three disks in the sectors between $a,b$, between $b,d$, and between $e,a$, respectively, and connect all three to $c$ in the center. The resulting nine proper positive triples have exactly the four supported boundary patterns $(a,b,a,b)$, each with a unique extension: $`c=1\oplus a\oplus b`$. This is a planar replacement of a wire crossing. A rectangular routing proof for general inputs places one wire per occurrence, grouped by original variable in fans along the left boundary. Sort into clause order by adjacent swaps, print a crossover for each swap, and collect each three wires at its clause on the right. Wire segments carry separate variable names with the outputs of earlier swaps as the next inputs. Isolated fan wires of a common original variable meet at its single site. The drawing has polynomial size and extends every old classical word uniquely.

At a crossing let $P,Q$ be the two **original** wire projectors, regardless of whether they commute. The four masses
```math
  w_{ij}=\tfrac14\mathop{\mathrm{Tr}}\nolimits(P_iQ_j),\qquad
  P_1=P,\ P_0=I-P,\ Q_1=Q,\ Q_0=I-Q
```
are nonnegative: $`\mathop{\mathrm{Tr}}\nolimits(P_iQ_j)=\mathop{\mathrm{Tr}}\nolimits(P_iQ_jP_i)\ge0`$. They sum to one. In the four-point $L^2(w)$ the constant and the two input indicators have exactly the Gram of $I,P,Q$. Evaluate every crossover variable as its ordinary deterministic Boolean function on those four atoms. Hence every local row sums to the constant with pairwise orthogonal vectors. Isometrically identify the subspace of the constant and the two input bits with $`\mathop{\mathrm{span}}\nolimits(I,P,Q)`$. Extend this isometry to the at-most-four-dimensional local space inside the same ten-dimensional symmetric-matrix vector space, using arbitrary orthogonal directions for the complement. The output indicators coincide with the input indicators, so they map back to $P,Q$ exactly. No condition links private variables in distinct crossing disks. They may therefore all reuse the same ambient dimensions; no tensor product or direct sum across crossings is required. This step produces real vectors for the crossover interiors; it does not require a common projective measurement of $P,Q$. The small isometries can be printed by Gram–Schmidt with real algebraic coordinates of bounded complexity for the fixed gate tables.

There is a rational implementation at rank at most 16 without any square roots in the matrix coordinates. In the real $`4\times4`$ matrix space with normalized Hilbert–Schmidt inner product take the atom vectors $`P_iQ_j`$, which can be nonsymmetric. Their squared norms are $`w_{ij}`$; distinct atom vectors are orthogonal by $`P_0P_1=Q_0Q_1=0`$ and cyclicity of trace. The row and column sums are exactly $`P_i,Q_j`$. Summing atoms according to the Boolean truth table realizes the same crossing and preserves all boundary vectors. The preceding isometry argument gives the tighter dimension ten.

It follows that the classical optimum on this planar source is achieved by the supplied word on each input. With the opposite guard pinned, the SDP still saturates **every** row on NO, while no Boolean optimum survives the pin. At the same time a classical pinned word on YES decodes through the crosses, exact-one gates and clause guards to an old witness. The dummy-branch uniqueness and the $2^q$ padding factor concern the constructive guarded source above.

## A rounding certificate from one almost-spanning context

Suppose a vector solution has a row of three nonzero atoms. Take their normalized directions $`e_1,e_2,e_3`$, let $`\Pi`$ project onto their span, and put $`r_j=\langle r,e_j\rangle>0`$. Assume just that all $`\langle u_i,e_j\rangle\ge0`$ for these three directions. For each $j$ produce a classical word by selecting site $i$ if $`\langle u_i,e_j\rangle/r_j>1/2`$. The best of these **three** words violates at most
```math
                  2\sum_i \deg(i)\,\|(I-\Pi)u_i\|^2
```
rows, where $`\deg(i)`$ counts row incidences. All pinned Boolean values are preserved.

Indeed in a fixed row the three numbers $`q_i=\langle u_i,e_j\rangle/r_j`$ sum to one and are nonnegative. The word fails exactly if none exceeds $1/2$; then $`\sum_{i\lt i'}q_iq_{i'}=(1-\sum_i q_i^2)/2\ge1/4`$. Average the resulting indicator bound over $j$ with probabilities $`r_j^2`$, which sum to one. In the row the pair sum becomes $`\sum_{i\lt i'}\langle\Pi u_i,\Pi u_{i'}\rangle=\sum_i\|(I-\Pi)u_i\|^2/2`$, by original orthogonality and $`\sum_i(I-\Pi)u_i=0`$. Summing gives the displayed bound. In particular any rank-at-most-three solution with nonnegative correlations to one full context rounds exactly. Pairwise nonnegativity can always be added as valid SDP inequalities, but the rank condition remains a separate requirement. If no row has three nonzero sites, singleton and complementary-pair propagation suffice: pairs alternate $u,r-u$, and an odd complementary cycle would give $u=r/2$, contradicting $`\|u\|^2=\langle r,u\rangle`$.

The checker uses a smaller parity-square control with $t$ equal to the last column's parity and zero required in the other five contexts. It exhausts the 512 Boolean square words, finding 16 at $t=0$ and none at $t=1$. It prints the wire routing of 29 proper triples through 1,531 swaps, 643 between noncommuting projectors. The resulting 13,808 planar triples have exact local Boolean moment tables with the guard pinned one. It checks the boundary moments in integer arithmetic and constructs each distinct local isometry numerically in a single ten-dimensional space. All 81 row partitions in a four-atom rounding control meet the leakage bound, including 54 with a genuine tie loss. [Executable controls](../experiments/planar_contextual_exact_one.py)
