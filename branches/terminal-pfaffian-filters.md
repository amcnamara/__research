# Two-copy terminal Pfaffian tests for three binary readouts

Let $A$ be the alternating adjacency matrix of a graph over $`\mathbb F_2`$. Append three mutually nonadjacent terminals whose incidence columns are $`p_1,p_2,p_3`$. Write $`a_T(S)`$ for the Pfaffian on the selected ordinary vertices $S$ and the terminal subset $T$. On even $`|S|`$ define
```math
 x=(a_\emptyset,a_{23},a_{13},a_{12}).
```
On odd $`|S|`$ use $`x=(a_1,a_2,a_3,a_{123})`$. Write vectors as integers with the first coordinate least significant. In the two-sector reduction for target $(1,0,0)$ the accepting signatures are $`\{4,8,12\}`$ in the even sector and $`\{1,8,9\}`$ in the odd sector.

## TF-QUADRATIC. Two-copy tests can give the same answers on yes and no instances

On ordinary vertices $`0,\ldots,7`$ use binary adjacency row masks $222,137,81,195,5,192,173,107$ and three-bit terminal labels $4,3,7,2,6,0,3,5$. Directly enumerating its 256 induced supports gives exactly the seven readout images $0,2,3,4,5,6,7$. The attainable even and odd terminal signatures are respectively
```math
 \mathbb F_2^4\setminus\{4,8,12\},\qquad
 \mathbb F_2^4\setminus\{1,8,9\}.
```
For a check independent of the reduction, compute every principal Pfaffian by expanding at the least vertex, with the empty Pfaffian one and odd Pfaffians zero. Independently accept a selected support if every one of its vertices has an even number of selected neighbours and take the XOR of the corresponding labels. The [standalone verifier](../experiments/terminal_pfaffian_filters.py) implements both enumerations.

Add a ninth isolated ordinary vertex carrying label zero to obtain a no instance and label one to obtain a yes instance. Label zero produces only the extra all-zero signature on sets containing that vertex, already present in both sectors. In the yes instance every old signature is still present by omitting the new vertex, and the singleton new vertex attains the target. On these equally sized instances every query of the form
```math
       \exists S\text{ of specified parity}\quad Q(x(S))=1
```
has the same answer whenever $Q$ is any multilinear binary polynomial of degree at most two. Every nonzero quadratic on four bits has support of size at least four, so it meets the thirteen attainable signatures in each sector of the no instance. For completeness the minimum-support bound $`2^{n-d}`$ for a nonzero multilinear polynomial of degree $d$ follows by induction: a variable that occurs has a nonzero derivative of degree at most $d-1$, and at each point making the derivative one the two evaluations on that variable differ. Constants give the base case. The verifier checked all 4,096 pairs of polynomial and sector, including the zero polynomial.

A fixed terminal attachment connects additional gadget vertices to ordinary vertices only through the three supplied terminals, which form the interface. For a fixed selected gadget set, the total principal Pfaffian is a linear functional of the four $`a_T(S)`$ in its parity sector. Partition perfect matchings by the subset of interface vertices matched on the ordinary side. Each part is an ordinary Pfaffian times a fixed gadget Pfaffian. Terminal edges can be assigned to the gadget side since there were none between the original terminals. Taking two such Pfaffians at the same $S$ gives a quadratic, as does taking any binary sum of their products. The result also permits arbitrary coefficients over a binary extension field and nonvanishing tests by resolving the coefficients in a binary basis: every nonzero coordinate polynomial is nonzero at an attainable signature. An existential choice of finitely many terminal gadget states is a union of covered tests. Thus even an adaptive collection of these existence answers on the full ordinary ground set cannot distinguish the two instances when that collection is its only input. A query that returns an ordinary witness can reveal more than its existence bit; selectors of ordinary vertices, slice-dependent queries, and internal gadget connections can also distinguish the examples.

Pointwise the third degree is sufficient. In variables numbered from zero, the even-sector target predicate is
```math
 (1+x_0)(1+x_1)x_2\quad\text{or}\quad(1+x_0)(1+x_1)x_3.
```
For the odd sector use analogously $`(1+x_1)(1+x_2)x_0`$ or $`(1+x_1)(1+x_2)x_3`$. On a point of interest with the last factor equal to one, a complemented affine factor $`1+x_i`$ can be replaced by its sum with that last factor. This yields unions of products of three homogeneous linear terminal functionals. The finite example certifies a strict gap between two and three at the level of whole-instance terminal-signature existence tests. It leaves the original three-readout algorithm open.
