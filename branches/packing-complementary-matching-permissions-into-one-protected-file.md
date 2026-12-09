# Packing a matching matrix and its complementary permissions

The signed path construction takes an arbitrary $n$-by-$n$ missing graph $X$ into a host of shore size $n^2+1$, where a protected proof can recover the matrix from the public row degrees. For any fixed row-degree cap $K$, that acquisition rule needs shore size at least $n^2/K$. A different protected proof recovers the matrix from one complementary copy of each cell. It works at linear shore size and leaves the original matrix in the upper left. Both results apply to a changed physical input. [Signed path projection](a-signed-path-projection-into-one-protected-matching-proof.md) · [Known-degree alternate pivots](a-protected-alternate-pivot-file-for-known-matching-row-degrees.md)

## Acquiring disjoint pairs

Fix a layout of the target missing matrix of side $m\ge3$. Each original bit occupies two declared positions with opposite signs, and every other position has a declared constant. Start with the public prefix of the known-degree proof. Delete the public occurrences of negative cross products, protect all received switches and private pads, and learn the two guarded binaries at every cross cell. For each copy pair $e,f$, print just $z_e\lor z_f$, with the original copy first. Also print the singleton $z_h$ for each constant-enabled cell. Here $z$ is the HALF-CLIQUE product, so each denied cell will have $z=0$.

In each pair exactly one switch is enabled. Under the stock checker's temporary negative product, its guard forces the negative private literal in the enabled opponent. Thus this pivot passes, as it does in the known-degree file. A constant-enabled singleton has the same valid RAT pivot.

For completeness, every pair actually requires its enabled pivot. Given the two positions in the pair, their graph has at most two edges and hence has a matching of size less than $m$. Hall supplies $m+1$ nonisolates avoiding both products. Start with the all-enabled public word for these vertices. Raise every other cross product to one. All remaining public and prefix clauses stay true because they contain cross products only positively. Set all private triples to zero except at raised denied cross products, where the triples stay unset. There each residual unsatisfied clause has at least two unset literals. All earlier disjoint pair clauses are true. This stable partial assignment falsifies the proposed pair, and also falsifies the resolvent at its denied cell if that pivot is attempted. A second stable assignment raising every product to one prevents premature negative root assignments. Thus the number of actual departures from the written first literals on the pair lines is exactly $|X|$, on either decision.

The subsequent fixed pad units force the denied member of every pair to zero, so the other member is forced to one. The singleton clauses and pads determine both kinds of constants. The known augmenting-path circuit and original count suffix now verify precisely the targets having a perfect matching. The file uses $n^2$ pair clauses and at most $m^2$ singletons in addition to the polynomial original construction. Every operation and every clause deletion is determined before the source matrix is supplied. [Uniform generator](../experiments/complementary_matching_ports_in_one_protected_proof.py)

## A linear-size layout and its tiny exception

For $n\ge3$ let $t$ be the least integer satisfying

\[
                      nt+t(t-1)\ \ge\ n^2 .
\]

Put $X$ in the upper left of an $(n+t)$-by-$(n+t)$ matrix. Put fixed ones on the lower right diagonal. Put the $n^2$ different complements anywhere in the upper right rectangle and the off-diagonal lower right positions. Set unused cells to zero. A target matching can use at most $\nu(X)$ old-to-old edges and at most $t$ edges to auxiliary columns. The auxiliary diagonal witnesses equality. In particular every perfect matching restricts to a perfect source matching, and each source matching extends by the diagonal. A target independent set loses at most $t$ vertices on deleting the $t$ diagonal pairs. Any set of $n+t+1$ selected vertices therefore gives an old independent set of at least $n+1$. The standard positive-permission Hall reader, native lift and restriction yield a complete original SAT word in polynomial time.

At $n=2$, write the old entries in row order as $a,b,c,d$. The following side-three matrix saves a further row and column.

\[
  \begin{pmatrix}
    a&b&1-d\\
    c&d&1-a\\
    1-b&1-c&1
  \end{pmatrix}.
\]

If a perfect matching uses an upper right and a lower left edge, it must also use the remaining old entry. One of the chosen complementary edges forbids that entry in each of the four cases. Thus every perfect matching uses the fixed one and restricts to an old perfect matching. Removing its two auxiliary endpoints from an independent set loses at most one selected vertex. This exceptional layout preserves perfect matching and its witnesses. When all four old bits vanish its maximum matching size is two. The general upper triangular layout at side four preserves the full matching deficiency even on that input.

## Exact capacity with one copy and one complement

Here the old matrix occupies the entire upper left block, every old bit has exactly one complementary occurrence elsewhere, and all other positions are constants. The target must preserve the decision on every true source matrix. Under precisely these conditions the displayed shore size is minimal, including the side-three exception.

At the all-ones source every complement is zero. If some target perfect matching used fewer than $n$ old edges, retaining only those old edges in $X$ would preserve the target matching because its fixed entries remain and complementary entries can only turn on. The resulting source has no perfect matching. Hence any target perfect matching on the all-ones input uses $n$ old edges and a fixed matching on the $t$ auxiliary pairs. Relabel that fixed matching as the diagonal.

Take one auxiliary pair. A usable cross port is either fixed one or a variable complement. If its right endpoint receives an edge from old row $p$ and its left endpoint can send an edge to old column $q$, consider a source consisting only of a near-perfect matching on the old rows and columns other than $p,q$. To produce a spurious target perfect matching it suffices to choose this old matching disjoint from the at most two labels whose complements activate the ports, then use all other diagonal pairs. For $n\ge4$ the remaining complete bipartite graph has $n-1\ge3$ disjoint cyclic perfect matchings. Two labels cannot hit them all. Thus a given auxiliary pair can have usable cross ports in only one direction, at most $n$ of them.

At $n=3$ denote its incoming old rows by $I$ and outgoing old columns by $J$. Assume both are nonempty. Every pair of usable cross ports must block both perfect matchings of the remaining two-by-two square. Both ports must therefore be complements, their labels must lie in that square, and those distinct labels must be in one row or one column so as to hit different matchings. Consequently the label of each incoming port has a column outside all of $J$, and that of each outgoing port has a row outside all of $I$. Each of $I,J$ has at most two members. If both had two members, the two incoming labels would lie in the same third column and the two outgoing labels in the same third row. Choose one label on each side other than their single intersection. They share neither row nor column, giving the forbidden old near-perfect detour. This proves the same bound of three usable cross ports. The finite check exhausts four-port choices including both orientations with three ports in one direction.

There are consequently at most $nt$ possible complementary cross slots and at most $t(t-1)$ complementary slots off the fixed auxiliary matching inside the lower right block. All $n^2$ complements have to fit. This proves the bound and its attainment for $n\ge3$. For $n=2$, eight nonconstant entries already require side at least three. Of the 24 placements of its four complements on the side-three cross ports, exactly two preserve the decision on every source. The capacity result assumes the retained old block and a single complement of every bit. Other placements, additional occurrences, and proof files for unchanged unpaired originals remain separate questions. [Capacity and physical checker](../experiments/check_the_capacity_of_complementary_matching_ports.py)

## Cost of emitting the signed input

Suppose the only input wires are the original positive permissions $Y=1-X$. The output vector of target positive permissions in either layout contains both $Y_{ij}$ and $1-Y_{ij}$ for every old cell. In an AND/OR circuit with shared NOTs the cost of *emitting this vector* is exactly $\lceil\log_2(n^2+1)\rceil$. The construction decodes the Hamming-weight levels using the shared inverter and returns both rails. For the lower bound, along a chain turning on one input at a time, an output drops on every one of its $n^2$ steps. With $b$ NOTs the chain splits into at most $2^b$ intervals on which all NOT outputs are constant. Adding the NOTs in topological order splits each existing interval at most once per gate. All final outputs are nondecreasing inside an interval. This lower concerns the output of the explicit signed projection, before running the positive-permission Hall circuit on the target. The two stages use at most $3+5$ NOTs in the tiny path example and $3+3$ in the packed example. The sums price the displayed composition. [Fischer's shared inverter](https://doi.org/10.1007/3-540-07407-4_9) · [Executable implementation](../experiments/signed_path_projection_into_known_matching_degrees.py)

The finite capacity suite found actual deficient detours for all 45,360 distinct four-port placements on side three. It checked 89,724 larger pairs of forbidden labels against the surviving cyclic matchings and 66,048 exact matching ranks in the triangular layout. The side-three proof has four pair clauses, 136,054 operations and SHA-256 `153b4d9314beaeb5489272f61ede915a1cd653a12ec0cfdf510c079ff9857d7b`. Its 36 deletions are all public-body clauses. The side-four triangular proof has four pairs and six constant-enabled singletons, 229,299 operations, and 64 public-body deletions.
