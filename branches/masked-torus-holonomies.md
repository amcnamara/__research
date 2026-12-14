# Two loop observables detect the classical error in a masked clause box

In the masked metric reduction a product is imposed by the vertex equations of a square torus of side $k$. There is a collective test for the correctness of its decoded product under a quantum realization with central wire shares. It uses just two products of $k$ edge observables. There is also an explicit realization on every raw word that passes all the printed pair tests with two qubits and shared classical randomness. Its two loop observables anticommute in every failed product box. [Masked reduction and the exact pair table](masked-clause-cut-laws.md)

## Measuring the topological obstruction

Use finite-dimensional Hermitian involutions to encode bits by their signs. Assume that all share observables commute with every share and edge observable. In each star assume its four edge observables commute and their product is the sign $`Q_v`$ of the specified vertex charge, computed from that star's shares. These hypotheses allow arbitrary noncommutation between distant edges. Write $`\tau`$ for normalized trace and $`\|X\|_2^2=\tau(X^*X)`$. The same conclusions hold under a classical mixture of such realizations by averaging the squared norms.

Pass to the dual torus cellulation, labeling a dual edge by the primal edge observable it crosses. Reverse traversal uses the inverse observable, which equals the same involution. The ordered product around the dual face of $v$ is exactly $`Q_v`$. All these face products are central. Choose a dual basepoint, and let $H,V$ be the ordered transports around its straight horizontal and vertical circuits. Then
```math
             HVH^{-1}V^{-1}=\prod_v Q_v .
```
To see this, cut the dual torus at those circuits into a $k$-by-$`k`$ square. One can replace a path following the bottom and right sides of one cell by the path following its left and top sides at cost $`Q_v`$. The surrounding path factors conjugate that cost, and centrality removes the conjugation. Move the bottom-then-right path to the left-then-top path by interchanging its $k$ horizontal and $k$ vertical steps. Every cell is crossed once. Periodicity identifies opposite sides with identical ordered edge words, giving the claimed relation. Sign charges are self-inverse, so the choice of face orientation gives the same product.

Jointly measuring the shares yields classical parities $a,b,h$ for the first box and $h,c$ for the second. In the first box $`\prod_v Q_v=(-1)^{ab+h}`$ and in the second it equals $`(-1)^{hc}`$. For either product the actual error probability is therefore
```math
               \Pr[\text{wrong product}]
                      = \tfrac14\|HV-VH\|_2^2 .
```
Indeed $`HV-VH=(\prod_v Q_v-I)VH`$, and the bad projector is $`(I-\prod_v Q_v)/2`$. The two length-$`k`$ loop transports may require complex phases and need not themselves be Hermitian.

Let $m$ count the old clauses, each with its two boxes. A failed clause forces at least one wrong product for every value of its intermediate share parity. Thus if on each YES a uniform efficient constructor has
```math
               \tfrac14\sum_{\text{boxes}}\|HV-VH\|_2^2
                              \le (\gamma-\delta)m ,
```
measuring all commuting source shares from the normalized trace and reading their parities yields expected raw loss at most $`(\gamma-\delta)m`$. The probability of beating the $`\gamma m`$ soundness threshold is at least $`\delta/\gamma`$. Sampling and direct classical verification suffice when $`\delta`$ is inverse polynomial, provided the realization, normalized trace and share measurements are uniformly implementable with adequately small total error. This would put the corresponding perfect-completeness gap-SAT source in BQP and hence imply P=NP under the external premise P=BQP. This sufficient test requires control only of the two noncontractible loop products per box in a locally exact realization. Constructing such low-error realizations on every YES is open.

## An exact contextual realization on every input word

Fix any old Boolean word, share its bits and any chosen intermediate bits uniformly given their parities, and condition on the resulting classical shares. Each box has a specified binary charge vector $q$. For even total charge scalar signs solving all star equations can be found on a spanning tree. For odd total charge use the following two-qubit construction. On $`K_{3,3}`$ take the entries of the array
```math
 \begin{pmatrix}
 X\otimes I & I\otimes X & X\otimes X\\[0pt]
 I\otimes Z & Z\otimes I & Z\otimes Z\\[0pt]
 X\otimes Z & Z\otimes X & Y\otimes Y
 \end{pmatrix}.
```
They commute in each row and column. The three row products and the first two column products are $+I$; the final column product is $-I$, by Pauli multiplication. Route each entry along its own path between the corresponding branch vertices in the torus. Each internal path vertex sees the same involution twice. Put the identity on unused edges. This supplies exactly one negative vertex. Multiplying edges by scalar signs solving the even difference of charges between that vertex and $q$ realizes $q$ itself.

Here is one explicit subdivision on $`C_4\mathbin\square C_4`$, with coordinates written as two digits. The row branches are 31, 33, 11 and the column branches are 21, 23, 03. The nine paths in row-major array order are
```math
\begin{array}{lll}
 31,21 &31,30,20,23 &31,01,02,03\\[0pt]
 33,32,22,21 &33,23 &33,03\\[0pt]
 11,21 &11,12,13,23 &11,10,00,03 .
\end{array}
```
Their interiors are disjoint. To use side $`k\ge4`$, retain rows and columns with coordinates $0,1,2,3$ and replace each wrap step between $3$ and $0$ by the path going through $`4,\ldots,k-1`$. The intervening horizontal and vertical strips introduce no intersections between these paths: long horizontal steps have fixed first coordinate at most three, and long vertical steps have fixed second coordinate at most three.

Independently multiply all signs in each box by a uniform binary circulation of that box. This is implementable by sampling free non-tree edges. For fixed shares the induced group of sign translations on the edges at one or two prescribed vertices acts transitively on the legal joint assignments there, subject to their common edge. Indeed the difference of any two legal assignments has even parity at the specified vertices. The torus off those vertices is connected, so the partial difference extends to a full circulation by solving the remaining incidence equations. The missing cases with just an edge, a scalar share, or a sum of tuple events follow by projection.

At a star, take the simultaneous spectral projectors of its four commuting edges. A named local event is its corresponding sum of projectors, taking account of the classical shares, and a common edge observable agrees at both ends. At two distinct stars write $`P_x,P_y`$ for tuple projectors. The numbers $`\tau(P_xP_y)`$ are nonnegative and sum to one, even when some observables across stars fail to commute. Inconsistent copies of a common edge give zero by orthogonality. Circulation averaging permutes all remaining pairs transitively, so each receives the same mass as in the printed chart. Stars in separate boxes are twirled independently. All boxes can reuse the same two-qubit space: averaging a single complete star projector over its local translations gives a scalar multiple of the identity. Averaging the masked shares now gives exactly the target mean and the target pair moments for **all** labels, since each pair exposes fewer than $k$ shares of a wire. With the same projector on coincident locations the zero-distance quotient is respected up to equality on the ensemble support.

Equivalently, for each classical seed give two parties a maximally entangled state of local dimension four. For requested labels they measure the projector and its transpose on their respective halves. The joint one-one probability is the normalized trace product above and every same-label query agrees. All labels of any one tested star obey its Boolean algebra exactly. At the same time all raw shares are central classical bits and their joint measurement decodes the originally prescribed old word. The realization is efficient even when that word fails every chosen product test. In precisely the odd-charge boxes the two loop transports anticommute in every seed, giving squared commutator norm four. Thus low local measurement error, exact agreement on copies, and even global commutation of the raw shares leave the collective loop-error test open.

The classical ensemble itself has a polynomial-size equal-weight implementation. Use the two independent compressed seeds for the share projections and the cycle translations at every two requested hosts. Their linear parts are independent of the word, the charges and the Pauli paths. For any fixed shares, preserving the uniform cycle-translation image preserves the transitive averaging argument. Then preserving the local share images gives the same final pair moments. The $O(N^4)$ equal-probability seeds yield projectors in an explicit direct sum of dimension $O(N^4)$, with the ordinary normalized trace on the entire space. This works for the prescribed word on NO as well. [Deterministic construction of the two short seeds](short-masked-cut-encodings.md)

One may additionally translate the routed subdivision by one uniform torus offset before solving the scalar charge difference, using the same offset in all boxes. The nine paths contain $O(k)$ vertices, even after stretching. At a star outside these paths every edge is scalar in the seed's two-qubit block, so its tuple-event projector is scalar too. Hence for any fixed pair of named sign observables the squared normalized commutator is $O(1/k)$: it is at most four in every block and can be nonzero only when one specified host lies on the shifted support. Share labels commute identically. The within-star commutators are still zero. Including the $k^2$ offsets in the equal-weight direct sum gives dimension $O(k^2N^4)$. Nevertheless the noncontractible loop commutator has squared norm exactly four on a failed box in every block. Small commutators for individual pairs alone therefore allow the full raw error.

## Exact access threshold for a hidden encoder sample

Consider a different access model on YES. Fix an unknown satisfying word and choose one complete classical encoding from its exact encoder. Give a quantum algorithm the ordinary bit-query oracle for the chosen encoding, reusing that encoding for all its queries. After $t$ quantum queries, amplitudes before measurement are multilinear polynomials of degree at most $t$ in the oracle bits (each bit query uses projectors for its two possible answers). Acceptance probabilities have degree at most $2t$ after multilinearization. Intermediate measurements and independent random bits can be purified. Whenever $`2t\lt k`$, expectation of each monomial depends on the joint law of fewer than $k$ labels; this law is identical for every satisfying word. Thus every measurement outcome has the same probability under any two hidden satisfying words in this query regime. This is an information statement about the hidden sample, even for algorithms given the formula and the entire common metric.

For a chosen raw variable whose value differs between two satisfying words, $`\lceil k/2\rceil`$ queries suffice to identify its value with certainty. Compute the XOR of each pair of share bits with one phase query in a superposition of their two addresses, distinguishing the symmetric and antisymmetric outcomes, and read the last bit directly for odd $k$. XOR these results. Classically the local-law identity gives the corresponding threshold of $k$ queries, including adaptive ones by conditioning on each transcript. These access bounds concern identification of the particular encoded witness. A SAT solver can use any satisfying word.

The checker verified 1,872 loop commutator identities at every basepoint on sides 4, 5, 7 and 12, with both total charge signs and varied edge gauges. For side four it computed the star spectral projectors as exact Pauli sums and compared 6,656 joint atom probabilities after circulation averaging. [Exact routing, loop, and trace controls](../experiments/masked_torus_holonomies.py)
