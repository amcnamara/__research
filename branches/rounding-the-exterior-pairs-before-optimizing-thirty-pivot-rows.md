# Rounding the exterior pairs before optimizing thirty pivot rows

Consider a nonempty signed proper 3-CNF with \(s\) clauses, one designated pivot in each clause, and 15 occurrences of each sign at every pivot. Suppose the 60 exterior sites in each pivot's rows are distinct. If every exterior site occurs at most **890,378** times and the old clause incidence graph has girth greater than 32,774, a deterministic polynomial-time algorithm returns a word losing strictly fewer than \(3s/32\) clauses. Both five-row junction printers admit a complete word with this same loss. The designation can be supplied in the input. A signed-clause recognition rule below also runs on anonymous prints. Shorter girth suffices at lower degrees, and direct covariance checks allow additional graphs with short cycles.

This is a constructive restriction of the connected high-girth SAT reduction at 30 occurrences per pivot. That reduction bounds exterior occurrence by a much larger constant and allows the algorithm to know the pivot shore. At **890,379** a single draw from every fixed-radius symmetric radial Gaussian rule of the kind analyzed here already has exponentially small probability of passing on a family with perfect assignments. This upper boundary is for independently seeded draws from these rules. The complexity of constructing a passing word on all reduced YES inputs remains open. [Degree-30 reduction](gap-hardness-at-thirty-occurrences-on-the-repair-shore.md) · [High-girth version](growing-incidence-girth-at-the-hard-repair-shore.md)

## The exterior edge sets the price of a pivot choice

Let the exterior graph have edge \(uv\) for the two exterior literals of a clause. Give this edge transport \(t_{uv}=-\sigma_u\sigma_v\), where a positive literal has sign \(+1\). Write \(D\ge2\) for an upper bound on exterior occurrence. Pad deficient real vertices to degree \(D\) by private infinite trees with positive transport. For radial coefficients \(a_0,\ldots,a_R\), draw independent standard normals \(g_w\) at the sites and form at real \(u\)
\[
 Z_u=\sum_{d(u,w)\le R}a_{d(u,w)}t(u,w)g_w .
\]
Here \(t(u,w)\) is the transport along the unique local path. The signs of \(Z_u\) give the exterior bits. On a tree a change of site gauges removes all transports locally. For an edge the two literal fields therefore have correlation \(-\gamma\), where \(\gamma\) is the adjacent correlation for the unsigned field with the same profile. The Gaussian angle formula gives
\[
   p=\Pr[\text{both exterior literals false}]
     =\tfrac14-\tfrac1{2\pi}\arcsin\gamma .
\]

Old incidence girth \(>4R+6\) suffices. A radius-\((R+1)\) exterior ball containing an edge's two radius-\(R\) balls can have an extra edge only if a cycle has at most \(2R+3\) exterior edges. Replacing each edge on that cycle by its clause gives twice the length in the old incidence graph. Two radius-\(R\) balls at endpoints of *different* edges of the same pivot cannot intersect either. Such an intersection would give an exterior route of length at most \(2R\) between the endpoints. The incidence route between their two clause nodes avoids the pivot and has length at most \(4R+2\), while the path through the pivot has length two. The resulting cycle violates the girth condition. The artificial branches create no additional connections.

Consequently the thirty critical-pair indicators of that pivot are independent. Given the exterior word, count the critical pairs at the fifteen positive and fifteen negative rows. Choosing the pivot bit incurs exactly the smaller count. The expected loss per row is therefore
\[
 h_{15}(p)=\frac1{30}\sum_{j=1}^{15}
             \Pr[\operatorname{Bin}(15,p)\ge j]^2 .
\]
This polynomial is strictly increasing for \(0<p<1\). Linearity of expectation sums it over all pivots even though distinct pivots can share exterior sites. The checked implementation also accepts a common lower bound on the magnitude of negative within-edge correlations, with zero cross-edge covariances at each star. Joint Gaussian independence and a monotone Bernoulli coupling give the same upper price. [Previous fair-exterior price](independent-site-repair-of-the-mixed-clause-gram.md)

## The last degree and an integer filter attaining it

On the \(D\)-regular tree put \(f(w)=a_{d(o,w)}\) and let \(A\) be adjacency. For a neighbor \(v\) of \(o\), \(\gamma=\langle f,Af\rangle/(D\|f\|^2)\). Indeed the sum of the \(D\) translated radial profiles over neighbors agrees with \(Af\) on each shell. Direct each edge toward a fixed end. Each vertex has one parent and \(b=D-1\) children. Cauchy–Schwarz on parent/child products gives \(|\langle f,Af\rangle|\le2\sqrt b\|f\|^2\). The bound is approached by increasingly long radial filters. The following parabolic calculation with the unrounded \(t=1/\sqrt b\) proves this directly. Related Gaussian-wave approximations on regular trees are due to Csóka, Gerencsér, Harangi and Virág. [Primary paper](https://arxiv.org/abs/1305.3977)

The best limiting probability is \(p_D=1/4-\arcsin(1/\sqrt D)/\pi\), from the double-angle identity. Write \(p_*\) for the unique root \(h_{15}(p_*)=3/32\), so that \(D_*=1/\sin^2(\pi(1/4-p_*))\). The root is between \(249662663805308096655/10^{21}\) and that value plus \(10^{-21}\). The continuous crossing is approximately \(890378.23248\). The exact signed enclosures below give the integer distinction. A positive entry means an excess over the verifier cutoff.

| Exterior degree | Profile | \(\lfloor 10^{13}(h_{15}-3/32)\rfloor\) |
|---:|:---|---:|
| 890,378 | Limiting regular tree | −202 |
| 890,379 | Limiting regular tree | 663 |
| 890,378 | Finite radius 4,096 | 257 |
| 890,378 | Finite radius 8,192 | −87 |

For radius one take \(a_1=1\), \(a_0=2^{-48}\lfloor2^{48}\sqrt D\rfloor\). Then \(\gamma=2a_0/(a_0^2+D)\). This already passes at \(D=222594\). For an even radius \(R\ge2\) let \(N=R+1\), \(g_j=j(N-j)\) and \(t=2^{-48}\lfloor 2^{48}/\sqrt b\rfloor\). With
\[
 a_0=0,\qquad a_j=g_j b^{-\lfloor j/2\rfloor} t^{j\bmod 2},\qquad
 \gamma_R=\frac{4bt}{D(1+bt^2)}
              \left(1-\frac5{(R+1)^2+1}\right)
\]
all filter coefficients are rational. To verify the price, the size of shell \(j\ge1\) is \(D b^{j-1}\). Adjacent shell contributions count twice in the adjacency form. Reflection \(j\mapsto N-j\) exchanges even and odd squared masses of \(g_j\). The identities \(\sum_{j=1}^{N-1}g_j^2=N(N^4-1)/30\) and \(\sum_{j=1}^N(g_j-g_{j-1})^2=N(N^2-1)/3\) give the displayed factor. The dyadic correction relative to \(2\sqrt b/D\) is \(2\alpha/(1+\alpha^2)\), \(\alpha=t\sqrt b\). For \(2\le D\le890378\), \(1-\alpha<2^{-38}\) and this correction exceeds \(1-2^{-76}\). Since \(2\sqrt{D-1}/D\) decreases with \(D\), the endpoint lower bound with this correction proves the radius-8,192 result at *every* smaller degree. The constructor tests increasing radii for a cheaper passing filter.

The checker brackets \(\pi\) by Machin's formula using alternating rational arctangent sums. It brackets \(\arcsin\) by 26 positive terms with a geometric tail, rounds the resulting critical probabilities outwards, and prices the binomial tails exactly. Independent integer adjacent-shell dot products verify all profile identities used in the code. [Endpoint and covariance checks](../experiments/check_exterior_pair_waves_before_pivot_repair.py)

There is also a necessary degree for achieving a specified NO loss. Suppose a family has growing old girth, fixed exterior cap \(D\), and optimum at least \((\mu-\epsilon)s\), where \(\mu=h_{15}(1/4)\). Apply a sufficiently long finite filter on every sufficiently large instance, then take the limiting radius at fixed \(D\). This gives \(\mu-\epsilon\le h_{15}(p_D)\). In particular the pure NO guarantee in the high-girth reduction at \(\epsilon=77/2^{25}\) requires **\(D\ge4,011,054,096\)** on every sufficiently large member. The floors of \(10^{20}[h_{15}(p_D)-(\mu-\epsilon)]\) at the preceding integer and at this one are \(-24942\) and \(3663\). These bounds concern the loss of every word on a NO source and use no complexity premise.

More generally \(h'_{15}(1/4)=16450166124840233/36028797018963968\), by differentiating the binomial upper tails. Thus
\[
  \mu-h_{15}(p_D)=\frac{h'_{15}(1/4)}{\pi\sqrt D}+O(D^{-1}).
\]
As \(\epsilon\to0\), any such sequence of increasing-girth families must have \(\liminf\epsilon^2D(\epsilon)\ge(h'_{15}(1/4)/\pi)^2=0.0211223\ldots\).

## Returning one complete word

Only real sites reached by depth \(R\) have to be visited. At real site \(v\) of degree \(d_v\), the private artificial sphere at depth \(h\) contains \(m=(D-d_v)b^{h-1}\) normals. All carry the same signed coefficient as seen from a fixed real root. The same sphere must be shared when it appears in multiple fields. Write \(m=\sum_i w_i^2\) by using each digit in its base-four expansion as copies of a power-of-two weight. A single shared list of normal labels, weighted by the integers \(w_i\), has the required variance and all cross covariances. The implementation also takes out the common square factor from \(b^{h-1}\). It clears denominators of the radial coefficients by a common positive integer.

For a pivot, collect every seed label in its sixty forms and require distinct colors in that union. Greedy coloring has a bound \(C=C(D,R)\). Each label occurs in at most a bounded ball of real forms, each such form participates in at most \(D\) pivots, and each pivot has a bounded union size. Replace labels of the same color by a common coordinate. Under \(C\) independent normals the whole local joint law of each pivot is preserved. The expectation computed above guarantees an open sign chamber which passes. With integer coefficient height at most \(H=H(D,R)\), that chamber contains an integer vector in the box of radius \((C+1)!H^C\). Scale its defining inequalities to signed dot product at least one, minimize an upper bound on the coordinate magnitudes, and use Cramer's rule at a vertex of this linear program in \(C+1\) variables. Clearing the determinant gives the stated box. Try integer vectors, optimize each pivot and score the original rows. Enumeration ends on a strict pass. For fixed \(D,R\) the box is constant in input size, with potentially enormous constants. The calculation at degree 890,378 uses the shell recurrence. The largest literal graph test is specified below. [Integer-chamber lemma](the-minimum-gaussian-radius-for-the-ordinary-clause-cutoff.md) · [Constructor](../experiments/exterior_pair_waves_before_pivot_repair.py)

The input can supply its pivot names. From clauses alone the implementation also recognizes a shore whenever every row has one or two candidates of signed multiplicity \(15+15\) and the forced singleton and binary exact-one equations admit a solution passing the structural checks. In high-girth sources the sixty-distinct-sites condition follows from pair-linearity for every such solution. Inputs with three ambiguous candidates can use the supplied designation. The native entry point recovers the old clauses, uses the actual received names, chooses all private bits, and rescans the microscopic clauses. Optional opposite pairs in the reduction with two fresh sites per pair allow opposite values at those sites to satisfy both rows, preserving the old unpaired loss. [Signed printer recovery](../experiments/recovering_signed_five_row_paths.py) · [Pointwise native section](local-degree-transfer-for-five-row-source-loss.md)

## A perfect family above the radial boundary

For any fixed \(D\ge890379\), use 30 base sites \(A_j\), 30 sites \(B_j\), and \(D\) pivots \(C_i\). Include every row \((C_i,A_j,B_j)\) on these indices. Give the pivot its two signs on the first and last fifteen indices and give every \(A_j\) its positive sign. All \(A\) sites equal to one give a perfect assignment. Finite connected covers of the old incidence graph preserve these roles and degrees and can have arbitrarily large girth. For a direct existence proof, give each base undirected edge its own formal generator with inverse on the reverse orientation. On the ball of reduced words of length at most \(g\), extend each partial right translation by a generator to a permutation. Each nonempty reduced word of length at most \(g\) then moves the empty word under the respective product. Use the *regular action* of the finite group generated by these permutations as the covering fiber. A nonbacktracking closed walk of length at most \(g\) would give the identity product, which was excluded. Any connected component is still a cover of the connected base. Girth tends to infinity and so does its size.

Fix a finite-radius transported radial rule with independent real site normals and nonzero variance. At large enough girth it has mean loss \(h_{15}(p)s\) with \(p\ge p_D\). The mean exceeds the cutoff by a fixed positive fraction. Each seed influences only a bounded number of exterior bits and pivot choices, since \(D,R\) are fixed. The number of seeds is \(O(s)\). Bounded differences gives probability \(\exp[-\Omega_{D,R}(s)]\) of producing a strict pass even after optimal pivot choices. A union bound allows polynomially many draws or a polynomial menu with uniformly bounded radii. The integer chamber search above changes the global seed law when it reuses colors, and its guarantee uses the within-star expectation on the constructive side.

In the explicit short-cycle control the exterior graph consists of thirty signed \(K_{2,D}\) layers tied together by the pivots. Both constant exterior words, even after optimizing the pivots, lose four clauses per pivot. Some exterior four-cycles have inconsistent product of transports. At \(D=109\) the constructor loses 566 of 6,540 old rows, with 557 and 559 losses on the independently shuffled and signed bare and decorated prints. The different names and traversal orders can select different passing chambers. Across the degree-five and degree-109 controls the checker scores 300,960 microscopic rows, alongside 36,600 literal covariance comparisons and a graph with two dependent critical pairs that the constructor rejects. [Reproducible controls](../experiments/check_exterior_pair_waves_before_pivot_repair.py)
