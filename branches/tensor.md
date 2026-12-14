# When the multilinear representative of an easy decision is hard

## Fixed-coordinate Boolean transfer

The grid control has large rank on every balanced named-input cut over every field. A companion nearly balanced decision also has large approximate real rank. Both have linear-size Boolean circuits on a fixed-scope, uniquely witnessed 3-SAT restriction. A four-layer reversible change of the input signs removes the grid interactions. An explicit expander gives a linear rank exponent before constant-depth recoding. Any transfer using this fixed-coordinate statistic needs an additional argument about preprocessing available to the decision circuit. [Proof and Boolean circuit controls](four-reversible-layers-erase-all-balanced-grid-ranks.md)

## Optimizing the affine input basis

The balanced trace $`\mathop{\mathrm{Tr}}\nolimits(x^7)`$ has a cubic Boolean representative. Every affine balanced cut has exponential signed rank even at fixed uniform prediction advantage. Its second derivative has a radical of dimension at most four, which bounds the fourth singular moment on arbitrary pairs of affine subspaces. With free affine gates, the forward nonlinear budget for polynomial rank has linear order. Field powering reduces the bit to a linear trace, and the sign-template SAT restriction has a direct polynomial-time witness algorithm. [Derivative calculation and degree-two boundary](a-balanced-decision-of-large-rank-in-every-affine-basis.md)

## Sharing within a two-state computation

Strict two-state deterministic evaluations allow arbitrary rereads and state-dependent addresses, with canonical circuits of size $`O(n^2/\log(2+n))`$ over every field. The order is sharp over fixed finite fields. Three-state scans and two-register weighted evaluations already implement the conditionally hard TENSOR-2READ representative below. A separate unconditional pair-sum example gives a reversible three-state prediction advantage over randomized two-state programs with sublinear early-exit layers. [Proof and checker](canonical-polynomials-of-strict-two-state-decisions.md)

## External input and question

**EXT-GRID**. OpenAI, *Paths, trees and grids separate Valiant's hierarchy*, November 24, 2026 release, main theorem, grid row. On the square grid with side length and edge alphabet both equal to $n$, the polynomial $Z$ below requires arithmetic circuit size $`n^{\Omega((\log n)^{1/12})}`$ over every field, even in the manuscript's degree-component border model. Here we use its consequence for ordinary division-free circuits with field constants. This project accepts the public preprint provisionally. [Authors' theorem and definitions](https://raw.githubusercontent.com/openai/math/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/intro.tex)

**EXT-PRICE**. The geometric instrument upstream of EXT-GRID is a compatible tensor price over any field for sites in any real Hilbert space. A shared $q$-valued index on a nonempty finite set of sites has price equal to normalized mean width times $`\log_2 q`$. A spectral point gives the price after logarithmic rescaling on each positive-diameter site set. For grid state sums one can place the two ends of each edge on opposite unit vectors on their own axis. Independent equality wires contribute additively. The same price compares all summands of a decomposition even when their balanced cuts vary. The manuscript works with linear maps at sites. Boolean multiplication modulo $`x_i^2=x_i`$ introduces overlaps between monomials as well as cancellations. Public preprint, November 24, 2026. [Price theorem](https://raw.githubusercontent.com/openai/math/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex) · [Application to balanced cuts](https://raw.githubusercontent.com/openai/math/main/preprints/Paths-trees-and-grids-separate-Valiants-hierarchy-November-24-2026/build/intro.tex)

For a Boolean predicate $f$, let $`L_f`$ denote its unique multilinear representative over the field in question. Existence and uniqueness follow by subset Möbius inversion, or by multilinear interpolation between 0 and 1 in each coordinate. Can small Boolean computations pay for the arithmetic circuit size of $`L_f`$? We give a negative conditional answer even under sharp width and occurrence restrictions. The reductions and upper bounds below are project derivations. Hrubeš had already established VNP-hardness of the multilinear representative for a monotone 2-CNF family without the present occurrence bound (Theorem 1, April 21, 2015). His Theorem 13 also treats edge-cover generating polynomials in characteristic two. Our derivation connects the recent quantitative grid bound to the simultaneous width-three and read-two constraints. Priority for that refinement is unassessed. [Hrubeš manuscript](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf)

## A hard lowest layer

For a loopless graph $G=(V,E)$ and $q$ labels per edge, introduce an input $`X_{v,a}`$ for each local tuple $`a\in[q]^{E(v)}`$. Test that each vertex table contains a 1. For every edge $uv$, test that some label occurs in a selected entry at both $u$ and $v$. Conjoin the tests to define $f$. The formula for an edge is an OR over labels of an AND of two ORs over entries. On grids there are no isolated vertices, so the vertex tests are redundant. Each entry occurs once per incident edge. The resulting monotone formula has unbounded-fan-in depth four, linear wire size in the total table length and read at most four.

Set $`k=|V|`$. Below Hamming weight $k$, $f=0$. At weight $k$ one entry must be selected per vertex and their labels must agree across every edge. Thus for a set $S$ of $k$ entries its multilinear coefficient is $`f(1_S)`$, since all proper-subset evaluations vanish. In particular

```math
 [L_f]_{k}=Z_{G,q}(X)=\sum_{b\in[q]^E}\prod_{v\in V}X_{v,b|_{E(v)}} .
```

Here brackets indicate homogeneous degree. For the EXT-GRID family, $k=n^2$ and the total table length is at most $n^6$. The ordinary degree-$`k`$ part of a size-$`s`$ circuit can be computed gate by gate by truncated convolution in $O((s+1)(k+1)^2)$ operations, irrespective of field size or formal degree at intermediate gates. This gives a superpolynomial conditional lower bound on $`L_f`$ even by retaining only its first nonzero homogeneous layer. Every Boolean extension agreeing with $f$ on weights at most $k$ has the same layer.

## Read-twice monotone 3-CNF

**TENSOR-2READ**. Assuming EXT-GRID, over every field there is a uniform polynomially constructible family of monotone CNFs of width at most three and at most two input occurrences per variable whose unique multilinear representatives have superpolynomial arithmetic circuit size. More precisely both input length and construction time are polynomial in $n$, and lift size is $`n^{\Omega((\log n)^{1/12})}`$.

**Independent-set extraction.** Form a conflict graph $H$ on table entries, joining distinct entries of the same table and entries of adjacent tables that disagree on their common grid edge. It is a simple graph of polynomial order and size. Independent sets of size $k$ are in weight-preserving bijection with edge labelings, where the weight of $u=(v,a)$ is the variable $`w_u=X_{v,a}`$. Thus their generating polynomial is $`Z_{G,q}`$.

For every $`u\in V(H)`$ make one clause with a private input $`z_u`$ and an input $`x_e`$ for each incident edge $e$, shared between its two endpoints. Write $`p_u,y_e`$ for complemented private and shared inputs. In these coordinates the multilinear representative is

```math
 B(p,y)=\sum_{S\subseteq V(H)}(-1)^{|S|} \prod_{u\in S}p_u\prod_{e:e\cap S\ne\emptyset}y_e.
```

Indeed, expand the product of clause indicators and replace repeated $`y_e^2`$ by $`y_e`$. Let $D$ be maximum degree. Substitute $`y_e=t`$ and $`p_u=-s w_u t^{D-\deg(u)}`$. The selected-set term becomes $`s^{|S|}w_S t^{D|S|-|E(H[S])|}`$. Hence extracting the coefficient of $`s^k t^{Dk}`$ produces the weighted independent $k$-set polynomial, in every characteristic, with no divisibility or interpolation assumptions. Coefficient propagation uses the finite algebra $`K[s,t]/(s^{k+1},t^{Dk+1})`$ with coefficients in $`K[w]`$. Naive convolution takes a polynomial factor in $`|H|+k+D`$ per gate. The formulas so far have read two but clauses of unbounded width.

**Splitting a clause.** With one bit per clause specifying membership in $S$, a shared input with complement value $a$ has interaction matrix

```math
 M(a)=\begin{pmatrix}1&a\\a&a\end{pmatrix}.
```

A private input at a clause multiplies the selected bit's signed activity by its complement value. Choose $`a\ne0,1`$. A path of two shared inputs of complement $a$, with one internal clause carrying the private complement $1/a$, has interaction

```math
 M(a)\mathop{\mathrm{diag}}\nolimits(1,-1/a)M(a)=(1-a)\mathop{\mathrm{diag}}\nolimits(1,-a).
```

The internal clause has width three. Replace the clause for $u$ by $`r=\max(1,\deg u)`$ copies along a path and distribute its incident original inputs one per copy. Link consecutive copies by the displayed two-edge gadget. Give one endpoint the private complement $`p_u a^{1-r}`$. Every copy has at most three inputs, including the endpoint marker. Original shared inputs and connector inputs each occur twice, and all private inputs occur once. This is a monotone CNF on independent Boolean inputs before the substitutions. Its size is linear in $`|V(H)|+|E(H)|`$.

Summing out the internal clauses forces every copy along a path to have the same selection bit. The factor independent of that bit is $`(1-a)^{r-1}`$. For the selected state the $r$ signed copy activities, $r-1$ connector ratios and private marker multiply to $`(-1)^r(-a)^{r-1}p_u a^{1-r}=-p_u`$, as required. After dividing by the product of the nonzero constant factors we recover $B$. Over the two-element field work in its degree-two extension for this reduction. Any circuit over the base field would work over the extension, where EXT-GRID still applies. All substitutions, coefficient-extraction costs and circuit simulations have polynomial overhead in $n$ and are linear in the gate count of the hypothetical lift up to that factor. Absorbing polynomial losses preserves the asserted asymptotic exponent. All non-Boolean substitutions take place *after* taking the multilinear representative.

**Sharp adjacent easy cases.** With a read-once formula, the two children of each binary gate use disjoint variables, so AND as multiplication and OR as $a+b-ab$ preserve multilinearity inductively. For width-two read-twice CNF, the bipartite incidence graph has degree at most two on both sides. Each component is a path or cycle. Interpolation gives
```math
 L_f(x)=\sum_{b}f(b)\prod_{i:b_i=1}x_i\prod_{i:b_i=0}(1-x_i).
```
Process the component in incidence order, storing the two possibilities for its last bit and multiplying each clause factor once its arguments are present. For a cycle fix the first bit, run both cases and sum. Distinct components multiply. This gives a linear-size arithmetic circuit over any field. Repeated literals within a monotone clause can first be deduplicated.

## Consequences for the search

Read-once composition gives an exact positive transfer. One more occurrence per variable suffices for a formal obstruction, even in sparse positive formulas of bounded width and depth two. Every constructed CNF has a direct linear-size arithmetic representative obtained by multiplying the usual arithmetized clauses. Only passing to the unique multilinear representative can incur the hard lower bound shown here. The CNFs themselves can be evaluated in linear time. A Boolean lower bound from Euclidean prices would therefore have to control all economical representatives in the Boolean ideal coset, or measure a computation without charging for extraction of the canonical coefficients. Our restriction does not show that every Boolean invariant based on tensors fails.

A concrete positive objective is to find a finite polynomial-size collection of substitutions annihilating all off-cube representative errors but retaining a hard scalar or tensor. Ordinary scalar evaluations through a field at $`x_i^2=x_i`$ force $`x_i\in\{0,1\}`$. Simultaneous matrix evaluations permit nontrivial commuting projections, but those are simultaneously diagonalizable with joint eigenspaces labeled by Boolean points. Indeed each projector splits the space into image and kernel, and all other commuting projectors preserve the two summands. A $d$-dimensional representation therefore inspects at most $d$ Boolean assignments. This rules out free compression of all coefficient information by commuting exact matrix evaluations. A transfer through a more economical *selected* family of statistics would need to justify why those particular evaluations retain a hard quantity.

## Targeted checks

Run `python3 experiments/tensor_read_twice.py`. On the single-edge, two-label instance, the script checks all 4,096 selected-clause subsets in the split CNF. The extracted numerator is exactly 16 times the two compatible monomials. The script separately evaluates the connector in the four-element field, including its nonzero normalization. The computational check concerns this small witness. The reduction above supplies the general argument.

## Can adaptive SAT restrictions recover a scalar?

**TENSOR-ADAPT** (unconditional query bound). Let $A$ be a finite set of $N$ encodings of length $m$, and let $`c_x`$ be a known nonzero scalar in a field for every $x$ in $A$. Access a hidden Boolean filter $h$ through adaptive existential queries. Query $j$ asks whether some witness makes a verifier accept. On each run the verifier may read up to $`t_j`$ values of $h$, choose addresses adaptively, negate answers, and use arbitrary additional constraints. The outer deterministic algorithm may choose its next query from all past replies. An ordinary direct read is a query of cost one. A correct computation of the exact scalar $`\sum_{x\in A}c_x h(x)`$ has worst-case total query cost $`\sum_j t_j\ge N`$.

Start with every value unassigned, restricting $h$ to zero outside $A$. If a completion and query witness exist that make the verifier accept, answer yes and fix the previously unset bits observed on that single run. Every future completion gives the same run on this witness. If no such pair exists, answer no, which is true of every remaining completion. Induction fixes at most the sum of probe bounds and keeps every previous answer true. Below budget $N$ some $`u\in A`$ remains unset. Set all unspecified bits to zero, then compare with the completion that flips only $u$. Both give the transcript, and their scalars differ by $`c_u`$. In this proof the two final predicates have at most $`1+\sum_j t_j`$ positive entries. A disjunction of equality tests gives circuits of size $`O(m(1+\sum_j t_j))`$ for both. Thus for every fixed polynomial budget in $m$ and exponentially many nonzero coefficients the obstruction already has polynomial-size hidden circuits. Giving their descriptions to the algorithm is a different access model. The proof includes exact parity and any number of rounds with the stated total bound. Randomized bounded-error procedures and nested quantified queries are outside the statement. Classical oracle separations for parity concern more general alternation and motivate this test. [Cai, 1987](https://www.sciencedirect.com/science/article/abs/pii/0020019087900366)

Take $A$ to be all edge labelings of the grid. Fix all table weights to one and allow an additional hidden filter on admissible labelings. Each labeling has nonzero unit weight in every field. Even adaptive SAT decisions concerning correlated tuples of labelings then need at least $`q^{|E|}`$ total probes in the worst case to return the filtered scalar. This is an obstruction to a proposed *generic* decision-to-value reconstruction. The original state sum has product-form local weights available to the algorithm. The proof leaves open methods exploiting that description, including syntactic algebraic transformations.

There is a positive boundary for a promised sparse filter. If at most $K$ encodings are accepted, search their binary prefix tree, querying existence of an accepted extension at each visited node. There are at most $Km$ internal nodes with an accepted extension. Querying both children of each and testing the root takes at most $2Km+1$ existential queries with one filter lookup per verifier run. Enumerating the accepting leaves computes any explicitly evaluable weighted scalar exactly. In the grid application this uses polynomially many decisions when only polynomially many witnesses survive the restrictions. To assemble the full *formal* grid sum from such sparse evaluations via a linear combination of monomial masks needs at least $`q^{|E|}/K`$ summands: each masked sum contains at most $K$ distinct monomials and the grid has one distinct monomial per labeling. A useful remaining target is a succinct, nonlinear combination exploiting the visible local tables, with a charge for the arithmetic size of every intermediate operation.

## Does weighted parity retain existence?

A binary-extension product weight distinguishes even-witness YES from empty with inverse-polynomial probability at field order $`\Omega(n/\log n)`$. A hidden opposition matching gives the converse for classical and coherent adaptive evaluation access. The appropriate statistic at larger field order is the nonzero flag. Its uniform quantum prediction is SAT-equivalent, while exact average scalar prediction yields parity-P in BQP. [Field-order theorem and score reduction](field-size-for-product-queries-to-sat-witnesses.md)

## What if the scalar is an extremal witness cost?

**TENSOR-TROP**. For the same family of explicit read-twice 3-CNFs $f$ consider the polynomial recording satisfying supports with unit coefficients,
```math
 R_f(X)=\sum_{S:f(1_S)=1}\prod_{i\in S}X_i .
```
Conditional on EXT-GRID, $`R_f`$ has the superpolynomial arithmetic lower bound of TENSOR-2READ. Unconditionally, every rational linear objective on its monomial exponents has a polynomial-time computable exact minimum, even after arbitrarily fixing Boolean inputs and presenting the remaining costs in binary. In particular, one can extract an optimal monomial using the visible syntax of the formula. The polynomial and its tropicalization thus have very different complexity under their respective models.

For $N$ inputs, the interpolation identity gives
```math
 L_f(x)=\prod_i(1-x_i)\ R_f\big((x_i/(1-x_i))_{i=1}^N\big).
```
To simulate this without division, replace $`x_i`$ by $`s x_i`$ everywhere and compute modulo $`s^{N+1}`$. Each denominator has constant term one and its inverse truncates to a geometric series. The result before truncation is $`L_f(sx)`$, of degree at most $N$ in $s$. Sum its recovered coefficients to obtain the circuit output $`L_f(x)`$ over any field. The overhead is polynomial per gate, so TENSOR-2READ applies.

For minimization, first include forced inputs, exclude forbidden inputs and include every available negative-cost input, since satisfying assignments are upward closed. Carry their total cost as a constant. On the residual set of uncovered clauses, each other input can cover zero, one or two clauses. Discard those covering zero. An uncovered clause with no incident input is infeasible. Write $`d_u`$ for the cheapest remaining input covering clause $u$. An input $e$ covering two distinct clauses $u,v$ can save $`d_u+d_v-c_e`$ relative to choosing separately. The optimum residual cost is the sum of all $`d_u`$ less the maximum total saving of a matching of such pairs. To prove this, assign each clause in any cover to one of its selected inputs. Those assigned two clauses form a matching and every singly assigned clause costs at least its $`d_u`$. Nonnegative prices permit dropping unassigned inputs. Conversely select the matching inputs and then the cheapest input for each unmatched clause, paying for repeated selections only once. These two inequalities give equality. Rational costs can be scaled to integers with polynomial total bit length. Maximum-weight matching runs in polynomial time. [Edmonds, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

This calculation also permits deterministic lexicographic tie breaking by perturbing integer weights with distinct powers of two using $O(N)$ extra bits. Isolating a single canonical witness by this method remains easy on this hard-polynomial family. A general technique that recovers formal arithmetic hardness from such extremal costs would have to account for the resource gap between symbolic polynomial circuits and the Boolean matching algorithm.

The same positive algorithm lists the first $K$ monomials in increasing perturbed cost using $O(1+KN)$ matching calls and a priority queue. For a subcube with minimizing assignment $b$, partition its remaining assignments by the first unfixed bit at which they differ from $b$. These at most $N$ children are disjoint subcubes. Insert their feasible minima. Removing the least-cost queue entry and splitting its subcube again emits monomials in sorted order. Thus polynomially many leading witnesses are accessible even when the formal support polynomial has the conditional lower bound. Computing the multiplicity of an extensively tied optimum would require a separate argument.
