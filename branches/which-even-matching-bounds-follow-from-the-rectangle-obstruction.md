# Which even matching bounds follow from the rectangle obstruction?

**Result for the cubic audit.** The [November 2026 preprint by Riis, version one, Lemma 14.1](https://arxiv.org/pdf/2611.07280v1#page=62) already supplies linear degree on some dense even matching instances over a field of characteristic two. Its size definition charges full coefficient lists including zeros. Below, random restrictions give lower bounds for the number of **nonzero monomial occurrences**. The [cubic construction](cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md) and its [independent audit](what-the-cubic-matching-transfer-costs-on-formal-literals.md) retain the strongest guarantee here.

Let $N$ count vertices and $M$ edges. These are existence bounds for graphs with even $N$. Allow arbitrary earlier lines in a binary linear combination, and multiplication by a single variable. A refutation ends in $1$. No extension variables are allowed in this table.

| Input to polynomial calculus | Maximum valency | Edge count | Lower bound on sparse size |
| --- | --- | --- | --- |
| Complete bipartite, row and column sums with Booleanity and collisions, one variable per edge | $`\Theta(N)`$ | $`\Theta(N^2)`$ | $`\exp(\Omega(N))`$ |
| Complete bipartite, literal vertex indicators, formal positive and negative variables | $`\Theta(N)`$ | $`\Theta(N^2)`$ | $`\exp(\Omega(\sqrt N))`$ |
| Connected simple cubic, literal vertex indicators and both signs, matching deficit two vertices | $3$ | $`3N/2`$ | $`\exp(\Omega(N))`$ |

The first two rows follow here from the rectangle lemma on different sequences of rectangles. The last row uses the separate construction. [Austrin and Risse, §6.3](https://theoretics.episciences.org/9848/pdf#page=38), ask about exponential refutation size for graphs of even order. Their [pp. 10–13](https://theoretics.episciences.org/9848/pdf#page=10) include formal complement variables, field equations for both signs, and their linear relations. The first row omits those variables. The second gives a stretched exponential in vertex count. Only the last gives an exponential in the number of vertices or edges with those literal rules. Establishing this comparison does not establish historical priority.

## What is already known

Write $`B_{r,m}`$ for Riis’s rectangular system. It has a Boolean variable for each edge of $`K_{r,m}`$, sums equal to one at every vertex and pair products zero for distinct incident edges. Work in characteristic two. Let $`q=2^a`$ divide $`m-r`$, with $`1\le r\le m`$. The rectangle lemma excludes a formal ordinary polynomial calculus refutation in degree $D$ if $`2D\le r`$ and $`D\lt q`$. The extension of designs on [pp. 68–69](https://arxiv.org/pdf/2611.07280v1#page=68) handles reuse after degree falls. I grant the lemma. I did not reverify the entire preprint or its external Lean archive. [Definition 2.6](https://arxiv.org/pdf/2611.07280v1) prices even zero coefficients. Applying the [usual degree–size theorem, Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) directly loses the exponent when there are quadratically many variables and degree is only linear in $N$.

The search included perfect matching principles, onto functional pigeonholes, bijective and weak bijections, modular counting, positive one-in-three constraints, extension variables and exact cover. I checked primary papers, revised versions, ECCC, arXiv, the [author’s publication list](https://webspace.eecs.qmul.ac.uk/s.riis/publications.html), and public proof records through the visible December 15 releases. I found no earlier identical cubic size theorem. Here are the distinctions that changed the audit.

* [Beame and Riis, Theorem 8.1](https://homes.cs.washington.edu/~beame/papers/riis.pdf#page=15) is a Nullstellensatz lower bound. A single static design need not control new multiplications after cancellation. [Mikša and Nordström, §§5–6](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) give the one-sided functional pigeonhole lower bound and explicitly distinguish the open, at that time, onto-functional case with surplus divisible by the characteristic. Their discussion of the easy case uses surplus one.
* [CCC 2021, Theorem 2 and the following paragraph](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.3/LIPIcs.CCC.2021.3.pdf#page=5) gives exponential **tree-like resolution over parities** on $`K_{n+2,n}`$ and notes the low-degree modular count in a different encoding. For the sum and collision encoding multiply pairs of distinct row demands and sum over unordered pairs. Delete terms sharing a column by collisions. Counting the same disjoint edge pairs from the columns instead gives opposite constants $`\binom{n+2}{2}`$ and $`\binom{n}{2}`$ modulo two. This costs degree two with polynomial size. For general $q$ this is the elementary symmetric calculation of [Riis, pp. 61–62](https://arxiv.org/pdf/2611.07280v1#page=61). It uses totality on **both** shores. Reversing one copy in the cubic proof balances the twin graph. In the separate spare-slot trial an even neutral choice permits vacancies. Two equal vacancies satisfy its parity, while totality of occupied slots is absent. The pair calculation does not refute that restriction.
* [Razborov’s matching principle](https://people.cs.uchicago.edu/~razborov/files/matching.pdf) and [ECCC TR19-174, Theorem 5.4](https://eccc.weizmann.ac.il/report/2019/174/download/#page=20) concern resolution. [Biswas and Nenadov, version two, Theorem 1.1](https://arxiv.org/pdf/2506.07700v2#page=3) use odd order and exclude the binary field for their polynomial calculus lower bound. [Atserias and Ochremiak, Theorems 6 and 19](https://arxiv.org/pdf/1711.07320#page=26) permit proof transfers for local constraint encodings and give hard general instances. A language-level lower bound for exact-one constraints does not supply the required incidence pattern. In a cubic matching formula each variable is used at exactly two different vertices and two vertices share at most one variable. An auxiliary equality or repeated use of a source variable has to preserve these conditions or be eliminated by a further proved reduction.

## Projecting a proof onto partial matchings

Fix $`q=2^a\ge4`$ and restrict a rectangle to a smaller rectangle by assigning a matching on the removed vertices. Each of its edges is one, all other edges incident to a removed vertex are zero. Unassigned edges retain their variables.

Define a linear map $L$ on polynomials. Apply this restriction, replace formal complements by one minus the edge, expand, collapse powers, and drop any product containing a conflicting pair. Thus each surviving monomial is a partial matching. This may be very expensive to compute. No bound on the number of monomials **after** applying $L$ is needed.

The image of every Boolean, complement or collision equation is zero. A demand at a removed vertex also maps to zero. At a surviving vertex, the literal violation polynomial has image

```math
L\left(1-\sum_{e\ni v}x_e\prod_{f\ni v,\ f\ne e}\bar x_f\right)
=1-\sum_{e\ni v\ \mathrm{surviving}}x_e .
```

All extra terms contain a collision. Thus even very high-degree inputs map directly to permitted axioms or zero. No low-degree expansion of the original axiom as a derived line is assumed.

**Reuse lemma.** If every projected line used as a multiplicand has degree at most $d$, for $`d\ge1`$, then the projected refutation is derivable in formal ordinary polynomial calculus in degree at most $`d+1`$ from the surviving rectangle. For a linear step this follows by linearity, including cancellations between earlier lines. For a product of $f$ by a literal $z$, first form $`L(f)L(z)`$ with the usual rules, using a constant or an affine expression in one variable. In the product of a matching monomial by an edge, a repeat is removed by a Boolean equation times its other factors, and a conflict by a pair equation times the rest. Each such correction costs at most $`d+1`$. This gives $`L(fz)`$ since a conflict discarded earlier stays a conflict and removing repeats commutes with further reduction. In particular the composition uses the degree of the actual parent after all earlier cancellations. The constant $1$ is preserved. This proves the lemma without assuming that arbitrary quotient reductions are free in the target calculus.

## Nonzero terms without formal complements

In $`B_{3q,4q}`$, choose $q$ rows uniformly and inject them uniformly into the columns. The remaining rectangle is $`B_{2q,3q}`$. Put $`t=q/2`$. Every term involving fewer than $t$ distinct edges projects below degree $t$. Conflicting positive supports vanish regardless of the restriction.

For each remaining term fix $t$ edges of its matching support. Reveal in turn whether each of these rows is assigned, revealing its chosen column if so. Conditional on any prior outcomes, the next row has probability at least $`(q-t)/(3q)=1/6`$ of being assigned. If assigned, its chance of missing the prescribed edge is at least one half. Thus a term of this kind survives with probability at most $`(11/12)^t`$. With fewer than $`(12/11)^t`$ nonzero occurrences, some restriction would let the reuse lemma give a refutation in degree $t$, contradicting the rectangle obstruction.

## Literal indicators with both signs

A product of many negative literals can survive even when some rows have already been matched. Take instead

```math
r=1024q^2,\qquad m=r+q,\qquad t=q/2,\qquad H=r^2/(128q).
```

Choose $`r-2q`$ rows uniformly and assign a uniform injection into the columns. The surviving row and column sets are independent uniform sets of sizes $`2q,3q`$. We bound the chance that **one** monomial has any projected term of degree at least $t$. Ignore an original term with conflicting positive edges or both signs on an edge, since it projects to zero. Its remaining positive support has size at most $r$. Write $U$ for the union of both signs’ supports, with repetitions suppressed.

**Small support.** If $`|U|\le H`$, some $t$ disjoint edges of that support must survive unassigned for the event in question. For each such set the probability is bounded by the product of the two sampling fractions to the power $t$. Hence the probability is at most

```math
\binom Ht (2q/r)^t(3q/m)^t
\le (12\mathrm e/128)^t \lt 2^{-t}.
```

**Large support.** If $`|U|\gt H`$, even after the rows have been selected for assignment, at least $`H-r-2qm`$ negative cells remain on the selected rows. Hitting any one of them kills the whole term. Add $`3q`$ unrestricted dummy rows to those selected, giving a uniform permutation on $m$ indices. If the number of forbidden cells is $F$, the probability of avoiding all of them is at most $`2^{-F/m}`$.

Indeed, with $`a_i`$ allowed entries in row $i$, the [Brégman bound, via Radhakrishnan’s entropy proof](https://www.sciencedirect.com/science/article/pii/S0097316596927272) gives at most $`\prod_i (a_i!)^{1/a_i}`$ avoiding permutations, or zero for an empty row. To see the bound, reveal a uniform avoiding permutation in independent random row order. The conditional entropy at a row is at most the expected log number of remaining allowed columns. For each fixed avoiding permutation that number is uniform from $1$ to $`a_i`$, by the rank of this row among the owners of its allowed columns. Sum over the rows. For $`g(j)=\log_2(j!)/j`$ and $`2\le j\le m`$,

```math
g(j)-g(j-1)=\frac{\log_2 j-g(j-1)}j\ge 1/j\ge 1/m
```

by the arithmetic mean of the preceding integers. Subtracting $`m g(m)`$ from the log bound proves the avoidance estimate. Here $`F/m\ge H/m-r/m-2q\gt q`$ since $`H=8qr`$ and $`m\le2r`$.

Thus fewer than $`2^t`$ occurrences permit a single restriction in which all lines project below degree $t$. Reuse would contradict the rectangle lemma on $`B_{2q,3q}`$. This proves the second row. In this construction $`N=2r+q`$ and $`M=r(r+q)`$, so the exponent scales as $`\sqrt{N}`$ or $`M^{1/4}`$. The argument leaves a gap to linear exponent for this dense, signed encoding. Sparse monomial counts are essential here. Counting a single formal product of complements by its fully expanded length would not prove the claim.

## What Extended Frege would give

The [abstract of Krapivin, Li and Shi, ePrint 2026/2758](https://opencryptology.org/2026/2758) reports quasi-linear Extended Frege proofs for basic arithmetic laws. The ePrint full text and its mirror were unavailable in this check. Grant the advertised laws. A use on the cubic graph still needs a proof of the actual counting contradiction, including the conversion of the vertex constraints, the permutation of counted bits and the final comparison. A quasi-linear size estimate for an arithmetic law alone fixes neither the exact logarithmic factors nor the multiplicative depth of that proof.

Here is the transfer that **would** work. Supply an Extended Frege refutation from the cubic vertex formulas with a fixed finite set of sound, constant-size rule schemata, bounded fan-in connectives and acyclic definitional extensions. Count all connective and variable occurrences, or the nodes and references of a shared circuit proof with explicit local inferences. Schematically substituted formulas must refer to the same expressions at repeated places. A proof of cost $S$ translates into a formal binary polynomial calculus refutation with fresh signed two-input AND and XOR definitions, degree at most three and $`O(S+N)`$ gates, lines and nonzero monomial occurrences. This count allows a new name to depend on earlier new names. The [CCC 2023 extension model, p. 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.7/LIPIcs.CCC.2023.7.pdf#page=5) limits extensions to the original variables.

Share a bit for each subexpression, using a fixed Boolean circuit for each connective. Reuse the defining bit for a Frege extension name. For each rule view the substituted formulas as a constant number of input bits, with arbitrary values. Locally name all their nonempty squarefree products $`m_A`$, removing the largest index in each definition. The empty product denotes one. Derive

```math
m_A m_B=m_{A\cup B}
```

at degree three. First multiply a bit by a product. If the bit is larger than every index, use the definition. Otherwise expand the largest factor of the product, at cost three. A repeated largest factor uses its Boolean equation. A smaller bit is absorbed inductively into the shorter product, multiplying that identity by the largest factor and then using the definition. For a general first product of size at least two, split off its largest bit, absorb that bit into the second product and apply induction on the size of the first product. All products of equations here can be taken one variable at a time.

Consequently every local gate equals its multilinear truth polynomial written as a linear combination of names. Substitute a child identity into a two-input gate one factor at a time, then use the displayed table. For a sound rule, write $`V_i`$ for the violation bits of its premises and $W$ for the violation bit of its conclusion. The truth polynomial identity

```math
W=\sum_i W V_i\prod_{j\lt i}(1+V_j)
```

holds by the first failing premise, including the empty sum for a tautology. Each multiplier of $`V_i`$ has a linear expression in the product names. Multiply the derived premise by that expression and apply the table. Equality of truth functions implies equality of their squarefree coefficient lists on the full input cube. This yields $`W=0`$ at constant cost per rule. For an initial cubic formula, substitute each formal bar by its affine complement in the given indicator using its complement equation at degree at most three. Replace the sole cubic monomial by its name using a binary product definition times the third bit. The resulting expression is exactly the named violation polynomial. This supplies the premise for the formula. If its clauses are separate, each clause follows by the same fixed-size rule calculation. The final false formula gives one. The local helper gates have constant overhead over the substituted bits. Arbitrarily deep extension definitions remain possible.

This is a comparison for supplied proofs. The [direct counting proof](near-linear-cubic-counting-proofs-for-the-even-matching-graphs.md) separately supplies the near-linear cost with a specific logarithm and logarithmic multiplicative depth. The lower bounds in the table do not apply once fresh gates are admitted.

## Reproduction and uptake

[Exact checks](../experiments/projecting_complement_literals_onto_partial_matchings.py) at `ea8b0eb60` use only Python. Run `python3 -B experiments/projecting_complement_literals_onto_partial_matchings.py`. On the two-by-three board all 4,096 positive and negative support pairs agreed with evaluation on 13 partial matchings. All 49,152 literal steps and 84 restricted vertex equations agreed. For six negative diagonal entries of a six-by-eight board, 645 of 840 two-row fixings preserve the term and 15 even leave four diagonal entries. Dynamic elimination on matching monomials found one at degree two for four by six and missed it for four by eight. At six by ten, degree three, the closed space had rank 11,315 in 15,811 coordinates and excluded one. With fresh names the formal cubic closure gave all 225 ordered product identities on four input bits.

[PartialMatchingLineProjection](../lean/PartialMatchingLineProjection.lean), signed `8953a3acc`, checks the one-degree reuse induction conditional on a linear normal form map, the projected inputs and local product repairs. It also checks the variable multiples and finite sums used in the repairs. The matching interpretation, probabilistic estimates, Riis lemma and general Frege translation remain mathematical arguments. To rebuild with Lean 4.19.0 and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, put a fresh object directory and the library dependencies on `LEAN_PATH`. In `lean/` compile `DegreeOfAnEditedHallLine.lean`, `AffineSubstitutionInPolynomialCalculus.lean` then `PartialMatchingLineProjection.lean` with `--trust=0 -DwarningAsError=true` and the corresponding `-o` paths. The three new declarations `multiple`, `sumCorrections` and `transfer` report only `propext`, `Classical.choice` and `Quot.sound`. Clean archive replay passed.

The receiver on `auditing-the-full-cubic-matching-refutation-transfer` included the dense degree comparison at `4b155caf7`. The witness and proof owners on the [coupled choices](../experiments/restricting_the_coupled_choice_to_the_spare_demands.py) were sent the neutral-vacancy distinction. These steps delimit a proof system. They give no class separation and make no use of a quantum premise.
