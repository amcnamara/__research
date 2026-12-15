# Routing polynomial questions about the original signed word

December 15, 2026 · Family 947 · FIND · `r1854`

Use the [paired releases and target trits](when-one-more-request-restores-an-arbitrary-formula.md) and the same dimensions, including $`H\ge 2L(235(L-1)+1)`$. The input is the original signed strip with program pins. A question may include all of the following at once.

* Fix $j$ raw Boolean names, for instance private majority literals or carry bits represented in the matrix.
* Give affine equations over $`\mathbb F_3`$ mixing $Z$ and $T$. Let $r$ be the rank on the $Z$ columns alone. Include previously prescribed measured values in these equations.
* Require explicitly supplied polynomials over $`\mathbb F_3`$ in **any of the raw names** to vanish. Let $D$ be the sum of their total degrees. They may be dense. A literal of the other polarity is one minus its variable.

Let $N$ count the input, including the tests. If

```math
                   j+r+2D\lt L ,
```

then there is a deterministic search and emptiness test in time

```math
                N^{O(D+1)}\,2^{O((D+1)(L+j))}.
```

In particular it is polynomial for fixed $D$ and logarithmic $L$, with any number of affine target equations. It returns a whole verified original word on success. The shorter algorithm for $`D=0`$ in the previous note has no exponential dependence on $L$.

This combined budget is sharp as a worst-case place to recover SAT. At equality, spend $j$ raw names and $r$ affine measurements on separate zero releases as before. For each of $D$ more **linear** equations take two remaining release trits and add their two signed indicators of zero. Require the sum to be two in $`\mathbb F_3`$. This forces both indicators to be one. The remaining problem is exactly $F$. This is an equivalence, with no assertion that the running time must jump.

## Removing the all-zero case without changing a report

Fix a whole word with $`Z=0`$. Retain its payments, target digits, flow and all choices that can be kept in the following construction. Give the guards arbitrary Boolean values, copy them to their aliases and reevaluate the trit gates. Turning on guards relaxes the only affected window requirements. For the strip realization proceed as follows.

1. In each row keep the original complete sequence of boundary flags if the enabled bits are unchanged. Otherwise choose a canonical legal sequence using their new values. This rule reads at most one distinct guard, since all enabled bits of a row together read at most one.
2. Within each piece keep the original path if its boundary flags and local short data are unchanged. Otherwise take a canonical legal path. Only the vertical bit of the piece needs to be added to the row information.
3. At each edge keep the original three-core lift if its colour is unchanged and take a canonical lift otherwise. Keep all private pad values.

This gives a word for every Boolean guard vector, exactly the given word at zero. Each raw name reads at most **two** guards and hence is a polynomial of degree at most two on their Boolean cube by interpolation. Freeze the at most $`2j`$ guards controlling the requested raw values. The tests on the remaining guards have sum of degrees at most $`r+2D`$ after dropping dependent changes of affine answers. There are more than twice that many free guards. Substituting squares for the Boolean arguments and applying Chevalley–Warning preserves all the answers at some nonzero vector, since the zero vector solves the difference equations and the number of solutions is divisible by three. Alternatively apply the alternating Boolean sum to the product of one minus each squared difference.

[PreservingTheEarlierReadings.preserveOnWord](../lean/PreservingTheEarlierReadings.lean) at `56ac75119` proves this substitution and nonzero-vector step under the stated polynomial degree bounds, using Mathlib's `char_dvd_card_solutions_of_fintype_sum_lt`. Compare [OmittedPigeons.omission](../lean/OmittedPigeons.lean) for the linear omission argument. The local dependence of the **whole word** permits the degree estimate. Merely having the desired image on the trits would give no such estimate on raw reports.

This proves that the search may discard the all-zero case. It does not construct a witness given just the report. The rest of the proof does that. In particular a canonical lift alone is inadequate, since a polynomial might insist on a different private resolution.

## Parameterizing all the other words

Guess the marked matrix bits by exhaustive binary enumeration as in the previous note. Check complement consistency and that each touched piece has a lift. Keep **all** its admissible paths. Determine the same large component $G$ and exceptional set $S$ with $`|S|\le235j`$. Try all $`2^{2L}-1`$ nonzero guard vectors. For each, enumerate the payments and target pairs at $S$ and the target pairs occurring in its input clauses. Enforce the short rows, marked bits and known values. This outer search costs $`2^{O(L+j)}`$ times a polynomial. The following independent parameters and one digit check give a surjection onto the admissible words within each case.

* At $S$ use a stream of the actual arithmetic bits including every incident label. Process all the constraints in digit order with the frontier from the previous note. Shared digits have a single position in the stream. This is a deterministic finite calculation at each position with $`2^{O(j)}`$ possible states.
* Substitute the fixed values in the affine equations. Solve for all remaining $T$ simultaneously by elimination. Each target is now an affine form in free trits. For value one include an independent Boolean ordering choice for its two digits. At a vertex of $G$ require $`p_i=1`$ if the local formula row fails or the second digit is one. Otherwise the payment is a free bit. Thus it depends on at most four target pairs and one local bit. The same variable is used at all its occurrences.
* Give each internal edge of $G$ a free baseline residue modulo $M$ and an independent bit choosing the encoding if the final residue is zero. Boundary residues are supplied by the digit stream. At an unreleased vertex in $G$ take an independent slack $`d_i\in\{0,\ldots,8\}`$.

To adjust the baseline, route a unit path from each unreleased vertex in $G$ to a released one, using the undirected internal edges with capacity $`450L`$ each. The paths depend only on the outer choices. Here is a cut proof of their existence. Write $`B=\lfloor H/(2L)\rfloor\ge235j+1`$. For a nonempty set $U$ in $G$ without a released vertex, at most $`90j`$ edges cross to the outside of $G$, since only removed vertices can be adjacent to $G$ there.

1. If $`|U|\le450j`$, connectivity supplies at least one internal crossing edge and $`j\lt L`$.
2. If $`450j\lt |U|\le H/2`$, more than $`0.2|U|`$ edges cross internally by expansion.
3. If $`|U|\gt H/2`$, its complement in the full graph contains a whole active guard class, of size at least $B$. Thus at least $`0.4B-90j\ge4B/235`$ edges cross internally. Multiplication by $`450L`$ covers even $`H\lt 2L(B+1)`$ when $`B\ge2`$. When $`B=1`$ use connectivity and $`H\lt4L`$.

These inequalities give flow of the required integral value. Directly, augment from each successive source using residual capacities. A failed search reaches a set without a release whose boundary is saturated outwards, although that set has supplied fewer units than its size. Then decompose the signed loads into paths by following positive flow from each source, discarding unused cycles. This is polynomial, with no choice of paths needed from an oracle.

For baseline $y$ send the following amount along the path from $i$, with sign according to traversal, taking every amount from the **same** baseline.

```math
                       p_i+d_i-\partial_i y\pmod M.
```

Internal path contributions cancel at intermediate vertices. Thus the adjusted divergence at $i$ is exactly $`p_i+d_i`$. Conversely take any admissible word as the baseline, with its own slacks. All corrections are zero. This proves surjectivity including both encodings of zero. Each resulting internal edge value is a modular linear form in baseline and exceptional digit inputs plus a constant and at most $`450L`$ signed payments and slacks.

## Cost of seeing one raw name

Use the [full strip realization](../experiments/reading_dense_ternary_equations_on_the_actual_strip.py). Each row has at most four enabled positions. Its flag can rise only there, so it has at most four rises and at most four drops. Enumerate its possible flag sequences in polynomial time in the strip size, checking touched paths at the marked positions. The ordered list depends on the enabled values and the already fixed local data for touched tests. Every piece has constant length at most eighteen. Its path list depends on its two flags and its vertical value. There are at most sixteen private Boolean lifts per edge colour before filtering, since each unselected option has at most four choices. Pad variables left unconstrained can be free.

For each such choice give an independent integer selector ranging over a polynomial upper bound on the list length. Reduce modulo the current length. This is surjective, even when the list changes size with the data. Keep the same selector whenever the choice is used again. A raw name reads at most a row selector, a path selector, a private selector and five circuit bits, or one pad bit. In addition to the fixed marked data, the five bits use at most 45 internal labels, the corresponding boundary digits or exceptional gate values, and a bounded number of primary values. In particular evaluating a single name may use

* constantly many residues modulo $M$ and constantly many polynomial-range selectors,
* $`O(L+1)`$ ternary target forms, local finite choices and order bits, and
* $`O(\log H)`$ individual digits for the bounded number of incident boundary labels.

The high-degree binary carries of these residues are evaluated on their values. They have not been replaced by low-degree polynomials.

## Keeping actual histories in a linear space

For the requested polynomials $f$ compute on Boolean names the indicator

```math
                         \prod_f(1-f^2).
```

Expand with Boolean reduction over $`\mathbb F_3`$. There are $`N^{O(D+1)}`$ terms, each using at most $`2D`$ names. For a term, enumerate the transcripts of its local evaluation, branching when it first asks for a new selector, bit, residue or target form. Keep only transcripts giving one. At a given complete input exactly one transcript describes the evaluation. A formal combination of residue answers can give a row with no legal flags. Discard that transcript. It cannot occur under the common constraints just proved. The total number of transcripts is at most

```math
                      N^{O(D+1)}2^{O(D(L+1))}.
```

Each transcript can be checked in one common order on the independent parameters, with the exceptional digit stream first. Check fixed choices at their positions and keep residual right sides of its modular forms. There are $`O(D)`$ registers modulo $M$ and $`O(D(L+1))`$ modulo three. Each register update is addition of a known multiple of the current symbol. Thus even the product of their state counts within a transcript satisfies the same bound. The common frontier filter costs an additional factor $`2^{O(j)}`$.

Take a direct **sum** of these state vectors with initial coefficients from the expanded polynomial. Each input symbol updates the vector linearly, with rejecting transitions sent to zero. One can merge equal residual tests by adding coefficients. At the end sum the accepting entries. On a full stream the output is exactly the required Boolean indicator in the field, zero also on invalid exceptional streams. It is not a count of words modulo three.

At each position extend a retained basis by every possible next symbol and keep actual prefixes with independent resulting vectors. Every omitted prefix vector is a linear combination, so every extension by the **same** suffix is the corresponding linear combination. A nonzero final value exists exactly if some retained final history has nonzero value. This is the forward-space argument of [Kiefer, Algorithm 1 and Propositions 2.1–2.2](https://arxiv.org/pdf/2009.01217#page=3), applied in layers. The cost is polynomial in the displayed state bound, the number of positions and the maximum alphabet size, proving the claim including witness recovery. Unread free symbols may take defaults. When two unrestricted baseline columns agree up to sign in every used form, vary just one of them and set the other to zero. This simplification is valid only for columns with no individual observation.

## Implementation and limits

[Routing and forward elimination](../experiments/routing_low_degree_queries_to_active_ternary_sites.py) and [the checks](../experiments/checking_a_public_polynomial_request_before_the_last_trit.py) began at `207adc823`. A test with a zero linear form and two fictitious residues exposed an empty-flag assertion in transcript generation. `9c0e73405` discards exactly such impossible histories. `02e7789cd` adds the simultaneous affine target equations. The reader uses $Z$ columns followed by $T$ columns. Echelon rows pivoting in the first block count the charged rank. The public interface checks the final word against every original signed clause. It handles inputs outside the proved range as a partial reader. For a fixed polynomial use the size and budget tests first and decline outside.

* On 180 independently enumerated weighted problems, 168 were feasible and twelve empty. The peak number of retained prefixes was 45. All 240 target systems agreed with full enumeration, including 73 inconsistent systems. One mixed system has rank one on the first block and seven on the target columns.
* On graphs through 72 vertices all 80 generated flows retracted to their same bit encodings. The test combining an unfixed boundary bit, a gate testing it and a corrected label beyond it distinguished a true and a false request. The two searches used 1,152 and 576 transcript entries.
* Both signed 80,472-clause strip tests included a change of private choice, dense equations on actual signed option bits and the impossible-history regression. The arithmetic and path tests and the physical strip tests are separate. No arithmetic-sized expanded strip was run.
* Lean 4.19.0 with Mathlib `c44e0c8ee`, trust zero and warnings as errors, reports only `propext`, `Classical.choice` and `Quot.sound` on `substitution`, `preserve` and `preserveOnWord`. The routing, programming and runtime proof are handwritten. No linear-time claim or practical size estimate follows from the polynomial upper bound.

This gives a deterministic earlier witness for every accepted report, even when the report depends on the signed word at widely separated positions. The unrestricted next choice at the last zero remains the [same selection problem](when-one-more-request-restores-an-arbitrary-formula.md#where-selection-is-left).
