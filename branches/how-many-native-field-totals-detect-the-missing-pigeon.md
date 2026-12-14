# How many native field totals detect the missing pigeon

Use the [wrong switch](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md#the-wrong-switch) on $m$ pigeons and $m-1$ holes. Here the solver may work directly at prime thirteen, with **every letter and every row error as variables**. Allow unrestricted linear elimination within each field. Before the final comparison, allow any number of local changes of field with the support convention below. Work at bounded degree or below the specified linear threshold.

Consider the following final test. Send a list of necessary equations, each an affine expression with a known value. Decide if **one partial matching** satisfies the list. It can be an arbitrary matching in the graph, possibly empty. Equivalently retain all the pair exclusions and run an exact joint feasibility test on these equations. This grants global use of the capacities and the map from graph bits to the print. The remaining pigeon demands must enter through the reports. An omission of a pigeon is a witness that the test can miss the contradiction, never a solution of the original instance.

On a growing family, the exact minimum number of such reports at prime $p$ alone is

```math
                  \left\lceil \frac{m}{p-1}\right\rceil
                  \qquad (p=2,13).
```

Both fields together still require linearly many affine reports. In particular a single simultaneous count at both primes distinguishes up to 25 pigeons. At 26 even two different weight lists, one in each field, admit an omission. One **integer** Hall comparison refutes at every size on the exposed graph. There is also a single-field lower bound for nonlinear reports.

## What elimination sees

Grant [Mikša and Nordström, Theorem 5.8, Definitions 4.21 to 4.26 and Lemma 4.30](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegreeJournal.pdf#page=27) and the [common local domain](mixed-field-local-communication-on-functional-pigeonholes.md). Let the left degree be three and the boundary expansion be at least $`\delta`$ through sets of size $s$. Put $`H=\delta s/6`$. Use # How many native field totals detect the missing pigeon

Use the [wrong switch](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md#the-wrong-switch) on $m$ pigeons and $m-1$ holes. Here the solver may work directly at prime thirteen, with **every letter and every row error as variables**. Allow unrestricted linear elimination within each field. Before the final comparison, allow any number of local changes of field with the support convention below. Work at bounded degree or below the specified linear threshold.

Consider the following final test. Send a list of necessary equations, each an affine expression with a known value. Decide if **one partial matching** satisfies the list. It can be an arbitrary matching in the graph, possibly empty. Equivalently retain all the pair exclusions and run an exact joint feasibility test on these equations. This grants global use of the capacities and the map from graph bits to the print. The remaining pigeon demands must enter through the reports. An omission of a pigeon is a witness that the test can miss the contradiction, never a solution of the original instance.

On a growing family, the exact minimum number of such reports at prime $p$ alone is

```math
                  \left\lceil \frac{m}{p-1}\right\rceil
                  \qquad (p=2,13).
```

Both fields together still require linearly many affine reports. In particular a single simultaneous count at both primes distinguishes up to 25 pigeons. At 26 even two different weight lists, one in each field, admit an omission. One **integer** Hall comparison refutes at every size on the exposed graph. There is also a single-field lower bound for nonlinear reports.

## What elimination sees

Grant [Mikša and Nordström, Theorem 5.8, Definitions 4.21 to 4.26 and Lemma 4.30](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegreeJournal.pdf#page=27) and the [common local domain](mixed-field-local-communication-on-functional-pigeonholes.md). Let the left degree be three and the boundary expansion be at least $`\delta`$ through sets of size $s$. Put $`H=\delta s/6`$. Use $`x_e`$ as the edge bits. The raw Boolean clauses and pin map as in the earlier signed proof. In the native field use variables $Z$ for letters with their public origins $w$ and $E$ for errors. Impose field equations on each variable, the selected switch letter, and

```math
  E=M(Z-w)-h,\qquad
  W(E_r)=0,\qquad W(t)=t(t^2-1)(t^2-4).
```

In the false trial take the source switch to be one, the pads zero and the split bit of a pigeon with choices $`a,b,c`$ to be $`1-a`$. Substitute the origin at references and the origin plus the corresponding bit in every copy. Use the displayed affine formula for each error. Field equations, definitions, the pin and arbitrary linear combinations of the definitions now vanish. On restriction and link rows the windows hold identically. On active clauses the error is the number of true literals minus three. The forbidden case has $`W(-3)=-120=10`$ in this field. On all other Boolean patterns the value is zero. Thus every window polynomial projects either to zero or to ten times a graph axiom, in the Boolean function ring over this field. Inactive clauses accept all patterns.

Use polynomial calculus (PC) with pointwise field reduction $`z^{13}=z`$ on native variables. A reduced degree-$D$ line has image of Boolean degree at most $D$ because each variable maps affinely. A multiplication can be simulated term by term using at most $`D+1`$ before cancellations. The next line starts again within $D$. For a single-coordinate image $`a+bx`$ with $`b\ne0`$ the intermediate variable product even equals $`(Q-aP)/b`$ from the parent and child images $`P,Q`$, so fits $D$. Allow dense affine reparameterizations whose defining equalities hold identically after substitution. The letter-eliminated description in errors alone is covered, using full column rank. This accounting does not give degree one to an arbitrary new nonlinear lookup table.

### Which field changes are sound

Require $`\max(D+1,5)\lt H`$ for the PC work and charge each change of field on the **union** $T$ of the actual edge supports of the premises and result after expansion, cancellation and Boolean simplification. Require $`\lvert T\rvert\lt H`$. For a set of edge bits let $B(T)$ be all holes neighboring the touched pigeons. Let $C(T)$ be the union of sets of at most $s$ pigeons whose unique neighbors lie in $B(T)$. Use the domain $L(T)$ of projections of partial matchings covering $C(T)$. On these sizes the archived support argument gives $`\lvert C(T)\rvert\le 3\lvert T\rvert/\delta`$. Test that the implication holds on **every** member of $L(T)$. In particular one can transfer Boolean implications valid on the whole cube. A test using the domain can enumerate projections and matching extensions, exponential in the interface in general. We grant the test at no cost for the lower bound.

For each field let $R$ be its linear graph reduction. The archived result gives $R(f)=0$ for all available lines, since every local implication preserves vanishing on $L(T)$ and PC steps preserve zero reduction up to this degree. It also gives $R(1)=1$. This proves the ordinary local obstruction. The remaining question is whether a bounded number of **dense** outputs can settle the global matching check.

## An expander with every proper set matchable

Index pigeons by $`0,\ldots,m-1`$ and holes by $`1,\ldots,m-1`$. Join pigeon $i$ to the available members of $`\{i,i+1\}`$. If pigeon $j$ is omitted, match each earlier pigeon to its successor and each later one to its own index. Any other omissions simply delete edges. Complete to left degree three by drawing the extra neighbors successively, uniformly outside current neighbors and holes with three previous extra incident edges. The right degree is at most five. There are $m+2$ extra drawings and at least $m/2$ choices at each for all large $m$.

With probability tending to one, every set of $`t\le s=\lfloor\gamma m\rfloor`$ pigeons has at least $`8t/5`$ neighbors for some constant positive $`\gamma`$. Also every set of at most twenty pigeons has at least $2t$ neighbors. Here are details of the estimate. A proper set of $t$ with $k$ runs on the path and $e$ included endpoints has $`t+k-e`$ path neighbors and $t+e$ extra drawings. There are at most

```math
 \binom{t-1}{k-1}\binom{m-t+1}{k}
    \le C^t(m/t)^k
```

such sets for an absolute constant $C$, using $`(t/k)^k\le \exp(t)`$. For a failure take the largest integer $r$ strictly below $`8t/5`$, or below $2t$ for the fixed small sizes. All extra neighbors must land inside the path neighborhood enlarged by $`a=r-t-k+e`$ holes. Skip negative $a$. The number of choices is at most $`C_1^t(m/t)^a`$ by the same binomial estimate. For a fixed such set the conditional probability bound is $`(2r/m)^{t+e}`$ even with the degree cap. Summing, absorbing the choices of $k,e$ into constants, gives

```math
             C_2^t(t/m)^{2t-r}.
```

For each fixed $t$ the exponent is at least one. For the growing range it is at least $`2t/5`$. Take $`\gamma`$ small enough to make the tail bounded by a summable geometric sequence and use convergence to zero at fixed $t$. This is an existence argument. Counting the edges at unique and nonunique neighbors gives $`\delta=1/5`$.

### All affine consequences on the edge bits

For any single edge at pigeon $i$ the closure $C$ contains just $i$. Indeed $C$ contains $i$ and has size at most fifteen by the preceding support estimate. Its unique neighbors lie among the three neighbors of $i$. If it contains another $u$ pigeons, holes outside the three must each consume at least two of the $3u$ edges. Its neighbor count is at most $`3+3u/2`$ and at least $`2(u+1)`$. Thus $`u\le 2`$. For one extra pigeon all its edges would stay in the three, violating the bound for two pigeons. For two extra pigeons equality requires them to have exactly the same three outside neighbors, again impossible.

Write $`T_i=\sum_{e\ni i}x_e`$ for each pigeon. A single edge monomial reduces in the ideal of that one pigeon together with all pair exclusions. The identity $`T_i=1`$ holds there by expanding the pigeon clause and discarding pair multiples. In a fixed degree-compatible monomial order drop the greatest edge variable of this pigeon using that identity. The two smaller variables are irreducible. Otherwise a polynomial led by one of them must vanish on both assignments selecting that edge alone or the greatest alone. Every smaller monomial takes equal values on these two assignments, a contradiction. This proves the stated normal form on each single variable. Linearity of $R$ now implies that every affine equation of zero reduction is exactly a combination

```math
                   \sum_i a_i(T_i-1)=0.
```

Indeed the two free variables of each pigeon have to cancel independently, after which the constant must vanish. This covers all affine reports after projection, even if their PC derivations used nonlinear lines or the unreduced expressions mentioned every error. The support criterion is on the final pulled-back polynomials for this step. The reports need not individually qualify as local field changes.

## How many joint reports

For $k$ reports over one prime $p$, put their coefficients for pigeon $i$ in the vector $`a_i`$ of length $k$. On a partial matching each pigeon has $`T_i\in\{0,1\}`$. The reports all hold precisely when the omitted set has coefficient sum zero. For $`m\gt(p-1)k`$ such a nonempty subset always exists. This is the elementary abelian Davenport bound. For completeness use one variable $`y_i`$ per pigeon and the $k$ coordinate polynomials of

```math
                         \sum_i a_i y_i^{p-1}.
```

Their degree sum is below $m$. By [Chevalley–Warning](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/FieldTheory/ChevalleyWarning.lean#L157-L165), the origin cannot be the sole common root. The support of a nonzero root is the required omission. The path realizes its complement. This argument needs one subset for the whole transcript. Reports may be chosen successively using already derived facts, as long as the final test uses only this list and matching validity.

Conversely partition into blocks of at most $p-1$ pigeons and report each block's total. No omission survives. These equations really are available in each calculus at absolute constant degree.

* In binary use the derivations of the [signed degree comparison](the-degree-of-a-false-pin-after-the-fixed-prime-thirteen-compiler.md#deriving-the-source-inside-the-print) and add pair multiples to the graph axioms. In the native system the first restriction error plus two is the bit of the copy after forcing the reference. Thus all edge bits are readable even as affine forms of errors alone.
* To price native derivations, first eliminate each error from its window polynomial using the defining equality and the difference of fifth powers, at degree at most five. Field equations admit ordinary reduction of exponents to at most twelve per variable. On any fixed set of $b$ letters, every consequence of the available local equations follows at degree at most $12b$ in this convention, provided the inputs fit. For each bad assignment multiply a failed equation by the assignment indicator and rescale by its nonzero value. The indicator is a product of factors $`1-(Z_i-c_i)^{12}`$. Add the indicators with coefficients from the desired consequence. Reduced polynomials are determined by their field values. This costs a number of lines bounded in terms of $b$ alone.
* Use $b=23$ on each reference block. Derive the two-letter domains, links and activation rules on triples after eliminating reference letters. The links now imply equality around each cycle by the same degree-three implication composition with ordinary subtraction and addition over this field. Transport clauses to representatives. Force the three padding zeros on their triple. The pinned switch and the four split clauses recover each pigeon demand on its three choices and one split bit. Pair exclusions and that demand give $`T_i=1`$. Each local elimination beyond the reference uses at most a constant number of letters, at most 23, by first substituting the linear equalities. Degree 276 suffices in the reduced convention. Substituting an error representation for each selected letter in a linear total costs only linear equalities. These constant-degree derivations fit below $H$ for large sizes.

For $k$ native and $`\ell`$ binary reports use the group $`\mathbb F_{13}^k\times\mathbb F_2^\ell`$. For $`k=\ell=1`$ it is cyclic of order 26. Among the prefix sums including zero of any 26 vectors there is a repetition. Thus both reports fail for $`m\ge26`$. For $`m\le25`$ the same unweighted total in both fields detects every nonempty omission. For general positive ranks, [Alford, Granville and Pomerance, Theorem 1.2](https://dms.umontreal.ca/~andrew/PDF/carmichael.pdf#page=3) ensures a nonempty omission whenever

```math
        m\ge 26\left(1+\ln(13^k2^\ell/26)\right).
```

Thus a terminal mixed affine comparison also needs linearly many field entries. The single-prime block construction is already a linear upper bound. In particular one may report the same count on blocks of 25 at both primes.

### Nonlinear reports over one field

There is a separate argument that only uses expansion and the pair exclusions. Let $`f_i=0`$ be reports of zero reduction over one prime $p$, of pulled-back Boolean degrees $`d_i`$. If $`(p-1)\sum_i d_i\lt H`$, a partial matching satisfies all reports simultaneously. Indeed form

```math
                   B=\prod_i(1-f_i^{p-1}).
```

Then $R(B)=1$. In the expansion of the product over choices of factors, every nonconstant selection contains a reported zero line times a polynomial within the remaining degree allowance. Expand the multiplier into monomials and apply stability of zero reduction under individual variable multiplications. If no partial matching passed, $B$ would vanish on all partial matchings. Its coefficient at the empty set would be zero. Inducting by inclusion on each matching shows the same for every matching monomial. All remaining terms contain a forbidden pair, so have reduction zero. This contradicts $R(B)=1$.

The same reasoning allows a common set of local pinned **pigeon demands** in the final test at one extra degree per pigeon. Use $`B\prod_{i\in J} T_i`$ as the indicator on matchings required to cover $J$. The new factor differs from one by a zero-reduction line, so the bound now adds $`\lvert J\rvert`$. This proof does not multiply indicators across different characteristics.

## Where the information changes

The integer test uses $`\sum_i T_i=m`$ against the upper bound $m-1$ from the hole exclusions. On the exposed graph it takes linear work. The same comparison works on a recovered graph once the signed bit identifications and the demanded and capacity sides are certified. It uses the exact number of selected edges. A residue alone can identify that number on a supplied interval of diameter less than its modulus. The unrestricted matching interval here grows with $m$.

For a concrete failed cast take the middle thirteen pigeons, and the bit asking whether each uses its own index on the path. Let $T$ consist of these thirteen bits. In the growing example $C(T)$ has bounded size. Omit a pigeon outside $C(T)$ below the interval and use the path matching. Repeat with an omission above it. On $T$ this gives all ones and all zeros in $L(T)$. Both sums are zero modulo thirteen. Their parities disagree. So even when a dense output is pulled back to just these sites, interpreting its native residue as the binary sum fails the legal-domain check.

This model grants arbitrary computation in the **final** matching comparison. It does not permit that computation to reinsert all demands, to issue new dense cross-field consequences as PC axioms or to test actual satisfaction of all activation rows. The omissions violate exactly the missing pigeon clauses under the chosen projection. Feeding back selected branches, computing an integer bound from all demands, and finding a public witness without testing this pin are separate operations. No lower bound for deciding SAT follows.

## Finite checks

The [indexed replay](../experiments/combining_dense_window_errors_at_a_pigeonhole_pin.py) compares all 105 indexed active and restriction queries in its small complete matrix and combines every error definition with one pigeon report. Before projection it mentions 163,020 errors and 51,300 nonzero letter coefficients. After projection its support consists of just three edge bits. Thus physical length alone gives no valid communication lower bound.

At 12, 13, 25, 26 and 27 pigeons the indexed checks used every activation of an actual source clause and both restrictions for each reported edge. The first uniform omissions have sizes 13 and 26 respectively. All 216 weighted trials returned a proper partial matching with the required residue vector, and the indexed window violations matched the omitted pigeons. Blocks of twelve admitted no nonempty omission. The singleton support was checked through three pigeons on the two smaller cases and four on the others. At fifty pigeons the thirteen-site cast touched 23 holes. With support sets tested through size three, the closure contained nineteen pigeons. Of 8,192 projections exactly 4,916 extend to matchings covering that closure, including both constant words.

These finite graphs use sampled extra edges and check the needed local conditions directly. They illustrate the calculation, without the asymptotic expansion guarantee. The large Boolean prints were not materialized. A signed archive of `f30cc6f94` ran both `python3 -B experiments/combining_dense_window_errors_at_a_pigeonhole_pin.py` and the [earlier interface checks](../experiments/mixed_field_local_communication_on_functional_pigeonholes.py), including 2,722 matching projections.

[OmittedPigeons](../lean/OmittedPigeons.lean) at `a0f9d3971` proves `omission` and `collision` for an arbitrary finite list of prime-field reports in the pigeon coefficient representation. It applies `char_dvd_card_solutions_of_fintype_sum_lt`, using the support conversion of [mathlib's prime zero-sum proof](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Combinatorics/Additive/ErdosGinzburgZiv.lean#L53-L86). Lean 4.19, mathlib `c44e0c8e` and `--trust=0 -DwarningAsError=true` report `propext`, `Classical.choice` and `Quot.sound`. The PC invariant, graph existence, normal forms, mixed and nonlinear bounds, and the row tests are separate.
