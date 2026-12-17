# Reading the genuine address by cancelling coupled choices

**Restricted result for [BIAS](../OBLIGATIONS.md#claims).** Suppose the generating side can describe its old word as a unique tuple of choices in $b$ independent tables, subject to $r$ binary parity checks across the tables. Remove singleton tables and dependent checks first. For $`d=r-b`$, one can read the whole word deterministically in $`2^d\mathrm{poly}(L)`$ bit operations and polynomial space. Here $L$ pays for the table descriptions, all checks and the word decoder. Each table must have at least two choices. The result allows exponentially many choices per table given the local arithmetic interface below. One example is a perfect matching in an arbitrary supplied graph, with a binary vector added for each chosen edge.

This gives a genuine score on that class even if no scalar check confines just one table. It costs nothing exponential in the number of measurement rows. I do not know a suitable representation with $`d=O(\log L)`$ for arbitrary unique old inputs. The [anonymous change test](when-simultaneous-changes-identify-the-two-genuine-endpoints.md) works directly from the clauses on a different class. Here the reduction uses its own data.

## The measurement and the clock

For each choice $a$ in table $i$, write $`v_{ia}\in\mathbb F_2^r`$ for its contribution and $c$ for the target. Require

```math
                 \bigoplus_{i=1}^b v_{i,a_i}=c .
\qquad (1)
```

Local identifications and known constant offsets are allowed. Repeated contributions from **different** choices retain their multiplicities. Once the tuple is recovered, map back and check the entire old word including any helper gates. Accept only checked answers.

Fix an actual solution and pick any one other choice per table. The $b$ resulting differences are independent. Any nonempty zero sum would permit another solution by making precisely those changes. In particular $`r\ge b`$ on every unique input. An empty table rejects immediately. A singleton contributes a known offset. One may take the span of all differences and check the translated target against it, or just use the supplied coordinates without that reduction. With no tables left the target check suffices.

Apply the measurement rows to the verified word. On that event the bounded score is equality of the proposed address to the forecast. For $t$ measured bits its signed advantage against an independent uniform address is $`1-2^{-t}`$. On failure score zero at *every* proposal. This comparison is on the [generator's side](recovering-the-old-word-from-shifted-address-pairs.md#check-of-the-receiving-comparison) and needs no early bits supplied to the procedure. If a layout is known and both endpoints can be evaluated, a coordinate distinguishing the two verified endpoints also gives a cut on that input. No such layout is assumed available to an anonymous sampler.

For a polynomial caller fix the multiple of $`\log_2 L`$ in advance and decline for $d$ outside the allowed range. Use explicit polynomial bounds for the local interfaces as well. Verification on the original input is necessary even when the inferred tuple is unique under the representation. These conventions include malformed inputs, multiple answers and negative inputs. A uniform construction of the representation on every unique old formula would already give the missing search step via the isolation and verification in the linked reduction.

## Prior comparison and the explicit case

I used the November 23, 2026 v1 preprint by OpenAI Codex and Yichuan Wang, [Theorem 1](https://airaxiv.com/papers/pdf/2611.0031/?v=1#page=1) and [Lemma 4 with Section IV](https://airaxiv.com/papers/pdf/2611.0031/?v=1#page=3). Grant the rank-deficiency algorithm for affine disjunctions and its regular-pivot identity. The [table reduction](affine-tables.md#table-aff-the-third-row-and-the-first-affine-hole) handles tables of size three. The [sparse-core algorithm](sparse-core.md) already takes care of a unique affine core deterministically. Searching also under binary sumsets, affine selectors and group-labeled perfect matchings led to [AB-SATURATE](additive-blocks.md#ab-saturate-removing-a-whole-group-of-nonlinear-blocks) and [Goel, version 1.00, Theorem 1.1](https://hexagonmath.org/pdf/2611.01450v1#page=4). The latter comparison with modular counting fixes the group. Here even the number of *bits* labeling a matching can grow linearly. I used the pivot from the first preprint, without a priority or peer-review claim.

In fact explicit tables of **any** size already admit an affine-clause transfer. Pick an anchor in each table. Give each alternative a selector bit, taking the anchor if no bit is set. Substitute the resulting linear sums of differences in (1). Arrange the first alternatives so their differences are independent. This is computable by linear and partition matroid intersection. Such a transversal exists on the unique promise, since changing anchors leaves each table's difference span unchanged and the independence argument above meets Rado's condition.

After linear elimination, each nonfirst selector must be zero or the sum of all its predecessors in the same table must be even. Induction keeps at most one selector active. If there are $N$ selectors, this uses $`N-b`$ affine clauses. Projection of the linear solution space to the nonfirst selectors is injective by the choice of first differences. Their normals thus have rank at least $`N-r`$. Removing clauses decreases that rank by at most one per removal, so maximum rank deficiency is at most $d$. This route needs one selector per explicit alternative. The next argument requires only local weighted sums, even for the implicit tables.

## A top coefficient with balanced local weights

Work over a finite binary extension $K$ with $`|K|\gt 2b+1`$ and at least four elements. Introduce $r$ commuting square-zero variables. Write

```math
 E_v(z)=\prod_{j:v_j=1}(1+z_j),\qquad
 P_i(z)=\sum_a w_{ia}E_{v_{ia}}(z),\qquad
 \sum_a w_{ia}=0.
```

The last condition says the constant term of each $`P_i`$ vanishes. The rule $`E_v E_u=E_{v+u}`$ holds in the quotient. For $`G=E_{{\bf1}+c}`$ the quantity of interest is

```math
 T=[z_1\cdots z_r]\,G\prod_i P_i
   =\sum_{\text{tuples satisfying (1)}}\prod_i w_{i,a_i}.
\qquad (2)
```

Indeed only the all-ones index has a nonzero top coefficient. With a unique tuple this value cannot vanish if every weight is nonzero. For explicit tables pair off choices with weights $1,1$ and if necessary allocate one triple with weights $`1,\alpha,1+\alpha`$ for $`\alpha\notin\{0,1\}`$.

Vary a single weight and the last weight in the same table by adding one to both. The change in (2) equals the product of the other tables' selected weights if the true choice is in this pair, and zero otherwise. For at least three choices, exactly one change is nonzero for a nonlast choice, and all are nonzero for the last choice. The remaining two-way choices are a binary linear system. The independence argument gives a unique solution. This proves the decoder provided we can evaluate (2).

## Eliminating one variable per table

This part takes arbitrary polynomial circuits for $G$ and the $b$ factors with zero constant term. They need only give the correct representatives modulo the squares. Use the ordinary formal derivatives of the chosen representatives. Differentiation in characteristic two preserves the ideal of squares.

Take the first $b$ coordinates as pivots $x$, leaving $d$ free coordinates $t$. Replace $`P_i`$ by $`F_i=P_i+\gamma x_i`$. The determinant of the pivot Jacobian at the origin is monic of degree $b$ in $`\gamma`$. At most $b$ field elements are bad. The desired top coefficient as a function of $`\gamma`$ has degree at most $b$, so $`b+1`$ good values suffice to interpolate at zero. This holds also on inconsistent instances and after changing a pair of weights.

Fix a good value and solve $`F(s(t),t)=0`$ in ordinary formal power series with zero constant term for $s$. Degree by degree, the correction to the current homogeneous residual solves a linear system with the same invertible constant Jacobian. Write $`J=\partial_x F`$. The pivot identity becomes

```math
 [x_1\cdots x_b t_1\cdots t_d]\,G\prod_i F_i
 =
 [t_1\cdots t_d]\, G(s(t),t)\det J(s(t),t).
\qquad (3)
```

To see this, reduce the series modulo the squares. Every $`s_j`$ then squares to zero, so the translation $`x\mapsto x+s(t)`$ preserves the quotient. It preserves the top pivot coefficient since it cannot add a missing pivot. Now every factor $`F_i`$ has zero coefficient at pivot degree zero. To supply all $b$ pivots the $b$ factors have to supply one each, yielding the permutation sum of the Jacobian. This is the determinant in characteristic two. Only the constant pivot term of the prefactor participates.

For every subset of the $d$ indices substitute one common indeterminate $u$ at its members and zero elsewhere. Do this in the **ordinary** series before taking the right coefficient. All series may be truncated after degree $d$. Sum the degree-$d$ answers in $K$. A term missing an index occurs an even number of times. A term of degree $d$ missing none is precisely the required product. The implicit recursions commute with specialization by uniqueness. The derivatives are taken before identifying variables. For $d=0$ the single evaluation just uses constants. Determinants over the truncated ring can pivot on units since the constant matrix is invertible. A division-free determinant circuit also works.

Thus each good point costs $`2^d`$ times a polynomial in the description length, with space reused across subsets. The circuit values, formal derivatives and truncated coefficients all take polynomial work per subset. Use the least power of two above the field bound and construct an irreducible polynomial by trial and division, still polynomial here. The finite implementation instead uses a binary tower with polynomially bounded extension size. No determinant inverse at a singular specialization or enumeration of all possible table labels is required.

## Local choices supplied implicitly

For the deterministic unique case suppose each table consists of distinct polynomial-length local strings. Two distinct examples per nonsingleton table must be available, along with the following polynomial-size arithmetic circuits in characteristic two, constructed in polynomial time.

* Compute $`\sum_a E_{v_{ia}}`$, once as given and once with any specified bit of the local string appended to the label.
* Compute the label and the appended bit of each supplied example.

Read the parity of the number of choices at zero. If it is even, use weights one throughout. If odd, change the two examples to weights $`\alpha,1+\alpha`$ and keep weight one elsewhere. The sum becomes zero and every weight is nonzero. The changed circuits just add the two corrections. For any bit of the chosen tuple append a single check requiring that bit to equal one, appending zeros to all other tables' contributions. Use the *same* weights. Now (2) is nonzero exactly for a true one. This costs $`2^{d+1}`$ times a polynomial per bit, without enumerating alternatives.

For a perfect matching block give each edge $e$ an additive label $`v_e`$. In the alternating adjacency matrix put $`E_{v_e}`$ on each edge, adding parallel entries. Appending the incidence bit of one specified edge amounts to appending a one to just its label. The Pfaffian gives the required circuit since the signs agree and the products give the added labels modulo squares. The [division-free construction](pfaffian-prefix-quotients.md) eliminates successive pairs in an alternating matrix with an auxiliary series variable and constant unit pivots. Find a first matching by ordinary matching and try deleting each of its edges to find a second or certify a singleton. An empty graph on zero vertices has the unique empty choice. The argument needs no planarity, nor any bound on the number of matchings. A block with exponentially many internal strings still costs only its polynomial interface. Several components may each have such a description.

There is also a randomized extension without tuple uniqueness. Assume the witnessed difference spans of [AB-SATURATE](additive-blocks.md#ab-saturate-removing-a-whole-group-of-nonlinear-blocks) and let $`\nu`$ be the maximal number of independent switches from distinct tables. Use that construction to quotient out the saturated subfamily. With $r$ now denoting the original difference rank, the residual rank minus the residual number of tables is $`r-\nu`$. Every residual solution lifts by the saved switches. In the quotient one can choose independent differences from *every* remaining table, relative to any choice of anchor at each one.

Let $`a_i^0`$ be one fixed anchor per residual table and $`m_{ia}`$ distinct squarefree monomials encoding its local strings in private variables, for instance the incidence monomials of matchings. Require a circuit for the marked local sum, also after conditioning the choice string on any prefix. Use the factors

```math
      P_i=\sum_a m_{ia}\left(E_{v_{ia}}+E_{v_{i,a_i^0}}\right).
```

The second summand uses the same local sum with the labels set to zero and then multiplied by the anchor label element. On a negative instance every coefficient in (2) vanishes since all terms represent actual choices. On a positive instance, from one solution take independent switches at that solution. The product of the two-term factors on these switches contributes exactly one at the target. Each switch factor is a sum of at most two anchored differences by cancellation of the common anchor. Thus some product of the anchored differences contributes one. The monomials of different tuples are distinct, proving nonvanishing.

Evaluate at independent uniform field values with field size also greater than twice the total marking degree. A nonzero polynomial is missed with probability at most one half by the polynomial identity bound. At a nonzero evaluation restrict the monomial indices one bit at a time, always keeping a nonzero evaluation. The anchor in the second term stays the **original** one throughout. When one index remains per table, solve for a binary choice between that index and its anchor by elimination. A solution exists because their top coefficient is nonzero. Lift it and verify. Perfect matchings implement the restrictions by forcing or deleting edges and keeping all forced weights. The clock is $`2^{r-\nu}\mathrm{poly}(L)`$ for a trial. No assertion about arbitrary succinct relations follows from knowledge of linear spans alone.

## One more coupling at zero surplus

There is a sharp caveat about **where** to count the tables. Counting the rows of a determinant as independent tables would already encounter arbitrary old SAT at $d=0$, even for a matrix that is block diagonal apart from row and column permutations. The following reduction tracks the actual old words.

First give a bounded-fan-in circuit for the old clauses using AND and complemented wires. Implement $`C=A\wedge B`$ by exact-one clauses

```math
       (\neg A,C,P),\qquad(\neg B,C,Q),\qquad(P,Q,R).
```

The first two force $`P=A-C`$ and $`Q=B-C`$ as ordinary integers. The last forbids both differences being one and fixes $R$. Thus all extensions are unique. Require the final wire $F$ by $`(\neg F,\neg F,F)`$. This intermediate exact-one system allows repeated occurrences. Ensure each input is used by including a tautology if necessary.

For $m$ exact-one clauses use $`3m`$ private colors indexed by occurrences and $m$ common colors indexed by clauses. Form a bipartite multigraph with $`4m`$ rows and columns.

* For each variable put its occurrence positions in cyclic order with one row and one column per position. In the row at a position give the choice between its own column and the next column, encoding variable values zero and one. At a singleton use two parallel edges. Every perfect matching chooses the same value around each cycle, by the incoming condition at each column.
* Color the selected edge privately when its **literal** is false and by its clause color when true. Each edge thus has a public color from its own option.
* Add one separate row and column per clause with three parallel edges, one in each of its private colors.

Put a unit vector at each color, and require the XOR of the $`4m`$ contributions to be all ones in dimension $`4m`$. Every color must occur exactly once. Each clause must therefore have exactly one true occurrence, and the added row has exactly one way to use its remaining private color. This proves a bijection with the old words. Pair every edge with a new zero-label alternative in the same position. No solution can use one, since there are as many required colors as rows.

Over characteristic two put the sum of the group elements $`E_v`$ in each matrix entry. Each original edge with color $j$ and its alternative now contribute exactly $`z_j`$ together. **Every entry** has zero constant term. The top coefficient of the determinant counts old satisfying words modulo two. This holds by the permutation expansion, since a repeated color squares to zero. On a unique input, removing the colored edges for one of a variable's orientations, together with their zero partners at just one occurrence, gives its bit by the same query. Emptying one alternative means deleting its edge pair only, even at a singleton.

Thus an exact bounded polynomial evaluation of these special coefficients would give the missing genuine score. Use one copy for each old bit, check the assembled word, and apply the rows as before. Random evaluations with bounded error can be amplified over this polynomial list. Conversely the pivot proof counts only independent **blocks** of options before the XOR is imposed. The variation of a row that would break the column condition is unavailable to that proof. In particular the vanishing of the whole constant matrix does not supply the required factorization of its determinant. The full-rank color example makes the proposed extension a search target, without giving a lower bound for computing it.

## Signed control

The [implementation](../experiments/recovering_a_genuine_address_by_cancelling_choices.py) at `cc12cc3f1` checks (2) against enumeration with independent field weights balanced separately in each table. Among 128 instances there were 25 empty targets, 29 unique targets and 74 multiple targets. Of these 13, 5 and 29 respectively had singular initial pivot matrices. A second check uses two four-element binary planes with flat weights and hence zero linear part, reading all 16 targets.

The actual old source has eight four-choice tables and eleven checks. Every local span has dimension three and after removing **any** table the other spans still fill the eleven coordinates. Two bits and their AND implement each table lookup. The algorithm first solves (1), then runs the public gates and the five aggregate measurements. Its input omits any true assignment. In a separate control, enumerating the 65,536 possible payloads gives the same sole payload 15,767. There are 138 old bits including the gates. The forecast is 21.

The reduced power printer measures all 138, including the products, with five shares per row and padding 4096. It signs and shuffles 1,404,828 names and 5,790,407 proper ternaries. Both genuine words satisfy every clause. Use a uniform parity on the eight physical loop sites subject to separating the predicted difference. The 128 masks have mean separation one on the real pair and $`9/16`$ on an independent uniform address on the same print. A clean Git archive under Python reproduced the counts. This tests the explicit-table calculation with generating data. The implicit-table argument and the determinant boundary are mathematical arguments. Nothing here infers an arbitrary representation from scrambled clauses.

For comparison, the routine representation by one independent seven-choice table per proper clause and checks equating occurrences on $n$ used names gives $`r=3m-n`$ for $m$ clauses. Its surplus $`2m-n`$ can be linear. This prevents a uniform polynomial clock by that representation alone. The obligation on all genuine pairs stays open.
