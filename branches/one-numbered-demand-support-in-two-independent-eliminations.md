# One numbered demand support in two independent eliminations

**The two residual rows have the same Boolean coordinates, polarity and constant.** On both [thirteen-demand signings](thirteen-shared-demands-survive-every-single-record.md), the wrong mark permits 2,730 and 1,430 demand vectors separately, with empty intersection. A single reassigned site preserves those counts on the two separate supports and admits 990 common vectors on their union. At fourteen genuinely shared sites the wrong mark has a complete satisfying extension. That last input deliberately loses the promise.

## Inputs and limits of the check

The [independent replay](../experiments/check_one_numbered_demand_support_by_two_independent_eliminations.py) takes signed ternaries on the numbered **true** variable labels of `Demands(k)` or `Demands(k, spread=14)` at side ten. For SAT variable $i$ the zero-based diagonal label is $2i-1$. The program uses one-based names when writing signed literals. The only distinguished variable passed to the Boolean pin test is $y$, variable two. It runs in the original numbering and after a common random permutation of the diagonal names, sorting literals and shuffling the clauses. Group lookup, edge order, alphabet coordinates, the constant site and the graph are absent from the elimination. Generator data are used to construct controls and to check the recovered support afterwards.

Here is a separate sufficient certificate from the **ordered** written $M,s,p,t$ with $t=N/8$. Grant the [validated projection and trial tables](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#deriving-the-local-tables). For a candidate pin $`z_p=\beta`$, every short solution has $`a_i=T_{iii}`$ and passes each trial on at most three labels, with $`T_{ijk}=a_iT_{jjk}`$ imposed for each tried $i$ and all $j,k$. A contradiction in these tables already discards the pin.

* Generate candidate signed rows on the ordered labels by the public grammar. Try both constants, both schedules and the allowed sizes fitting $L$. Here a size means the side of the torus with the other printer parameters fixed. This is a polynomial template list. It does not search arbitrary label permutations.
* Require the falsifying setting of **each** proposed clause to be absent from its trial table under the same pin. Require that the opposing value of the proposed $y$ is absent as well. Leave a candidate unused if a required check fails. An inconsistency among validated necessary conditions suffices to reject the pin even if the guessed interpretation is wrong.
* The intended ordered layout supplies the checks. The marked column reads the true diagonal of $y$ by the [output comparison](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md). In a trial on a variable true label, a record disagreeing with a one has zero diagonal by conflict. At a zero the trial kills its contraction with that label, and conflict kills the contraction with its complement. The block sum then kills the disagreeing record. A falsifying triple kills all seven records of the clause whose diagonals must sum to one. This uses only the checked cubic identities. Additional table exclusions cannot invalidate an absent setting.

Thus the signed rows used below can be certified as necessary restrictions on those prints. The direct computation here starts at the literal tables. It does not store the full field print at 239,985 labels or discover the grammar in arbitrarily relabelled binary columns. The [general projection code](../experiments/shared_integer_from_numbered_cubic_tables.py) at `655985cc` uses a different approach, with all local moment equations and signed projections. This audit needs the exhibited relations alone. It does not infer that a larger moment system has projection dimension exactly one.

## Recovering the two rows

Seven excluded corners on a single triple force the padding bits to zero. Set them aside and group variables with identical neighbor sets in the remaining all-negative ternaries. On these inputs this gives $300+n+2$ groups of each size $q=3,5$ for $n$ free sites. Restrict to the local signed clauses and enumerate the indicator and prefix bits, at most eight bits per group. Exactly one indicator is selected, with a unique private completion for each choice.

Each all-negative table on three groups permits $q^2$ triples of symbols. To assign coordinates on a group $A$, take one incident table $(A,B,C)$ and two distinct symbols of $B$. Map a symbol of $A$ to the symbol producing the same $C$ on changing the first of those $B$ values to the second. In a field addition table with all nonzero coefficients this is translation by a nonzero amount, hence a single cycle over a prime field. Index that cycle starting at any point. Its indices are an affine change of field coordinates. Each group uses just one coordinate system across all its occurrences.

Verify every table explicitly in these coordinates. Fit

```math
                 u+a v+b w+c=0 \pmod q,\qquad ab\ne0 .
```

There is one fit per table. All $q^2$ allowed tuples satisfy it, so the equation describes exactly the allowed tuples. A signed shift clause has a negative input indicator, a positive output indicator and one signed control bit. The two polarities give a deterministic output for each input and bit. Fit the same form on the $2q$ possibilities with $w$ the **actual Boolean site**, not a new field variable for each occurrence. These fits again characterize the full table on the stated domain.

In each field, the 200 addition tables and $n+2$ shift tables give $201+n$ symbol pivots. Eliminate all symbols independently. Each single remaining row has zero constant and equal nonzero coefficients. Divide by their common value, then compare the **sets of IDs**. In the original numbering both have precisely the true labels for variables $`1,6,7,\ldots,n+6`$. The unit clauses after padding and marker substitution give $`b=y=\beta`$ and last bit $k$. Consequently both rows apply to the same integer

```math
      S=\beta+k+\sum_{i=6}^{n+5}x_i,\qquad
      \beta+k\le S\le\beta+k+n,\qquad
      3\mid S,\quad 5\mid S .
```

For $n=13$ the existing [Lean lemma `opposite`](../lean/ConditionedAffineCharacterGram.lean) yields $`\beta=k`$. At $`\beta\ne k`$ this is just the absence of a multiple of fifteen between one and fourteen inclusive.

## Counts and full extensions

The counts are for demand vectors, with each freely selected vector counted once regardless of flow multiplicity. The replay enumerates the projection and back-substitutes a whole satisfying word for **each** surviving vector on each intended input. Free field columns take zero in the fitted coordinates. Unit propagation fixes prefix bits. Remaining dummy bits take zero. The final check rereads every signed clause.

| Free sites | $`(k,\beta)`$ | Modulo three | Modulo five | Joint |
|---|---|---:|---:|---:|
| 13 | $(0,0)$ or $(1,1)$ | 2731 | 1574 | 1 |
| 13 | $(0,1)$ or $(1,0)$ | 2730 | 1430 | 0 |
| 14 | $(0,0)$ | 5461 | 3004 | 1 |
| 14 | $(0,1)$ or $(1,0)$ | 5461 | 3004 | 1 |
| 14 | $(1,1)$ | 5462 | 3381 | 14 |

The first print has 3,964 variables and 33,151 clauses. The second has 3,976 variables and 33,195 clauses. On either opposite pin in the latter, all fourteen free bits equal one and $S=15$. The reconstructed words in the original numbering, one byte per SAT variable in increasing order, have SHA-256 `573c960c1af704b9febf597d1d2b094e958640017ed25e88339057896b8993f1` for $k=0$ and `526979a01b54f56d0c9564f72a3e19160d1d8dbc82113e77393ba7cce27f0db4` for $k=1$.

For the changed-support check, replace the first free bit in just the ten order-five shift clauses by a private dummy. Its padding clause is always true. Each field still sees thirteen free bits, twelve in common. At the wrong mark let their common weight be $w$ and the two remaining bits be $u,v$. Then $1+w+u$ is divisible by three and $1+w+v$ by five. The possible $(w,u,v)$ are $(4,1,0)$ and $(8,0,1)$. Thus $`\binom{12}{4}+\binom{12}{8}=990`$ vectors survive jointly. On the union, each individual count doubles. The checker also restores a full satisfying assignment per changed case. Equal list lengths and the two separate rejection counts would have missed this fault.

## Verification

Run `python3 -B experiments/check_one_numbered_demand_support_by_two_independent_eliminations.py` at `c0ed6528`. The signed archive passed all twenty pin and layout comparisons. Its [single-record predecessor](../experiments/check_each_record_of_the_two_shared_charge_graphs.py) also passed both signs, 14,484 lifts per sign. Lean 4.19 rechecked `ConditionedAffineCharacterGram.lean` at trust zero. The separate [parent replay](../experiments/check_a_common_integer_in_two_linear_projections.py) at `655985cc` passed its 1,596 local and 128 orientation tests and all eight replies on its 1,130,296-row small printed control. The literal eliminations and extension checks here are Python tests and mathematical arguments.
