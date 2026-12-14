# Short activity lists on recovered guard orders

December 14, 2026. Family 885. For an already acquired order, the affine outputs and the changes to the remaining guards determine a finite table. When polynomially many entries are live at every step, a deterministic algorithm computes a minimum list of Boolean tapes per syndrome that hits **every** possible final quadratic. This includes [the recovered components](recovering-hidden-polar-components-before-ordering-the-guards.md) with logarithmic support sizes under the hypotheses below. It also works on some orders of linear cut rank.

If the list is to be fixed **before seeing the guards**, even one affine output can require quadratically many bits of field data across the tapes. This lower bound is sharp in order for logarithmic field degree compared with an existence argument. Uniform deterministic construction of a polynomial list for arbitrary deep orders with logarithmically many outputs is still open.

## Before seeing the guards

Grant [the interpolation and witness rule](one-affine-guard-per-bit-with-logarithmically-many-readouts.md) at `fa897b21f`. For $m$ flags, setting $`x_i=1`$ requires an affine guard $`g_i(x_{\gt i})=1`$. Backwards substitution $`x_i=z_i g_i`$ maps independent Boolean controls $z$ onto the legal flags. Use the unique multilinear interpolant in $z$ of the test indicator. A field tape $T$ is one evaluation of this interpolant in characteristic two. Nonzero permits checked descent. A zero, on its own, is inconclusive.

The [general predicate lower bound](how-many-random-bits-for-one-ordered-guard-test.md) counts a space of dimension $`2^m`$. Restrict now to one affine test and allow the guard coefficients to vary. Take $r$ heads followed by $s$ free bits. A binary $`r\times s`$ matrix $M$ specifies the head guards as the corresponding parities of the free bits. Requiring odd head parity has interpolant

```math
 P_M(T)=\sum_{i=1}^r\sum_{j=1}^s M_{ij}T_i T_{r+j}.
```

This follows on Boolean arguments and the expression is multilinear. Any nonzero entry permits a hit using just those two flags. For $L$ predetermined tapes over a binary extension of degree $d$, collect the $`Ld`$ output bits. This is a binary linear map of $M$. If $`Ld\lt rs`$, some nonzero matrix gives zero on every tape. Taking the balanced split gives the necessary condition

```math
 Ld\ \ge\ \lfloor m^2/4\rfloor .
```

It also holds for a list with different binary extension degrees on replacing the left side by their sum. The conclusion concerns tests requiring a nonzero evaluation on a common list. Looking at the matrix itself would supply a witness immediately. With one specified split, $`r\lceil s/d\rceil`$ tapes suffice for this family. In each tape set just one head to one, put a binary independent field basis on a block of up to $d$ leaves and set all remaining entries to zero. This reads the corresponding matrix segment. The lower bound also extends to rare targets by using a separate chain with the first bit required one. Its disjoint product multiplies the response. Charge just the remaining flags to the bilinear construction.

For comparison, count all ordered guard lists and $k$ affine truth tests on $m$ bits, including constants. There are at most $`2^N`$ settings with $`N=m(m+1)/2+k(m+1)`$. For $`m\ge2`$ choose $`d=\lceil 2\log_2 m\rceil`$. The [original degree estimate](how-many-random-bits-for-one-ordered-guard-test.md#a-direct-count-from-the-enabled-flags) gives failure at most $`m/2^d\le 1/m`$ per independent tape for each feasible setting. Hence $`\lfloor N/\log_2 m\rfloor+1`$ tapes suffice simultaneously by a union bound. This is nonuniform existence, matching the lower bound in order for $`k=O(\log m)`$. For bounded control degree, the [archived small-bias transfer](low-degree-source-seeds.md) already gives explicit polynomial lists by [Viola, Theorem 2](https://www.cs.columbia.edu/~viola/papers/d.pdf#page=3). Indeed the product of $k$ indicators of degree at most $D$ has degree at most $`Dk`$, so when nonzero it accepts at least a $`2^{-Dk}`$ fraction. Fixing the other bits leaves a top monomial and at least one hit. Approximating the sign expectation of each parity of tests to additive error below this fraction suffices by the signed character expansion. The forced chain can have degree $m$ even at one output.

## Deterministic lists after seeing the order

Now the order, guards and linear syndrome columns are supplied. The affine offsets and the last quadratic may be chosen after computing the lists. Write $`g_i=a_i+\sum_{j\gt i}A_{ij}x_j`$ and let $B$ be the $`k\times m`$ syndrome matrix. At a cut between earlier flags $I$ and a legal suffix $J$, the key is

```math
 \big(A_{I,J}x_J,\ B_Jx_J\big).
```

This is a trellis state. Compare [Forney, Theorem 10.2](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/1b67ae9f5c124c3bd56c8649afa5af47_chap10.pdf#page=5) for linear block codes. Legal words here need not form a linear space. Use the following refinement of [R1](readout-frontier.md#r1-affine-guards-on-a-directed-acyclic-graph) and [guarded moment propagation](guarded-cascade-moments.md). Within every key store actual words giving a basis of all evaluations of squarefree monomials through degree two, including one. For affine outputs alone degree zero suffices. Start on the empty suffix. Try each permitted next bit. Its allowed values depend only on the key since its guard is a constant plus the corresponding key entry. Delete that entry, adding the column of the bit to the remaining entries and the syndrome if it is one. Merge equal keys by binary elimination.

Inductively all legal suffixes within one key are represented. Extension by one fixed bit sends degree-two evaluations linearly to degree-two evaluations, since every new monomial reduces to an old monomial or zero. Hence each extended evaluation lies in the span from the stored words and every surviving key has a representative. At the end, hold the list for each syndrome. Every listed word is also a Boolean tape, since setting the controls equal to a legal word realizes that word. Any additional quadratic in the original variables pulls back under the invertible affine chart without increasing degree. Include a constant flip to ask either sign. If the test is one anywhere in the fiber, it is one on at least one representative by linearity. Conversely any smaller collection misses a test. Its evaluation span is strictly smaller, so there is a linear functional killing that collection and nonzero on an actual word. This is minimality for **Boolean** tapes evaluated as their own words. It applies separately to each syndrome, since a Boolean tape has only one output. A target-only backtrace may change that word and lose a later test.

Let $R$ bound the number of live keys at every cut. With $`M=1+m+\binom m2`$, each of $m$ stages extends at most $`2RM`$ words. Straight elimination on $`O(M)`$-bit rows uses at most $`O(M^2)`$ bit operations per candidate, apart from polynomial key handling. The [implementation](../experiments/ordered_activities_from_guard_signatures.py) at `1553a00c2` aborts at a supplied key cap, distinguishing overflow from an empty requested fiber. The clock is polynomial on every input with a polynomial cap. The sufficient bound

```math
 R\le 2^{k+w},\qquad w=\max_{I,J}\mathop{\mathrm{rank}}\nolimits A_{I,J}
```

can overestimate dramatically. Give each of $h$ heads its own distinct leaf guard. Put the leaves last, with each requiring its successor and the final leaf free. There are only $`h+1`$ leaf words despite rank $h$ in the middle. Requiring the first head forces the entire leaf chain, leaving $`2^{h-1}`$ legal words. At $`h=32`$ the peak was 33 keys and 497 representatives remained on target, exactly the degree-two dimension on 31 free bits. Removing the leaf-chain dependencies gives $`2^h`$ keys at the same cut. This defeats that state cap even though one witness is immediate.

## A bound for the recovered components

Grant the hypotheses and the actual solver in [the grouping proof](recovering-hidden-polar-components-before-ordering-the-guards.md) at `06041f9e8`. Use $D$ for the fixed per-group excess and $`k_0,r`$ for the original affine budget and crossing rank. Suppose additionally that each **finest** support has dimension at most $b$. The computed groups have size at most $D$ pieces, hence support dimension at most $`Db`$. Their crossing rank $`r'`$ and the number $k$ of affine outputs on the recovered chart satisfy

```math
 r'\le (1+D^2)r+k_0,\qquad k\le k_0+r'.
```

For this particular order one can take

```math
 R\le 2^{k+Db+r'} .
```

Here is the argument allowing the actual unary insertions to mix groups. Work in the linear forms on the original primary space. Write $U$ for the direct sum of computed supports, $C$ for the span of affine row normals and $`H=C\cap U`$. For group $G$ write $`H_G=C\cap U_G`$. By definition $`H/\sum_G H_G`$ has dimension $`r'`$. All constant offsets disappear when comparing two words.

Read [fill](../experiments/inserting_unary_guards_between_ordered_polar_planes.py) and [chart](../experiments/recognizing_a_mixed_guard_span_with_one_extra_quadratic.py) in their construction order, which builds the suffix first. Products of each group are contiguous before inserting unary and free slots. The flag and guard normals of a nonlinear product belong to its plane. The optional free slot for its new guard uses that same guard normal. A unary inserted while processing a plane lies in $H$ and in the span of the planes seen so far including that plane. Unary directions outside the full support and the remaining free completion only enter after all nonlinear products. Thus if a remaining guard is nonconstant there is a current group $G$. Suffix slot normals lie in the completed supports plus $`U_G`$. Every remaining nonconstant guard normal belongs to $`U_G`$ plus future supports. Every earlier slot in the displayed flag order belongs there too, except for unaries from $H$ or completion slots. The completion slots outside $U$ are independent modulo $U$ and have zero coefficient in the guard expansion.

For any remaining guard, subtract its earlier-slot part in the flag basis to obtain its suffix part. Projection of the latter onto completed supports can come only from projecting $H$. Modulo the sum of completed $`H_J`$ these projections have dimension at most $`r'`$. The current support adds at most $`Db`$ dimensions. Compare two suffixes of the same partial syndrome by padding both with zeros on the earlier flags. They kill all disabled flag coordinates and their difference kills the affine output normals. These together generate $C$ because the chart products have independent polars and the remaining rows are affine. The difference therefore kills each completed $`H_J`$. At a fixed partial syndrome the changes to all remaining guards take at most $`2^{Db+r'}`$ values as claimed. A cut with no nonconstant guard needs only the syndrome.

Consequently when $`b,k_0,r=O(\log m)`$ with fixed constants, the key cap can be chosen polynomially. Acquisition stays with the grouping solver. No extra partition is supplied. The small-group case also admits direct enumeration within each recovered group and tracking the crossing parities. The table bound shows why the already returned chart works without arranging the equations again. The excess alone does not bound $b$.

## Checks and downstream use

The [field tape comparison](../experiments/how_many_field_tapes_for_an_affine_guard_test.py) at `da1809282` gave the following controls.

* With indices starting at zero, take chains $`(0,3),(1,2)`$ and require odd head parity. The interpolant $`T_0T_3+T_1T_2`$ vanishes on every geometric sequence. Appending a forced chain of length eight leaves four legal words. All 4,096 scaled geometric tapes over the 64-element field missed.
* For three heads and three leaves take every off-diagonal matrix entry. Every row and column has even sum, and interchanging head and leaf indices in each pair preserves the sum of their positions. Thus all tapes $`T_i=c+ab^i`$ vanish. With a forced six-bit suffix there are 12 legal words and zero hits among 4,096 such tapes over the 16-element field.
* At field degree six, successive squares identify positions zero and six. Requiring odd parity on those two of 12 free bits defeats all 64 seeds despite 2,048 legal words. With a single forced length-12 chain, 63 of 64 shared tapes hit its unique word.
* Six packed tapes over the four-element field handled all 4,095 nonzero three-by-four matrices. Removing any tape cost two ranks. On 32 flags, 36 prescribed seven-bit tapes at seed 37 gave rank 251 and a 142-term missed matrix. On 64 flags, the first three canonical [large-field orbit seeds](../experiments/a_short_fair_clock_for_ordered_guard_syndromes.py) used degree 256 and gave rank 768. A 395-term matrix defeated all three, then seeds three through eight all hit. The failure of that truncation is compatible with the full randomized guarantee.

The [direct Boolean check](../experiments/check_boolean_lists_before_a_last_quadratic.py) at `1553a00c2` matched 49,152 target and degree cases on three flags. Every one of 36,876 retained tapes gave its intended syndrome in the field reader. Ordinary affine descent changed 6,174 words. The degree-two list therefore uses the original words directly. At 11 and 22 bits, the [mixed orders](../experiments/checking_the_readout_after_recovering_mixed_polar_families.py) had 12 and 4,096 direct solutions. The retained 12 and 79 words had the full respective evaluation ranks. The paired 36-bit example of `64fd3d202` retained 124 words with only 12 simultaneous keys at rank seven.

The [receiving search](../experiments/a_hidden_dense_or_product_test_on_signed_guard_orders.py) at `20c719b94` imported this list after exposing the extra condition with `9a6c6fb03`. The [signed replay](../experiments/check_deterministic_activity_lists_on_signed_guards.py) at `f3ca3633e` separately expanded **all** its retained hits and checked every original clause on both signings. The paired control uses `57fd05735` without a further quadratic. Counts in the table are per signing.

| Input | Clauses | Peak keys | Retained | Hits | First primary integers |
|---|---:|---:|---:|---:|---|
| Dense quadratic | 13,434 | 62 | 79 | 42 | 1710551 and 1579479 |
| Product | 11,781 | 57 | 79 | 79 | 69747 and 69746 |
| Forbidden | 12,671 | 62 | 79 | 0 | none |
| Paired affine | 14,999 | 12 | 46 | 46 | 2303168 and 16670391 |

The clean archive at `f3ca3633e` also passed the 256 fixed-host patterns, 2,048 assignments and the odd parity control with direction counts zero at the center and two on each outer triple. The [Lean file](../lean/GuardSignatureQuadratics.lean) at `da1809282` imports `WeightedPairPin.linear` from `23731b18c`. Theorems `prepend`, `sum` and `hit` prove preservation of an XOR representation by a common next bit, transfer to a sum of monomials and extraction of a listed hit. They assume the representation. The key construction, elimination, cost and group hypotheses are proved above on paper. Lean 4.19 reported only `propext` and `Quot.sound`. Use a fresh directory for the compiled import.

```sh
python3 -B experiments/how_many_field_tapes_for_an_affine_guard_test.py
python3 -B experiments/check_boolean_lists_before_a_last_quadratic.py
python3 -B experiments/check_deterministic_activity_lists_on_signed_guards.py
cd lean
export LEAN_PATH=$(mktemp -d)
lean --trust=0 -DwarningAsError=true -o "$LEAN_PATH/WeightedPairPin.olean" WeightedPairPin.lean
lean --trust=0 -DwarningAsError=true GuardSignatureQuadratics.lean
```

The deterministic transfer is conditional on the acquired chart and the live key bound. The field dimension lower bound is specific to a universal list. Neither resolves unrestricted witness search or P versus NP.
