# How many public programs can one reader cover at once?

December 16, 2026 · Family 947 · r1861 · `MISS`.

The [one-program comparison](what-changes-when-all-opposite-collisions-share-one-program.md) left an order-of-quantifiers issue. May the number of programs needed for a simultaneous collision depend on the growth exponent of the reader menu? For full lists of parity requests on candidate indices, the exchange has an exact threshold. The measured replies are direct functions of public clauses and pins. No simulation cost or membership-only restriction is involved.

## Decision

Use one formula $F$, one padded size and $h$ slots, with $h$ a positive constant. In each slot one public program specifies $`m=2^K`$ distinct prefixes of equal length, in a known order, with $`K\ge1`$. Each of its $`2m`$ requests asks about the same solutions. If a solution has index $i$ in the list, its reported bit for position $`(u,b)`$ is

```math
Y_i(u,b)=b\oplus\langle u,i\rangle,\qquad
u\in\mathbb F_2^K,\quad b\in\{0,1\}.
```

Index and position start at zero. Positions and slot numbers are public. Normalize away any fixed public polarity. The list admits an extension only through the given prefixes. The whole block of requests is forced if and only if exactly one index extends, possibly with many satisfying suffixes. Two distinct indices differ on at least one unit mask. Every forced block has exactly $m$ answers of each kind.

A deterministic bit reader sees the **entire program and both trials**, including the current position. Allow the true preceding slots with all their labels, even though normal single-input readers lack that feedback. No truth from inside the current slot or future programs is supplied. All computation, including retained state on any proposed feedback, has a uniform polynomial clock.

Write $`c_{iv}`$ for the signed correlation of reader $v$ with label $i$ in the current block, the average over the $`2m`$ positions of $`(-1)^{Y_i(u,b)+R_v(u,b)}`$. For a forced block take the extending index. Fix $`0\lt\delta\le1`$. The test wants, for every reader, at least one slot with **absolute correlation strictly below** $`\delta`$. The good slot may depend on the reader.

* For $`G\lt(m\delta^2)^h`$ uniform polynomial readers there is a deterministic polynomial algorithm that finds a verified satisfying assignment or, on a satisfiable formula, produces a polynomial list containing a true sequence of $h$ forced blocks meeting the test for **all** readers. It never accepts an unsatisfiable formula.
* For $`\delta=2^{-a}`$ with $`0\le2a\le K`$ integral, a uniform menu of **exactly** $`(m\delta^2)^h`$ readers defeats this test on every forced sequence. This requires only the slot and position inputs. The count is polynomial for polynomial $m$ and fixed $h$.

In the first case the location of the true sequence need not be known. No claim that an arbitrary reader menu leads to a failed search is assumed or proved. With a true sequence, in each reader's good slot its accuracy differs from half by less than $`\delta/2`$. The fraction of opposite pairs with identical replies is at least $`(1-c_{iv}^2)/2\gt(1-\delta^2)/2`$ by the [balanced identity](balanced-forced-answers-against-every-public-reader-at-once.md#density-and-the-earlier-integer-test). At $`\delta=1`$ this is exactly the collision question. For small $`\delta`$ the guarantee is local to one **whole** header per reader.

## Charging repeated public choices

The signs of the $m$ labels are orthonormal under uniform position measure. The product of the signs of any two different labels is a nonconstant Walsh character of $u$. Hence for every reader, with its information fixed at the start of the slot,

```math
\sum_i c_{iv}^2\le1.
```

This is the ordinary Hadamard list bound. I grant the [Goldreich–Levin comparison, Impagliazzo et al., Theorem 5.2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IJKW09/IJKW10.pdf#page=24) for finding large positive correlations, and the [earlier flat quadratic signs](self-dual-bent-phases-on-two-sided-walsh-expanders.md). All positions can be evaluated explicitly here. The use of the bound is in pricing deletions chosen **before** any extension facts are given.

Use the [candidate index search](deleting-the-least-supported-public-witness-index.md#the-search-without-feedback) with list size $m$. Start with weight one on every reader. During one run keep those weights fixed. At any attempted deletion present the prefix list and evaluate all replies. With incoming weights $`w_v`$ delete a prefix whose index minimizes the cost

```math
C_i=\sum_v w_v c_{iv}^2,\qquad
m\min_i C_i\le\sum_i C_i\le\sum_v w_v .
```

Record the attempt, proposed true label and child weights $`w_v c_{iv}^2`$ using the deleted index. The labels and weights are hypothetical. They are used only for the restart that guesses this particular loss. If using a permutation of the prefix ranks, delete the **preimage** of the minimizing index.

Double prefixes and prune to at most $`m-1`$ at each depth, then check every remaining word. On failure restart the whole search from the empty prefix once per recorded deletion with its proposed history and child weights. After $h$ failed slots save the proposed path. On any YES input with no verified return, follow the first deletion in each run that loses the last viable prefix. Doubling cannot cause that loss. All $`2m`$ queries at this one deletion were forced to its index, so this path is genuine, including any earlier labels given to later readers.

Let $`c_{jv}`$ now use the deleted index of slot $j$ on this path. The invariant gives

```math
m^h\sum_v\prod_{j=1}^h c_{jv}^2\le G .
```

One reader attaining absolute correlation at least $`\delta`$ in every slot would violate the strict bound on $G$. The product argument remains valid under arbitrary changes of strategy after each previous full block. Giving earlier **positions** within the current block changes the conclusion. A reader seeing the $K$ true unit-mask bits can compute the entire remaining row.

There are at most $`nm`$ deletions per run on $n$ variables and at most $`(1+nm)^h`$ runs or terminal guesses. Each deletion costs $`2mG`$ calls plus polynomial work to compute all correlations and print the trials. The weights have denominator dividing $`(2m)^{2h}`$. Every proposed history, including any wrong guesses, is charged. The [same proper source construction](deleting-the-least-supported-public-witness-index.md#what-the-readers-see) tests all prefix matches and uses the unique matching rank, a parity gate and the requested offset bit. It has one mask on the marked variable and its position can be selected by one-hot unit pins. Both signs, all unused gates and a bypass for the original source can be kept fixed throughout.

## Equality using only the slot and position

Split the $K$ coordinates of $u$ into $a$ pairs and $`K-2a`$ remaining bits. For each remaining-bit string $z$ let a table return

```math
b\oplus\langle u_{\rm rem},z\rangle
\oplus\sum_{\ell=1}^a u_\ell u_{\ell+a}
\pmod 2 .
```

Its correlation with index $i$ is zero unless the remaining bits of $i$ equal $z$. In the matching case the absolute correlation is $`2^{-a}`$. Each pair contributes the four-term average $`(1+x+y-xy)/4`$ for linear signs $`x,y\in\{1,-1\}`$, of magnitude one half. The other coordinates contribute one. For $a=0$ these tables are just the labels.

There are $`2^{K-2a}=m\delta^2`$ choices per slot. List all products of $h$ choices. On any sequence of forced blocks one reader takes the matching string in every slot. This is a uniform, fully charged menu even if the witness indices are unknown to its generator. The upper bound uses the known slot number and ignores feedback.

## Which order of quantifiers matters

Measure $p$ as the capacity in bits of the public program payload. The full trial length is bounded by a fixed polynomial in $p$ and includes the position data. The following distinction holds on this encoding.

**Fix the menu exponent first.** If $`G\le p^d`$, take $`0\le\beta\lt1/2`$ and a constant $h$ with $`d\lt h(1-2\beta)`$. Supply a payload of $`p=n^B`$ bits for input length bound $n$, where the integer $B$ is large enough that $`d\lt h(1-1/B-2\beta)`$. Reserve a constant fraction of this payload for prefixes of length at most $n$. Choose $K$ with $`m=\Theta(p/n)`$ fitting that fraction. With $`a=\lfloor\beta\log_2 p\rfloor`$ the strict menu bound holds eventually. This supplies an inverse-polynomial correlation target when $`\beta`$ is positive. All gates and workspace are still polynomial in $n$.

If the simultaneous tests fail at all sufficiently large sizes, the deterministic search now solves SAT, since unsuccessful search on YES would supply a true test. Conversely, a SAT solver would read trial one and give a correct single voter. Thus for this range of exponents the universal existence of adverse sequences at arbitrarily large lengths is equivalent to $`P\ne NP`$. Restricting $p$ to the padded sequence causes no difficulty because every input of length $n$ has its designated size. When $`d\ge h(1-2\beta)`$, the explicit product menu eventually fits in $`p^d`$ on this prefix layout and prevents the test. These exponents refer to payload capacity. A different length convention has to convert the exponents.

**Fix a bound on the number of programs first.** For unrestricted polynomial menu exponents, no fixed $h$ can work on the Walsh layout alone. More generally consider arbitrary public programs with polynomially many enumerable positions, including the [census test](what-changes-when-all-opposite-collisions-share-one-program.md). If parallel SAT vectors can be listed, let $D$ bound the list size from that test for one program. All $`D^h`$ assignments of list positions to public slots cover every forced sequence. Even without explicit slots use the header bits as keys. Any $h$ distinct keys admit at most $`h-1`$ coordinates separating them, by repeatedly splitting a nonsingleton class. Enumerate all such coordinate lists and all mappings from their patterns to the $D$ indices. For fixed $h$ this still costs polynomial time. Repeated keys take the same index. Conversely the one-header lower test is already among the allowed tests. This verifies why a fixed bound on headers with **arbitrary** menu exponent leads back to parallel enumeration in the larger family.

This leaves the same missing operation. A general polynomial reader might always find a satisfying continuation. The threshold proves a tradeoff on the failed-search side, with an unconditional reader obstruction at equality. It establishes no adverse input against every such reader. Neither class objective changes.

## Checks

[CommonHeaderProducts](../lean/CommonHeaderProducts.lean) at `57f817ad6` checks the weighted deletion from the row inequality, the product budget, the strict miss and the paired-sign identity. Lean 4.19.0 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound` for the four printed declarations. Walsh orthogonality, the genuine-path argument, compilation, complexity costs and the product construction are handwritten.

[The signed replay](../experiments/bent_reader_limit_on_a_common_sat_search.py) at the same revision checks 116,280 entries of the quadratic tables through eight mask bits. Across all 65,536 functions of sixteen positions, respectively 32,768, 25,488, 7,168 and 112 reach absolute correlation one half on zero, one, two and four indices. No other count occurs.

For $`m=8`$, $`h=2`$ and $`\delta=1/2`$, remove the product voter with upper-bit pair `10`. The search succeeds on 254 of 255 nonempty truth sets. On the remaining singleton it loses rank four in slot zero and rank zero in slot one. Both genuine losses have the same viable prefix. My first test harness used the label as its array index after a slot permutation and failed this check. The published code applies the inverse permutation. Adding the fourth voter succeeds on all 255 nonempty sets in this control. Empty input is rejected either way. A separate seven-reader run with genuine inter-slot feedback on 36 inputs yields 30 direct successes. Of 96 proposed paths on the other six, nine are true.

For the singleton replay use a compact [ordinary hash body](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py). Seven proper clauses force the low three bits to the integer one. Bit four stores the slot. Four clauses copy the low bit with this slot toggled into bit five. Bit six is free. The selected rank uses bits three, two and five in increasing significance. Here the position is read from the mask on the tag's constant and three raw names, with the selector encoded directly in those mask entries. All other fields stay fixed within each header. There are 2,087 lifted names and 7,858 active clauses. Both polarities and both old words were checked against both arms on all positions for 256 complete returns. The normalized signed score numerators in table order `00,01,10,11` are $`(0,0,8,8)`$ and $`(8,0,8,0)`$ over sixteen. Only the deleted reader attains eight twice. The opposite-pair collisions are 32 of 64 at zero correlation and 24 of 64 at half. Direct enumeration from the received source and its pins scores sixteen twice. This latter solver is an explicit finite control only.

```sh
python3 -B experiments/bent_reader_limit_on_a_common_sat_search.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CommonHeaderProducts.lean)
```
