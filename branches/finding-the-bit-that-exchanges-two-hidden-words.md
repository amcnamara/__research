# Finding the bit that exchanges two hidden words

December 16, 2026. Family 947, BIAS. There is a direct polynomial chooser on a class of properly signed inputs that can carry an **arbitrary uniquely satisfiable payload**. Neither word nor any value in that payload is supplied. A single extra gate can defeat this choice. The [general corrected cut](two-public-words-with-a-local-correction-to-the-cut.md) and both class objectives remain open.

## What the chooser gets

Given the number of coordinates and the proper triples, assume precisely two full satisfying words $x$ and $y$. In the [program](../experiments/finding_an_exchange_direction_without_the_two_public_words.py) each literal is signed and numbered from one. Masks index the same physical bits from zero. All auxiliaries count. Every return can be evaluated, even on a nonsolution, by the indicated parity and an optional fixed truth table on a bounded number of raw positions. All preprocessing is charged. On the successes here it can be much easier to locate a position of difference than to obtain the values there. A polynomial separation of these computational tasks is not assumed.

Write $`d=x+y`$ over $`\mathbb F_2`$. A translation by any nonzero $u$ that takes solutions to solutions has to send $x$ to $y$. It must be $d$. This uses the exact promise. In particular no count of the solutions is required by the chooser.

This is a special case of a semantic symmetry in the terminology of [Anders, SAT 2022, Section 2 and Lemma 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol236-sat2022/LIPIcs.SAT.2022.1/LIPIcs.SAT.2022.1.pdf#page=5). Checking literal permutations of the clause set alone can lose this symmetry. We grant the more general polynomial subspace stabilizer for a unipotent matrix group described in [O'Brien, Section 9.1, page 16, reporting Costi](https://www.math.auckland.ac.nz/~obrien/research/andrew.pdf#page=16). The public representation to which that algorithm applies, its possible loss of semantic symmetries and the conversion of incomplete information to an actual choice need separate checks. The following direct calculation also specifies the implementation. No priority claim.

## A list, even without verification

A useful protection against misleading auxiliary gates is that an **incorrect guess of the entire difference is neutral** in one particular experiment. For a guess $u$, draw a uniform mask $a$. Use it unchanged for a zero guess. Otherwise take any index $j$ with $`u_j=1`$ and return the parity with mask

```math
 a'=a+(1+a\cdot u)e_j .
```

On the true difference this gives

```math
 a'\cdot d=a\cdot(d+d_j u)+d_j .
```

The mask always separates when $`u=d`$. At every other guess it is fair, since $`d+d_j u`$ is nonzero. Thus the advantage is exactly half the hit probability. One can use every entry of a random list, padding to a power of two with zeros and selecting a uniform address. This works even for guesses derived from an impossible branch. No verification that a candidate preserves the solutions is needed in this experiment. [UnverifiedExchangeDirection.list](../lean/UnverifiedExchangeDirection.lean) checks the entire signed sum over these addresses and independent masks, including repeated entries and padding. It does not check which guesses a given algorithm finds.

If one already knows that a small set $D$ contains $d$, there are several choices.

- Solve $`a\cdot u=1`$ simultaneously for $`u\in D`$. On success use $a$. This always works for one or two distinct nonzero proposed directions.
- For an incompatible list of size $s$, $`k\le\lfloor\log_2 s\rfloor+1`$ masks suffice to get a nonzero signature on each direction. Repeatedly pair one mask to one with at least half the remaining directions. In order of increasing coordinate assign the bit getting at least half among those whose last one occurs here. Remove the paired directions and repeat. Take the sum indicated by $k$ independent random bits. Replace the all-zero selection with fresh fair parity. Each proposed direction is separated with probability $`1/2+2^{-k-1}`$.
- If the list comes from a constant number of prescribed branch bits, use the correction below. It can give certainty even when the simultaneous equations fail.

For the second method, knowing a polynomial **bound** on possible directions does not provide the list. If the only information about $d$ is that it can be any nonzero vector of a specified $k$-dimensional space, an ordinary parity can pair to one on at most $`2^{k-1}`$ out of $`2^k-1`$ directions. Averaging gives the same ceiling on worst-case separation by randomized parities using only that information. The comparison concerns the available list. Formula-specific effects or nonlinear corrections can change it.

## Linear algebra on the public constraints

First allow a short list of pins. Resolving two triples identical except at one opposite literal gives the common binary. Remove rows it subsumes. Propagate units including the pins. These are equivalences on the surviving assignments, with all pinned positions fixed. An unmentioned live variable already gives a unit shift.

For each remaining clause use its failure indicator in squarefree binary polynomials. A positive literal at $i$ contributes $`1+X_i`$, a negative one contributes $`X_i`$, and the factors multiply. Let $W$ be their span. If it contains one this branch is impossible. Eliminate a position from an affine equation in $W$ by substitution into the whole span, keeping the inverse affine chart. Repeat. This never raises degree, the solutions remain in bijection and a direction lifts through the linear part of the chart. The common zero locus of the final span, in free variables, still specifies exactly the surviving solutions via the chart.

Let $`P_j`$ consist of polynomials of degree at most $j$, zero for negative indices. Use an echelon basis of $W$ with pivots of highest degree first in each row. Its rows of degree at most $j$ span $`W_j=W\cap P_j`$. Put $`\Delta_a f(X)=f(X+a)+f(X)`$. Translation preserves degree and the difference lowers it by at least one. In particular the matrices of the coordinate translations are unipotent and triangular together.

For $`i=0,1,\ldots,D`$, where $D$ bounds the degree, impose for every $`0\le j\le D`$

```math
   \Delta_a W_j\ \subseteq\ W_{j-1}+P_{j-i-1}.
```

The first test allows the whole group. In test $i$ with $`i\ge1`$, on the preceding subgroup the residuals are linear in $a$. Indeed

```math
 \Delta_{a+b}=\Delta_a+\Delta_b+\Delta_a\Delta_b .
```

The last term on $`W_j`$ is in $`W_{j-1}+P_{j-i-1}`$. Use the previous inclusion for $b$, then the previous inclusion for $a$ on $`W_{j-1}`$ and the degree drop on $`P_{j-i}`$. It is enough to test each basis row at its own degree, since the allowed spaces increase with $j$. Reduce the difference by $W$ and discard residual terms of degree at most $`j-i-1`$. Compute this column on the preceding group basis and keep its kernel. Doing ordinary first differences on the original cube at every stage would lack the linearity justification.

The last subgroup is precisely the set of translations preserving $W$. Inclusion suffices since each translation is its own inverse. A nonzero basis vector moves every point, including every solution. Lift the vector to all the printed positions and restore the zeros at pins.

For fixed $D$ all spaces have polynomial dimension. The tests use $`D=3`$. Elimination takes at most the original number of positions in substitutions, with polynomially many operations in the ambient dimension per substitution. Every remaining calculation uses binary linear algebra or bounded degree multiplication. All case splits below are capped, also on inputs outside the promise.

## One common output after splitting

Pin at most logarithmically many raw positions in all ways, covering all words exactly once. The tested rule tries the most frequent variables in recovered binary clauses, breaking ties by address. Count both signs. Default depth is one. Other fixed schedules, or a logarithmic number of successive binary questions, are possible. At each leaf discard a certified contradiction, take one lifted nonzero shift if available or record a miss.

If even one case is missed, use the unverified-guess procedure on whatever list remains. It never does worse than fair on any two-word input. This includes the case of an empty list.

Otherwise every feasible leaf contains at least two words, by its fixed-point-free action. Hence exactly one leaf is feasible. Its shift is the actual difference, and the list can be used as above, with inverse-polynomial advantage. An impossible leaf can still make a proposal. There is no need to identify it.

For a fixed constant $b$ of prescribed raw tests one can instead read the chosen bit of the shift at each leaf. Use the same $b$ selector positions as inputs to the correction and one raw address per proposed leaf where that direction is one. The resulting table has at most $`b+2^b`$ arguments. It returns zero at discarded leaves. Both solutions have the same selectors and reach the one feasible leaf, so this separates with certainty. The table is total on dummy assignments. A logarithmic selector would no longer justify that constant-support conclusion.

## A family with hidden payload

Start from **any** proper uniquely satisfiable payload on $`n\ge3`$ positions. Add $`n+3`$ tags. On four initial tags take two edge-disjoint spanning trees of the complete graph. On a given edge require the bits to be equal or opposite by two binaries, controlled by the first payload bit via a third literal. Use the first tree when that bit is zero and the second otherwise. Each successive payload bit chooses one of two different earlier parents of a new tag, imposing equality by the same two guarded clauses. The active edges form a tree, so exactly two extensions exist. They differ by flipping every tag. No tag is identified to the chooser. In particular the choice of which tree and which parents are active does not enter the procedure.

Add four auxiliary parity gates with outputs
```math
 p=X_1+X_2,\qquad r=X_1+X_3,\qquad
 s=1+r+X_3,\qquad u=s+X_2.
```
Each parity uses four proper clauses. Finally add $`p\lor u\lor z`$ on the first tag $z$. This last constraint always holds since $`u=1+p`$. It breaks the syntactic flip. Even the raw indicator span cannot be invariant under the true flip. The difference of the new row would have the monomial $`pu`$, but any combination with that monomial also has $`puz`$, unique to the same row. No other nonzero period can preserve that span because both words would have to be exchanged.

Use the procedure with zero initial pins. After resolving twins, the payload can change but only within its own names. The trees and parity rows have no twins, nor do they interact with such a binary by subsumption. If the payload pins some controls, the two rows on each surviving edge remain interchanged by the flip. The auxiliary parity equations are in the indicator span by summation. They stay there after any affine substitution or fixing of positions. Thus after affine elimination the expression $`1+p+u`$ is identically zero. The asymmetric row vanishes as a Boolean polynomial. The flip descends through every substitution because it exchanges the two true words and hence respects every affine consequence. On the final chart it is still nonzero. It permutes the restricted generators, so the algorithm finds it and returns a separating position. In contrast, returning **either full word** on this family would in particular solve the arbitrary unique payload. This observation does not assert a hardness separation. All statements are invariant under signed permutations of the public variables.

## Checks and limits

The [literal controls](../experiments/testing_public_exchange_directions_after_hidden_gates.py) use no input tags or unshuffled names at selection. The independent verification uses the layout.

- On 3,500 spaces of ternary violations on four bits, direct permutation of truth tables gave exactly the computed group. Its dimension strictly dropped in 1,916, 175 and six cases respectively at the three successive tests. All 127 nonempty sets of nonzero three-bit directions passed the count check, including all incorrect targets for the guess experiment. Exactly 64 sets had no simultaneous mask.
- On two hidden selector bits and two tags, one branch requires equal tags, the other two alternatives pin either tag and leave its partner free. The controls use two independent uniquely satisfiable payloads. The branch test proposes the two units and their sum. No one parity works on all three proposed differences. The four-address table separated on all twelve signed settings. The linear mixed method gives $`5/8`$ on each direction with its bounded fair tape.
- The tree construction had 23 and 55 names, 113 and 289 clauses. Every raw span lost the genuine flip. Seven affine pivots exposed it again, with group dimension dropping from 16 or 48 to one and actual support 11 or 27. Four signed permutations at each size passed.
- Wrap the smaller example in the [conditional guard](a-short-test-can-fail-on-a-complete-family-for-the-parity-choice.md) with a separately refuted 24-bit core. Both sign choices on 37,074 names and 129,848 proper rows gave the same comparison. On the active side 24 positions were free. On the inactive side 136 remained before affine elimination. After 120 pivots the subgroup dimensions went from 16 to one and stayed there. The lifted direction had 52 positions. The two candidate directions admitted a common mask. The earlier two-completion test at this split cannot succeed. On the only feasible side it fixed at most 22 of the 136 remaining positions in all 272 trials. The bit was checked on the two actual completions and pulled back to the original cube on 64 further dummy inputs per sign. This is a finite comparison, without an expansion claim.

One product auxiliary can remove the directional certificate, including when it has the same value on both true words. The [single gate control](../experiments/challenging_an_exchange_direction_with_extra_products.py) tests both possibilities on the 23-name family. After adding the AND of a payload bit and the first tag, zero and one initial pins both return no shift in all eight signed trials. The outstanding operation is still a gain on **every** proper two-word input. In particular the procedure has no general lower bound on proposing the true difference even once.

```sh
python3 -B experiments/testing_public_exchange_directions_after_hidden_gates.py
python3 -B experiments/challenging_an_exchange_direction_with_extra_products.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/UnverifiedExchangeDirection.lean
```

Lean 4.19 reports only `propext`, `Classical.choice` and `Quot.sound` on the finite mask counts. The stabilizer, substitutions, case coverage and runtime are handwritten. No general SAT or priority conclusion.
