# Guessing one setting on any two names outside a common clause

December 17, 2026. BIAS, family 947, r1878.

Here is a weaker task than reliably shortening the whole old formula. Give a randomized proper ternary reencoding of an arbitrary uniquely satisfiable input to a polynomial procedure. It can choose **any two distinct names that occur in no clause together**, including work wires, and one of their four settings. It can also abstain. Pay a hit when the unique word has the reported setting.

If on every sufficiently long unique input the absolute value
```math
         \left|\Pr[\text{hit}]-\tfrac14\Pr[\text{report}]\right|           \qquad (1)
```
is at least a fixed inverse polynomial, then the [genuine signed comparison](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) gives $`\mathrm{NP}=\mathrm{RP}`$. In particular a prohibition avoiding the true pair with probability even a little above three quarters would suffice, counting the frequency of reports. The procedure may inspect the entire reencoding and choose the pair after inspection. There is no requirement to announce the sign of the improvement or label a correct reading. There is no guarantee on bad isolation seeds.

I do not have such a procedure. On some unique inputs every eligible pair passes all four linear-degree binary polynomial calculus tests with overwhelming probability. In general all four settings can even survive the entire computing circuit with any sublist of up to a linear number of old constraints retained.

## Why a new encoding is needed

In the [earlier one-site reprint](a-guess-at-any-reprinted-site-for-the-genuine-address.md), two masked old variables in distant parts can carry the **same** mask. Guessing 00 on those two gives (1) equal to a quarter on every input since the two bits are always equal or always different. This costs nothing and can reveal no measurement. It precludes the one-site proof of the implication at pairs.

The [earlier deterministic prohibition](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) works along a changing sequence of requests with exact safety when only one target remains. It does not give (1) on these auxiliary formulas. In another direction, [Ishai, Sahai and Wagner, Crypto 2003, Theorem 1](https://class.ece.iastate.edu/tyagi/cpre681/papers/ishai03private.pdf#page=7) provide privacy against wire probes with randomness in the computation. Here the **seed is public**, the satisfying lift must be unique, and the useful property is the ability to prescribe a public measurement before testing the output. I use the idea of several shares, with each mask itself computed and pinned by the old input. This is not a privacy assertion.

## A proper ternary reprint

Let $F$ have $`n\ge3`$ old bits and $m$ proper clauses, with unique satisfying input $x$. For each row index $i$ used below draw an independent uniform binary row $`R_i`$ on $`X=(1,x)`$. Give its value $`r_i=R_iX`$ a Boolean site. All gates below are constraints. A signed XOR equality of three distinct sites uses the four forbidden corners. A majority uses the two implications out of each pair of agreeing inputs. NAE forbids both constant triples.

**Share the old inputs.** Use two banks. For every old position $j$ in each bank use two different row sites $p,t$ and a third site $w$ intended to satisfy
```math
                            p+t+w=x_j .
```
The first $`4n`$ rows are all different indices for these masks. To equate the two readings of $`x_j`$, use three more sites for $`p+p',t+t'`$ and their sum. Require that last sum to equal $`w+w'`$ by a further XOR gate. Thus the old variables are defined by the shares and need no unmasked sites.

**Check an old clause.** Give each clause a new private row site $r$. For each signed old literal $L$ define a site $`A=L(x)+r`$ by two internal XORs for $`r+p,r+p+t`$ from the first bank, followed by adding $w$ with the appropriate sign. Use $A,B,C$ for the three resulting masked literals. For each pair, for example $A,B$, add the site
```math
        Y_{AB}=\mathrm{majority}(A,B,1+r),\qquad
        \mathrm{NAE}(Y_{AB},C,r).
```
This is the OR of the two corresponding old literals plus $r$, with the NAE checking the original disjunction. Also require NAE on each two of these OR sites together with $r$. Two unmasked ORs can both vanish only if all three old literals vanish. These redundant clauses make every pair among the **seven** sites $`r,A,B,C,Y_{AB},Y_{BC},Y_{CA}`$ occur together somewhere. In particular the three masked literals have pairwise co-occurrences via the majority gates.

**Give every row its own starting pad.** There are $`d=4n+m`$ rows so far, indexed from zero. Add a pool of $`k=d+5`$ more independent rows. Number pool members locally modulo $k$. For original row $`i\lt d`$ take pool positions $`i,i+2`$. For pool row $j$ take pool positions $`j+1,j+2`$. Write $`S_i`$ for a row's two positions in global numbering and compute $`s_i=\sum_{h\in S_i}r_h`$ by an XOR gate. Add a further XOR with $`r_i`$ to obtain $`e_i=s_i+r_i`$.

**Pin every row, including the pool.** For row $i$ use the second bank if the row is one of the first bank's masks, and the first bank otherwise. Use the same ordered list of old positions in the linear support of $`R_i`$ three times. Starting at $`s_i`$, add their $p$ shares in order, then their $t$ shares, then their $w$ shares. Every proper nonempty prefix has its own site. The final XOR goes to $`e_i`$, accounting for the row's constant by its sign. For empty support just require the appropriate equality or opposition of $`s_i,e_i`$ using both signs of a distinct padding name on each binary clause.

Every constraint uses three distinct variables. The row pins are simultaneous equations, so the use of computed pads creates no choice of fixed point. The equalities of the two banks first define a common old input. Cancellation of the starting and ending pads now enforces every $`r_i=R_iX`$, including at empty support. Thus every other site is forced and the original clauses hold. Conversely the displayed values uniquely extend each satisfying old word. The number of sites and clauses is $`O(n(n+m))`$.

## Prescribing one row on a pair chosen after the print

Use stable slots for all named sites with up to $`3n-1`$ possible partial positions per chain. A slot may be absent. Its actual compact clause number need not be stable. Let $N$ count the possible slots.

Every present site value is the sum of a fixed function of the old input and an effective row evaluated on $X$. For the static sites, the function is zero, an old literal or an old OR, and the effective row is the XOR of the corresponding mask rows. The complete end site has the two pad rows and its own row. For partial positions use zero as the fixed function. Include the explicit old coordinate rows for the $w$ shares already added in the effective row, along with their two masks.

For each singleton or eligible pair, consider the XOR of its effective rows. The following cases exhibit a row $`R_h`$ occurring exactly once, where the choice of $h$ and the remainder after deleting that occurrence are unaffected by changing $`R_h`$. This also preserves the presence of the slots being prescribed.

1. For static sites, the mask index sets are nonempty and distinct except among the seven sites of a single clause. To see it, singletons represent the rows, with repetitions just in that clause. The two banks give disjoint within-site pairs, their two cross-bank pairs and a four-element union. Link sites contain one clause index and one or both first-bank masks. Pad sets are distinct pool pairs. End sets contain a pool pair plus a nonpool index or three cyclically consecutive pool indices, all distinct. Thus any symmetric difference needed here is nonempty.
2. For proper nonempty prefixes of different chains, two different pad pairs have in their symmetric difference a pool index other than either chain's target. Two original targets are outside the pool. A mixed pair has an even nonzero difference and only one target in the pool. Two pool pairs are disjoint or at neighboring starting positions. In the latter case the index three steps from the earlier target survives. Against a static singleton, link or start, at least one pool index in the difference is still available outside the prefix target. Against a different original end, its full nonpool row is available if its pad matches, and otherwise there is also a surviving pool index. Against a pool end the difference between a pair and a consecutive triple is nonempty. If it consisted only of the prefix target, the ends would be identical, already excluded in this case. For a single prefix use either of its pad rows.
3. For two positions of the same chain including its start or end, consider their intervening steps. If they span the whole chain use the static case. Otherwise a proper nonempty interval among the three passes cannot contain every share of every touched position. Indeed a touched position with all three shares forces an interval containing the entire middle pass. Then all positions are touched, which would force the whole interval if each were complete. An incomplete position has at least one of its two masks left in the XOR. It is from the other bank than the target when the target is itself a share mask. For an interval ending at $`e_i`$ the stored effective row can equivalently use the complementary prefix plus the full row $`R_i`$. The same incomplete mask survives.

For each fixed tag use an independent uniform candidate challenge $q$ on $X$. If the effective XOR is $`R_h+V`$, replace $`R_h`$ by $`q+V`$. This is uniform reprinting with effective XOR prescribed to be $q$. Indeed, retaining the former effective XOR as the new challenge makes the change an involution. Use the identity and pay zero if any slot **being prescribed** is absent or the prescribed pair is in the permanent seven-site exception. Test all other co-occurrences only after reprinting. When imposing a **singleton** for a pair's score, its partner may become absent or newly present. Check that partner only on the resulting print. A public shuffle and polarity changes can be applied afterwards and undone on the report.

## The actual score and the matched subtraction

Use the first aggregate measured row $q$ of the genuine comparison restricted to the padded old input's live bits and constant. For fixed additional old positions with known settings, fold their contribution into the constant. The resulting row is uniform. For each possible unordered pair $I$ in slot order and each nonempty subset $J$ of its two positions, apply the prescription above **to the slots in $J$ only**. Write $b$ for the report, in slot order. At proposed first measured bit $z$ use the score
```math
          g_{I,J}(z)={\bf1}[\text{valid report on }I]\,
              (-1)^{z+\sum_{j\in J}b_j} .
```
An absent or invalid report gives zero. The chooser sees the reprint and can even use its construction data, including the resulting rows. It does not see the answer bit or which tag was prescribed. This is a score at the generator comparison in the [opening brief](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), with no hidden tap settings. It is not required that an anonymous decoder reconstruct that generator from the proper clauses.

Let $`\Delta_{I,J}`$ denote mean actual score less mean score under an independent uniform proposed bit, the latter being zero. Let $`c_{I,J}(x)`$ be the sum of the fixed functions for the used slots. This sign correction does not depend on whether other slots were present. Under the reprinting law the corresponding sum of true bits is $`qX+c_{I,J}(x)`$ on every contributing report. Consequently
```math
    \sum_{I,J} (-1)^{c_{I,J}(x)} \Delta_{I,J}
              =4\Pr[\text{hit}]-\Pr[\text{report}] .               \qquad (2)
```
Indeed after the sign correction each summand averages the character of the reporting error on $J$ under the **same** ordinary reprinting distribution. At a report the three characters sum to three on a match and minus one otherwise. This averaging includes all failed guesses of the pair, changes of numbering, absent slots and abstentions.

Thus (1) would give inverse-polynomial magnitude on one of at most $`3\binom N2`$ public terms. The unknown signs in (2) do not enter the scores. The existing [one-row recovery and verification argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) allows both signs and polynomially many indices. The extra work for a single call is polynomial in $`n+m`$ for printing, inspecting the co-occurrences, running the proposed bounded chooser and sampling its uniformly random rows and coins. This includes the constant bit in every row. Retain the fixed polynomial caps on all isolation seeds, direct checks of candidates in the original formula and direct enumeration at bounded sizes. In particular the unknown assignments used to define (2) are never supplied as hints.

## Why local exclusions need not work

First allow the checker to keep **all** computation gates and to choose up to $a$ old clauses whose NAE tests it will retain. This choice can depend on the print and on the desired setting. Except with probability at most
```math
    \left(N+\binom N2\right)2^{-n}\sum_{i=0}^{3a+4}\binom ni ,       \qquad (3)
```
all four settings of **every** eligible pair extend in this test. For example take $`a=\lfloor n/20\rfloor`$ and polynomially many old clauses.

For each possible singleton and each pair outside the seven-site exceptions, the effective row, on presence, has uniform law by the unused row argument. The probability of presence and low weight together is bounded by the binomial tail alone. Union bound **before** making any choices. Protect the at most $`3a`$ old variables of the chosen clauses and at most four more used by the two fixed functions. Each effective row and their sum still have nonzero linear part on the unprotected sites. So the map to the pair has rank two there. Starting from the old satisfying word, flip at most two unprotected bits to achieve any two requested values. The computation wires lift just as before on an arbitrary input even if some omitted NAE tests now fail. The construction is an existence proof. In particular it supplies no way of finding the old satisfying word.

## Even with all clauses and propagation

Use just one [released pigeon block](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance) with $H$ holes, $`H+1`$ pigeons and $`W=\Theta(H)`$ filler bits. Take the expanding three-choice graphs and the designated collision from that argument. At activation one, clamp the graph bits to its indicated assignment and the fillers to zero. At activation zero require the impossible functional pigeon formula by restoring the designated collision. Use the activation as the third literal of that collision and pad all shorter clauses with both signs of a spare graph bit. Each old clause contains at most one filler. The old input is unique. Grant the linear lower bound on refutation degree for the unmodified functional pigeon formula from the cited proof.

In the reprint, with failure probability at most
```math
       \left(N+\binom N2\right) 2^{-W}\sum_{i=0}^2\binom Wi ,
```
every singleton and every eligible pair XOR has at least three surviving linear terms on the fillers. This is the same calculation as (3). On that event, for **any** chosen eligible pair and **any** pinning of it, consider the following substitution in the squarefree Boolean ring over the binary field.

1. Set the activation to zero. Set to zero the at most two fillers in the fixed functions of the two readings. These functions now have degree at most two in the graph bits.
2. On the remaining fillers the two linear parts have rank two. Use two independent columns to solve for their two bits and set all other fillers to zero. This imposes the requested readings identically, with each filler now a polynomial of degree at most two in the graph bits.
3. Substitute the indicated computing expressions for all auxiliary sites. Each mask and partial accumulation has degree at most two. Each unmasked OR has degree at most three because its old clause uses at most one filler. Thus every substituted variable has degree at most three.
4. Every computing clause and both pins vanish identically. In a retained NAE test the only violation is when the corresponding old disjunction fails and the private mask has the indicated polarity. This holds for the redundant OR comparisons as well. Each surviving violation is a graph violation multiplied by at most one padding literal and one private mask or its complement. A dropped clamp is zero. All these initial equations therefore follow at degree at most six.

A refutation through degree $d$ would project to one through $`\max(6,3d)`$ for the graph. For a multiplication from degree at most $`d-1`$ expand the substituting polynomial into separate products of at most three variables before adding. Linearity and Boolean reduction commute with the substitution. Here degree is the ordinary polynomial calculus cap with the product charged before multilinear reduction, or the corresponding squarefree rule with the parent through $`d-1`$. It follows that **simultaneously** none of the four tests at any eligible pair has such a refutation through $`\alpha H`$ for some absolute $`\alpha\gt0`$ and all large graphs. In particular ordinary unit propagation cannot provide an exclusion there. This uses a separate substitution for each set of pins. It does not imply a common distribution of settings.

The example itself admits a simple bypass. The displayed old activation and clamp prescription give the old word, which can be lifted and checked. A general chooser may use the complete signs and seed in ways unrelated to a local contradiction. The bounds above therefore do not exclude a signed gap by such a chooser.

## Reproducible controls

The [constructor and score](../experiments/prescribing_any_unlinked_pair_on_a_genuine_address.py) and [checks](../experiments/checking_every_unlinked_pair_at_a_genuine_reading.py) at `f33fee722` cover the following.

- On three names and one clause, across sixteen common row settings, 473,876 pairs outside the equal-mask exceptions passed the pivot check. Each of the 21 exceptions per print appeared in a clause. The check also rebuilt 2,112 prescribed instances and checked every old input on each initial print.
- On the [translated cycle](recovering-a-genuine-address-from-small-odd-syndrome-support.md) the two actual first bits gave the same three scores $`(-1,1,-1)`$ against zero matched means, choosing two partial accumulations. This control uses the earlier cycle solver.
- The small released collision has 73 old sites and 207 clauses. The reprint has 115,447 names, 465,222 clauses and 114,205 distinct masks. The test certified distance at least three on the 60 fillers by comparing candidates agreeing on any third of these coordinates. It checked 12 additional two-column choices involving old fillers. For the first, all four pin combinations left the sole old collision and precisely six failing NAE clauses on the explicit lifted words. This finite graph tests the substitution and carries no asymptotic lower bound by itself.

[Lean](../lean/OneUndeterminedShareBetweenTwoReadings.lean) checks the proper-interval lemma, the abstract involution under stability, and the three-character identity at trust zero. The entire row classification, transfer and proof-degree argument above remain handwritten. What is missing is one public rule with (1) on all the required inputs, or an obstruction that reaches arbitrary such computations and direct verified search.
