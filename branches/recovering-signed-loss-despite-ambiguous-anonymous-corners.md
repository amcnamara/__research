# Recovering signed loss despite ambiguous anonymous corners

**The number of violated clauses on every named Boolean word is recoverable in polynomial time.** This holds for arbitrary multisets of proper signed ternaries in the [free affine observation](reading-the-shuffled-charge-support-from-affine-forms-without-pair-conflicts.md#observation-and-promise), even when the signed formula itself is ambiguous. There is no incidence or conflict graph. [The algorithm](../experiments/exact_loss_from_the_shuffled_affine_columns.py) solves rational linear equations. Solutions with negative entries give exactly the same total cost as the true integral solution. The answer is a sum of tables on triples. One need not know a satisfying word.

On the prescribed charge instances with **arbitrary positive clause repetitions**, simple count bounds in fact force the entire signed multiset. Thus both modular eliminations and the token test can consume the answer on the same numbered representatives. The statement concerns the sparse producer's independent single and pair coordinates, which may undergo any common invertible affine transformation. The [numbered normalized diagonal projection](two-pair-passes-after-erasing-the-literal-conflicts.md) can have further dependencies. No transfer of this algorithm through that projection is assumed.

## The local count test

Recall the [quotient planes](reading-the-shuffled-charge-support-from-affine-forms-without-pair-conflicts.md#find-every-unordered-triple). The visible mates give the variables. Orient each by the smaller numbered label. A plane corresponds to one triple of variables. In true directions $`j\in\mathbb F_2^3`$ its seven nonzero points each give an unordered bag of columns. A direction shared by distinct planes is necessarily a unit vector $`e_i`$, since then the pair coordinate opposite $i$ is shared. Its two variables are observed by intersecting the incident triples. In particular any relabeling of directions between two descriptions on this same triple must **fix every shared direction**. There is no hidden ordering of the three variable names once they have been sorted.

Let $x$ denote the three oriented literal values. Evaluate at true products for the proof only. A column at direction $j$ is the indicator of an affine line

```math
 L_j(t)=\{t,t+j\}
```

in the cube, including columns contributed by a neighboring triple at a shared direction. Affine forms in independent singles and pairs are distinguished by their values on products. In particular there are at most four different columns per direction. A clause with forbidden setting $c$ contributes the lines $`L_j(c)`$ for all seven directions. Their indicators $`a_j`$ satisfy

```math
 \bigoplus_{j\ne0}a_j=1,\qquad
 \bigoplus_{j\ne0}j a_j=x+c. \qquad (1)
```

At $x=c$ seven are active, with direction sum zero. Else just direction $x+c$ is active. By injectivity both equalities hold identically as affine forms. For each direction the change of column from $`L_j(c)`$ to $`L_j(t)`$ is an affine function of the literals alone. Its linear part on input $y$ is $`\det(j,t+c,y)`$. Indeed, the two lines coincide or their union is the affine plane through them. The constant term is read by testing membership at zero.

Enumerate one representative above each point and a direction basis. Keep the choices satisfying (1) and the shared direction checks. For an efficient equivalent calculation XOR the three columns of each plane line. For any nonzero normal $r$ the sum must be $`1+r\cdot(x+c)`$ by (1). The three literal answers therefore give the three independent rows of the direction change and the center. Checking independence and the total XOR suffices for (1).

For each such choice generate the column for any other center by the known affine differences. To compute the proposed multiplicities $h(t)$, let $`n_j(t)`$ be the observed count of the proposed column through $t$ in direction $j$. In private directions it must be $h(t)+h(t+j)$. Using the binary directions 3, 5 and 6, all private, gives

```math
 2 h(t)=n_3(t)+n_5(t)-n_6(t+3). \qquad (2)
```

Require nonnegative integers of the right total, positive at the chosen center. Check all prescribed column counts, equality on private directions and no excess on each shared column. Keep the resulting histogram and the requested counts of shared labels. If all private bags are constant there can be just one center with positive count, since two different centers differ on six directions. One can then use its given total directly. The true choice always passes.

## Restriction on the alternative directions

Compare a passing local description with the original. Write $A$ for the linear change from original to proposed directions. Every proposed occurrence of center $c$ selects a line in every original direction $j$, with indicators $`b_j`$ evaluated at original products. From (1),

```math
 \bigoplus b_j=1,\qquad
 \bigoplus j b_j=A^{-1}(x+c). \qquad (3)
```

If there is just one distinct original forbidden corner, each private bag is constant. As in the [two-axis switch](reading-the-shuffled-charge-support-from-affine-forms-without-pair-conflicts.md#reading-signs-in-one-plane), at most two shared representatives change, and any nonzero change affects exactly two. Indeed at the true corner every changed label flips to zero. For axes $i,j$ the two changes must be the same function. Each tests a changed conjunction on its pair, so their difference must be the agreement $`g_k`$ at the remaining variable $k$. This flips the two triggers $i,j$. In (3) the change in direction sum is $`(e_i+e_j)g_k`$, forcing a change on direction $`e_k`$. Thus that direction must be private. There is at most one possible such switch.

Now suppose the original has two forbidden corners separated by $`e\ne0`$. For any private $`j\ne0,e`$, the difference of their columns has nonzero linear part $`\det(j,e,\cdot)`$. Both columns must be accounted for in the proposed list by the exact count check, so their difference is also invariant under translation by $Aj$. Thus $`Aj\in\mathop{\mathrm{span}}\nolimits(j,e)`$. This holds at shared directions too because they are fixed. Applying this to $j$ and $j+e$ places $Ae$ in each plane containing $e$, whence $Ae=e$. Invertibility now gives

```math
 A j=j+e f(j),\qquad f(e)=0,\qquad A^{-1}=A \qquad (4)
```

for a linear functional $f$. If three different centers occur, two independent differences constrain the image of $A-I$, so $A=I$.

## The rigidity of the seven line choices

For (4) the unique solution to (3) by line indicators in their respective original directions is

```math
 b_j(x)=[x\in L_j(c+e f(j))]. \qquad (5)
```

Here and in this proof, an occurrence need not share a product section with the other proposed occurrences. For existence in the unrestricted list of lines translate $c$ to zero. With $f=0$ this is the ordinary list. Otherwise at zero the three nonzero directions in $`\ker f`$ contribute. At $e$ the direction $e$ and the four outside directions contribute. Their respective XORs are zero and $e$. Every other $x$ has only direction $x+e f(x)$.

For uniqueness subtract two solutions. At each $x$ the seven differences have even parity and zero XOR of directions. Hence the difference in slot $j$ is linear in $j$, by the [seven-bit kernel identity](../lean/ColumnBudgetSwitch.lean). Each slot is affine in $x$, being the difference of indicators of parallel lines, and invariant under translation by $j$. The bilinear part is therefore alternating, so equals $`\det(j,u,x)`$ for one fixed $u$. This last fact also follows by writing the three off-diagonal entries of a symmetric zero-diagonal three by three matrix. A difference of distinct lines cannot be constant. Consequently the second list translates every line in (5) by the same $u$, since that translation gives exactly the required linear part, and the linear part identifies a parallel line relative to the first.

Assume $`u\ne0`$ and examine the difference at zero with $c=0$. If $f=0$ there are six ones, impossible for a linear form on directions. If $`f\ne0`$ and $u$ is outside its kernel, the difference is one on all three nonzero kernel elements, again impossible. If $u$ is in the kernel there are two ones there, and outside the kernel either four ones when $u=e$ or none otherwise. Neither total is four or zero. This proves (5).

## All surviving switches have the same price identity

If $A=I$, (5) and (2) give the original histogram and identical column usage. Take $`f\ne0`$. This is possible only with exactly two distinct true centers, say $d,d+e$. Every proposed center $c$ lies in this pair. Otherwise in a private direction $j$ its line (5) would have to contain one of $d,d+e$, forcing $j=d+c$ or $j=d+c+e$. There are at least four private directions.

All four directions outside $`\ker f`$ are private, since $A$ fixes shared directions. In these directions (5) requires that the counts at $d$ and $d+e$ be interchanged. The lines at those centers are distinct there. If the two counts agree there is no change even to shared usage. Otherwise the two nonzero directions of $`\ker f`$ other than $e$ must both be shared. Indeed a private one of those would distinguish $d$ from $d+e$ *without* the interchange. The two shared directions must now be unit vectors $`e_i,e_j`$, with $`e=e_i+e_j`$. These are the only shared directions. In particular, also in the multiple-center case there are at most two distinct local outputs including their requested column counts.

Both cases have the same rule. Write $a,b,c$ for agreement bits at positions $i,j,k$ with the first center. Counts $r,s$ on that center and the center changed at $i,j$ are exchanged. Allow $s=0$. Write $`\bar a=1-a`$ and similarly for $b$. Evaluate the *shared columns* on the hidden original product section. Their total change, new minus old, in ordinary arithmetic is

```math
 (r-s)\big((\bar a+\bar b)c-(a+b)c\big)
   =2(r-s)(\bar a\bar b c-abc). \qquad (6)
```

The right side is twice the change in the triple's loss. [Lean](../lean/ColumnBudgetSwitch.lean) checks (6) with arbitrary integer counts and also the arithmetic in (2).

## Why rational elimination suffices

Give each ambiguous plane one number $t$. Use its first table and shared counts plus $t$ times the difference to its second. For **each observed shared column as an affine form**, require the sum of its requested counts over incident triples to equal its observed multiplicity. These are rational linear equations. An integral zero-one solution exists by the observation promise. Solve for any rational point, with no positivity requirement. At any word evaluate every observed label on the original Boolean section. The change in total shared value from the true solution is zero by the equations on columns. Summing (6) proves equality of total loss. The algorithm returns the interpolated tables. Evaluation on a named word now needs just one lookup per triple and addition, without access to the hidden product section.

This gives the entire integer loss function and therefore the value of any candidate word. If desired its multilinear polynomial follows by expanding each three-variable table and collecting equal monomials. It does not give an optimizer. Using an arbitrary rational solution as if its nonzero entries were the true exclusions could reject actual witnesses. With a solution in the unit cube the terms are all nonnegative, so a word has zero loss exactly if it avoids every locally positive setting. Old field and capacity parsers can also require particular syntactic exclusions, even on satisfiability-equivalent presentations.

With $L$ columns on $D$ coordinates, use the prior polynomial elimination and constant-size enumeration per triple, at most $4^7$ choices before the XOR test. Every count is at most $L$. The final rational system has $O(L)$ rows and columns. Taking free variables zero, determinant bounds on minors of the integer system give $`O(L\log(L+1))`$ bits per basic numerator and denominator. Elimination with reduced fractions or fraction-free elimination therefore takes polynomial bit cost. A direct syntactic implementation can reject failed structural tests, oversized lists or inconsistent counts. No off-promise certification of an integral hidden producer is claimed.

## Uptake by the numbered charge comparison

For the [13 and 14 site charge inputs](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py) and the [growing injection inputs](../experiments/two_injections_for_growing_cubic_charge_demands.py), permit any positive multiplicity for every original row. The following argument uses the signed template only for the proof. The implementation never observes a clause ID.

Before elimination, propagate each shared count which is at the lower or upper bound possible for its remaining incident choices. At such a bound every choice with nonzero coefficient is fixed. The true solution remains. This procedure forces all switches here.

1. A change requires exactly two shared directions on the triple, with the associated contacts available at opposite triggers for the changed variables and fixed trigger for their common variable. All triples with three shared axes are already fixed. In particular all ordinary padded pair clauses belonging to an unpadded OR or a three-color positive triple have all three axes shared. Their nonpad pair occurs off the pads, and each of their variables meets the pad in another pair. The padding triple itself has more than two distinct centers.
2. The [sign case check](reading-the-shuffled-charge-support-from-affine-forms-without-pair-conflicts.md#why-the-charge-family-has-a-unique-answer) rules out switches on all unpadded triples, on the constant and free contacts and on remaining single-center alphabet pairs. Multiplicity cannot create a new trigger. The marker double has a private marker-pad pair, since that marker occurs only on this triple. Thus its two required shared axes are unavailable.
3. A final complement on a chain may now have unequal multiplicities. Its two centers differ on the last prefix and final tag or leaf. At the shared pair of that prefix with the pad, the prefix occurs elsewhere only in ordinary clauses fixed in step 1. Its remaining label counts therefore determine the two weights. A private direction there would have prevented this switch outright.
4. The only remaining possible changes involve a last token leaf, in an exclusion with another such leaf or in its link to the demand. In all such occurrences the leaf trigger is positive. The opposite trigger on its pair with the pad has already been paid for exactly by the fixed terminal complement. The remaining allowance on that label is zero, and every switch would use a positive amount of it.

Consequently the full signed multiplicity list is recovered on this promise. Discard multiplicities only now. Apply the [same oriented literal comparison](reading-the-shuffled-charge-support-from-affine-forms-without-pair-conflicts.md#why-the-charge-family-has-a-unique-answer) to the recovered distinct rows. Both field directions, the offset and the range refer to the same original observed IDs. The decision still distinguishes the 13-site and growing markers and retains the genuine opposite at 14. Giving arbitrary multiplicities to the *sparse observation* does not assert that every repetition preserves separate conditions on an upstream physical compiler.

## Checks and limits

[Local and overlap checks](../experiments/check_loss_after_switching_shared_affine_corners.py) start from the [earlier 38-column collision](reading-the-shuffled-charge-support-from-affine-forms-without-pair-conflicts.md#a-collision-on-other-signed-triples). Of 16,384 ways to pick one of four lines per direction, 512 satisfy parity and an invertible direction sum. The rank of the displacement from the identity is zero in 8, one in 168 and two in 336. All first two classes obey (5). Every rank-two case violates the required plane condition for every possible second-center difference.

* The four-cycle has two integral choices. Two cycles sharing one spoke have four. All assignment losses agree at the tested rational choices, including negative weights.
* On the four-cycle with respective count pairs $`(3+w_i,3)`$ in the alternating orientation, $w=(1,2,3,4)$, exactly one integral switch vector survives. The fractional relaxation genuinely moves. Starting at the integral point, switch by $`1/(2w_i)`$ towards the other choice at each occurrence. Each edge transfers half a unit and the neighboring changes cancel on each spoke. The test checks this feasible point and several signed solutions directly.
* A 60-edge weighted cycle leaves 60 switches. With a free coordinate $23/5$, 256 sampled assignments gave exactly their true costs. Separately, 135 randomly generated signed multisets with dense affine changes passed all 4,848 assignments.

[The repeated charge check](../experiments/check_repeated_demands_without_pair_observations.py) raises a second triple to at least seven copies so that the old unique-padding rule refuses all six packets. For 43 sites, with seed 276373 and 952,359 columns, all 2,766,477 disagreement pairs were discarded. The 62 shared-column equations with unresolved choices force all 227 remaining switches. The first names are 4572, 27547, 28422. Normalization reverses 25 terms and counts $43-W$. The honest trials retain 28 and 15 respectively. Each wrong trial yields 14 and 29, excluded by $`[15,28]`$. The grader checks every signed multiplicity before comparing fields and bounds.

Reproduce from `8ee2bbe2` with Python 3.14 and `PYTHONPATH=experiments`. The three local declarations in `lean/ColumnBudgetSwitch.lean` use Lean 4.19 at `--trust=0 -DwarningAsError=true`. The remaining reconstruction proof is written mathematics. Prior signed occurrence recovery from [complete folded banks](reading-signed-clause-multiplicities-from-the-complete-folded-sat-printer.md) uses the conditional printed law and different observables. No full printed matrix, first public pair or general SAT algorithm is supplied by this comparison.
