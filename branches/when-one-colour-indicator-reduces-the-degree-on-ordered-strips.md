# When one colour indicator reduces the degree on ordered strips

December 15, 2026. Family 947.

Leave one requested matching colour $z$ open. On the [cycle of ordered strips](when-the-total-between-ternary-strips-loses-a-request.md#a-cycle-with-no-compatible-word), the other requests force $z=2$. **At strip length seven the scalar equations refute either wrong trial at degree three, yet deriving the answer before trying it takes degree four.** Keeping the square of just one horizontal reading brings the direct degree down to three. In the original option variables that square is the complement of an existing zero indicator.

These are exact formal polynomial-calculus degrees over $`\mathbb F_3`$. They include the costs of multiplication before cancellation. The second column means either trial, considered separately.

| Equations available | Refute $z=0$ or $z=1$ | Derive $z=2$ without a trial |
| --- | ---: | ---: |
| Scalar products and trit fields, $L=7$ | 3 | 4 |
| Length seven with one square definition | 3 | 3 |
| Scalar products and trit fields, odd $`L\ge9`$ | 3 | 3 |
| Native exact-one options, every length here | 3 | 3 |
| Original signed clauses, every length here | 4 | 4 |

[Formal coefficient and signed checks](../experiments/forcing_the_last_trit_on_a_cycle_of_ordered_strips.py) · [Lean check on the one square](../lean/ReusingOneTernarySquareMoment.lean)

## The input and the preconditions

Use $`m\ge2`$ strips of odd length $`L\ge7`$ with $`m\equiv2\pmod L`$. The rejoined chart has $`n=2mL`$ cells and steps $`2m-1,2m`$. The [generator and signed reader](../experiments/checking_a_cycle_of_locally_complete_ternary_strips.py) fix the geometry. Write $`q_{r,j}`$ for the top matching departure from strip $r$ at column $j$, indexed from zero. It arrives on the next strip one column later, or two columns later across the wrap to strip zero. Only $`g=q_{m-1,0}`$ and $`h=q_{m-1,1}`$ are crossed and reversed. All matching offsets vanish. Set to zero the $`m(L-2)-1`$ departures with $`j\ge2`$ other than $`z=q_{0,3}`$. A signed request selects a rare literal, equivalently a unit or its four private-pad clauses. Native options mean Boolean indicators, totals and pair exclusions on links and local labels. In these two presentations direct deduction asks for the unit selecting colour two. In scalar coordinates the target is $`z+1=0`$.

The offsets $`(u,v,d)`$ are lower and upper horizontal arrival shifts and the middle vertical shift. Read each group of digits as one triple.

| Strip | Base seven columns | Extra columns |
| --- | --- | --- |
| Special, $r=0$ | `020 122 202 011 000 012 002` | insert $`L-7`$ copies of `102` before the last column |
| Ordinary, $`1\le r\lt m`$ | `221 200 210 201 011 122 010` | append $`L-7`$ copies of `120` |

We grant the [word and deletion tests](when-the-total-between-ternary-strips-loses-a-request.md#every-single-deletion-extends). On the full zero list every individual request is indispensable. The proof question is how to obtain the ordered equality or decrement inside the calculus. All the local totals are consistent even on the impossible list.

For comparison, the [earlier cubic proof](how-many-pins-a-cubic-ternary-refutation-must-use.md#the-two-minimum-lists) combined two constraints on sums. Here those sums alone give no contradiction. In trellis terminology [Forney, Theorem 11.1](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/52c980d47cfedb6cd0614524b04a6e5f_chap11.pdf#page=9) bounds a product of state sizes at a cut. For constraint encodings and polynomial ideal membership, [Bortolotti and Mastrolilli, preprint v1, Lemma 3.13, Theorem 3.14 and Corollary 3.15](https://arxiv.org/pdf/2609.28243v1#page=13) allow a degree factor for fixed interpretations. [Atserias and Ochremiak, v2, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) use bounded substitutions with Boolean evaluations. We need consecutive degrees and arbitrarily many inserted columns. This motivates projecting the actual derivable polynomials between consecutive pieces.

## Precisely which scalar equations

Sum the conservation equations in the crossed chart. Each strip's offsets sum to zero, and the two reversed links give $`g+h=0`$. The signed arrivals now agree with the uncrossed ones. Each strip preserves its matching total. The last strip's matching total is zero, so every boundary has total zero. These are linear derivations. On a boundary write the first two departures as $`x,-x`$, except after the special strip where they are $`x,-x-z`$. All remaining entries are fixed except $z$.

In one column let $a$ be the lower incoming horizontal before its offset, $s$ the sum of the two incoming horizontals, $X$ the lower outgoing horizontal, $p$ the bottom matching input and $q$ the top matching output. The middle departure is $`a+u+p-X`$. Use the two products and the recurrence

```math
\begin{aligned}
s'&=s+u+v+d+p-q,\\[0pt]
0&=(a+u-p)(a+X+u+p),\\[0pt]
0&=(s+a+X+v-u-d-p)(s'-X-q).
\end{aligned}
```

The scalar presentation uses only these products after substitution, one field equation $`b^3=b`$ per variable and the trial equation when present. Keep each strip's starting sum and its $L$ lower horizontals with cyclic identification, the first trit at each boundary, and $z$. This gives $`m(L+2)+1`$ variables. Every subsequent $s$ is the affine expression from the recurrence. The starting point can move by an invertible affine change. All substitutions of already derived affine equalities are justified by telescoping the factors of each affected monomial, within its own degree. Field equations for affine expressions follow by Frobenius.

From actual options the trit $a$ is $`I_1-I_2`$ after the local colour permutation. Its field row costs three by Booleanity. The [interior square calculation](one-ternary-product-or-a-split-at-six-crossing-links.md#the-interior-square-and-its-replacement) supplies each product at three. The [affine simulation](../lean/AffineSubstitutionInPolynomialCalculus.lean) then applies line by line. Given $`z+1=0`$, multiply by the indicators for zero and one, apply Booleanity and pair exclusions, and use the total to get the unit for two. Conversely a trial unit gives the scalar trial at degree two.

## Direct deduction by eliminating one strip at a time

The checker uses all formal monomials up to the cap, including repeated variables. Larger degree pivots are eliminated first. Every new pivot below the cap is multiplied by every variable. This generates the dynamic space since each polynomial of lower degree is a linear combination of the lower pivots. To project onto retained variables, eliminate any monomial containing a discarded variable first and keep the rows involving only the retained monomials. These are consequences by linear combination. No new axiom is supplied by projection.

**Length induction.** Consider just two extra columns with both vertical arguments zero and a common horizontal total $s$. Project their cubic closure onto $s$, the first lower input and last lower output. Call this subspace $`R_2`$. Append another two columns, insert the rows of $`R_2`$ on the preceding terminals, close and project again. Repeat once.

| Extra column | Dimension after two | After four | After six | Dimension of sum for two and four | For four and six |
| --- | ---: | ---: | ---: | ---: | ---: |
| `120` | 10 | 10 | 10 | 10 | 10 |
| `102` | 9 | 13 | 13 | 13 | 13 |

In both cases $`R_2\subseteq R_4=R_6`$. The inclusion alone proves that **every positive even run derives the same initial rows** $`R_2`$ on its own endpoints. Each induction step reuses the previous rows as derived lines and adds just two columns. Equality of Boolean transition tables would not give this induction on proof degree.

On the seven base columns close the ring directly when $L=7$. Otherwise insert $`R_2`$ at the gap. The ordinary order is zero through six. In the special strip start at six, then take zero through five. With all requested trits zero and $`x,y`$ the first matching departures on the incoming and outgoing boundaries, the checker derives

```math
y=x\quad\text{on every ordinary strip},\qquad
y=x-1\quad\text{on the special strip}.
```

In particular a linear sum after these cubic derivations refutes the zero trial. Neither reversal was fixed individually.

**With the request open**, strips two through $`m-1`$ still give equality. Only the special and first ordinary strip remain. Write $x$ for the special input and $y$ for its output. The first ordinary strip thus takes $y$ to $x$. Its second input before the right shift is $`-y-z`$ and its incoming position three carries $z$, shifted right by one at arrival. Project the special strip onto $`x,y,z`$. Insert this space into the first ordinary one with the boundary order exchanged. The following ranks are obtained by `transfer`. Each final space contains $`z+1`$.

| Length | Cap | Additional moment | Projected rank | Ordinary rank before | After |
| --- | ---: | --- | ---: | ---: | ---: |
| $`L\ge9`$ | 3 | none | 11 | 240 | 450 |
| $L=7$ | 3 | one | 10 | 277 | 449 |
| $L=7$ | 4 | none | 26 | 1,325 | 1,359 |

For the middle row let $v$ be the incoming upper horizontal before its shift at column zero of the first ordinary strip. Use one name $w$ with $`v^2-w=0`$. The checker includes $`w^3-w`$ as it does for all scalar variables. To charge it, derive $`vw-v`$ by subtracting $`v(v^2-w)`$ from $`v^3-v`$. Then

```math
\begin{aligned}
w^2-w &= v(vw-v)+(v^2-w)-w(v^2-w),\\[0pt]
w^3-w &= w(w^2-w)+(w^2-w).
\end{aligned}
```

[The formal lemma](../lean/ReusingOneTernarySquareMoment.lean) proves all three steps within degree three. With genuine options set $`w=1-I_0`$ for that horizontal. The definition follows at degree two by expanding $`(I_1-I_2)^2`$ and using the exact-one axioms. Thus the native proof introduces **no extra variable**.

## Why strips of length seven cost more before the trial

For $`L=7,m=2`$ the entire scalar system has nineteen variables. The separate `Closure` implementation in [the trit calculation](../experiments/ternary_cubic_closure_after_the_signed_choice_totals.py) gives the following successive ranks in 1,540 columns with $z$ open.

```math
47,\ 579,\ 597,\ 661,\ 866,\ 1083,\ 1176,\ 1228,\ 1237,\ 1246 .
```

The target $`z+1`$ has nonzero remainder. Every allowed multiplication is replayed on the lower pivots of the final space. This rules out a dynamic cubic derivation. In contrast, with $z=0$ supplied, one occurs at rank 1,496. With $z=1$ supplied it occurs at rank 1,159. These latter ranks are stopping points. The same refutations apply at every $m$ by identifying the intervening boundaries using the ordinary equalities already derived.

For the converse, assign each extra ordinary strip both boundary pairs $`(x,-x)`$, where $x$ is the special input. Assign its seven incoming lower and upper horizontal readings before shifts as follows.

```math
\begin{aligned}
\text{lower}&=(1,1+x,x,1,0,2,0),\\[0pt]
\text{upper}&=(1,x,0,2,0,0,1).
\end{aligned}
```

All recurrence and product rows on these strips become zero polynomials, checked coefficient by coefficient in `section`. The field rows become multiples of the field row for $x$. This affine map leaves the two distinguished strips and $z$ unchanged. A cubic proof at any allowed $m$ would therefore give the excluded nineteen-variable proof. Arbitrarily many strips preserve the gap at length seven. Their transverse width stays bounded in this comparison.

## The lower bounds

First take a failed scalar trial, set the mark to its trial value, and specialize every first boundary trit to zero. The other boundary entries are now constants. For each strip the quadratic parts of its two rows in column $j$ are

```math
a^2+aX,\qquad s^2+sa-aX-X^2 ,
```

where $s$ now denotes the common variable part of the successive sums. All lower horizontal variables are distinct around the cycle. In any combination with vanishing quadratic part the coefficient of $aX$ identifies the two row coefficients. The coefficient of $sa$ then makes both zero, since only this column has that incoming lower variable. Even with the added square definition at length seven, this reasoning leaves only the exceptional column zero in the first ordinary strip. Its two quadratic parts sum to $`(s-a)^2-X^2`$. Comparing $`X^2`$ with the additional $`(s-a)^2`$ forces both coefficients to vanish. There is no nonzero affine parent to multiply and the field equations cost three. This proves the scalar lower bound for both trials, and hence for the direct answer.

For the **native quadratic lower bound**, keep the same specialization. On each strip translate all readings of bottom cell $i$ by $`-p_i`$ and of its top cell by $`-q_i`$. These are permutations of local indicator labels, including on internal edges. All matching values are now zero, with shifts on the three remaining arrivals given by

```math
(u_i+p_{i-1}-p_i,\quad v_i+q_{i-1}-q_i,\quad d_i+p_i-q_i).
```

The special strip has $`q_1=-z,q_3=z`$. The first ordinary strip has $`p_2=-z,p_4=z`$. Every unspecified entry is zero, including all matching entries on any remaining strip. Both reversed trits were specialized to zero, so no free indicator crosses between strips.

Apply the [affine moment substitution and quadratic recovery](how-many-pins-a-cubic-ternary-refutation-must-use.md#a-quadratic-obstruction-at-every-length) separately on each resulting cycle. In brief, each column uses four independent moment variables and each strip a separate horizontal sum. Linear rows vanish. Pair exclusions lie in the span of Boolean rows within their total-one triples. The two-column check retains nineteen Boolean images per column and verifies rank 38 including lower terms, unchanged on adjoining the other images of the second column. On the quadratic projection to three adjacent variable blocks and the common sum, omitting its pure square, just four columns contribute. Rank 51 drops to 32 on deleting the selected nineteen in the tested column. Thus every retained coefficient is determined by quadratic terms alone.

The checker `lower` runs both types of strip for $`z=0,1`$ and $`L=7,9,11,13`$. Four successive columns and the shift accumulated before them suffice. From length eleven onwards each insertion just lengthens a constant run of at least four columns, each of shift sum zero. It creates no new window with an incoming shift. Blocks of different strips are disjoint. Hence no nonzero affine image can occur in the full span. Multiplication at degree two requires a parent of degree at most one and therefore has zero image. This is the [quadratic recovery criterion](../lean/QuadraticSpanInPolynomialCalculus.lean). It excludes one in the span at every step.

For the **signed clauses**, [local table derivations](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) import native equations at four. The matching of pinned links permits the [alternating third-difference obstruction](the-degree-of-a-missing-pair-at-arbitrary-ternary-distance.md#back-to-the-original-clauses) at three. Indeed each pure row sees at most one fixed link, leaving another unfixed rare bit even when testing an exterior majority clause on a dropped link. Its three majority directions still isolate the dropped violation. This applies to either false trial. For the native direct unit a cheaper derivation would refute the zero trial by its available pair exclusion. For the printed direct unit use the difference argument **with the mark open**. Every affine consequence at cap three vanishes on the retained assignments. The cube testing a dropped clause on the marked link sets all its rare bits to zero, falsifying the requested positive unit. This proof uses no pair exclusion on the print below degree four.

## A bound for general ordered tables

The following upper bound applies to every rejection by the [ordered strip procedure](when-the-total-between-ternary-strips-loses-a-request.md#exact-extension-with-a-bounded-number-of-omissions-per-boundary), once its chart is given or recovered. Let $b$ bound the number of unassigned positions at any one boundary **after** the reversed pair is fixed. The number of boundaries is unrestricted. For native or signed equations the degree is at most

```math
1+\max(5+2b,3b).
```

Assume one value for $g$. The value for $h$ follows from the reversed sum. Enumerate all assignments to the remaining $b$ or fewer positions at each boundary. Do not prune by an assumed total. Represent each boundary assignment by the product of its old option indicators. Their partition of one follows by successively expanding the local totals.

For a rejected transition, fix both boundary assignments. The [fixed-vertical cyclic proof](how-many-pins-a-cubic-ternary-refutation-must-use.md#general-cyclic-comparison) derives a contradiction at five by charging two initial horizontal trits over the local cubic calculation. Discharge each boundary assumption by [multiplying by its option](deriving-the-forbidden-option-with-only-the-first-colour-fixed.md#removing-the-second-trial). This derives the forbidden product at $`5+2b`$. Repeated positions require just one assumption. Inconsistent options on the same link give a pair exclusion.

Hold a starting assignment. For each unreachable next assignment, expand the product of its indicator and the starting indicator by the intermediate boundary partition. Every term is killed by an earlier unreachable pair or a forbidden transition, since it contains the corresponding two factors. Multiplication costs at most $`3b`$. When the cycle returns use the same starting assignment and reduce repeated factors by Booleanity. This excludes each start, so their sum gives one. For a single strip just use the diagonal transitions. Finally discharge $g$ by its three options, paying one more degree. For fixed $b$ the construction uses a linear number of bounded-size column calculations and at most $`3^{3b}`$ triples of states per strip per reversed choice. Imports from the signed file cost four and fit. A reader's refusal to acquire a chart gives no refutation.

## Signed checks and scope

The table gives the marked literals in trit order for the two public signings. Each list keeps all earlier requests. The reader returns two explicit rejections and a word satisfying the original clauses and the retained literals.

| Original clauses | Earlier requests | First signing | Second signing |
| ---: | ---: | --- | --- |
| 2,520 | 9 | $`361,-700,-1424`$ | $`1408,-544,-1150`$ |
| 11,340 | 44 | $`6297,3005,-6764`$ | $`1189,6501,-1244`$ |
| 17,820 | 76 | $`-9332,-4380,-2263`$ | $`-5473,-2894,-5378`$ |
| 45,900 | 220 | $`-7218,2316,16357`$ | $`-26498,24900,10996`$ |

For zero as the final trial, [every single deletion extends](when-the-total-between-ternary-strips-loses-a-request.md#every-single-deletion-extends). This forces all $`m(L-2)`$ units in a refutation and all but the last in a direct deduction. For any omitted earlier unit, a deletion witness retains the last zero and therefore contradicts the direct conclusion. With two private pads per unit all four clauses are necessary for that unit, because the pads can falsify just the omitted clause. Adding the four violations recovers the unit at degree three. This support statement uses the zero trial. We did not minimize support for the other failed trial.

Run `python3 -B experiments/forcing_the_last_trit_on_a_cycle_of_ordered_strips.py` with assertions enabled. The finite ranks, affine assignment and signed controls are checked by Python. For the square lemma, with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, copy the three Lean sources into a clean directory first on `LEAN_PATH` and run there

```sh
for f in DegreeOfAnEditedHallLine AffineSubstitutionInPolynomialCalculus ReusingOneTernarySquareMoment
do
  lean --trust=0 -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
done
```

`#print axioms TernarySquareMoment.moment` reports `propext`, `Classical.choice` and `Quot.sound`. This formalizes the moment calculation only. The ordered-table reader already finds the true words. The proof comparison changes which information to keep during elimination and gives no unrestricted computational lower bound.
