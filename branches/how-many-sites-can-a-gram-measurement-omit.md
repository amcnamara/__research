# How many sites can a Gram measurement omit?

**The polynomial recovery threshold is of order $`\sqrt{m\log m}`$ omitted sites on the paired family.** On either marking alone, one bit per proposal suffices. Test only the first integer allowed by the two prime equations. A list fixed before seeing any answers works. In contrast, if a proposal returns only whether *some* allowed integer survived, every proper support gives the same answer even on the wrong trial.

## Interface and budget

Use [the paired groups](two-hits-in-the-same-token-row.md#both-markings-arbitrary-integer-queries) at `f957c400`. There are $`m\ge3`$ groups, $k=15m$, $n=30m+13$. The input here consists of the two projected affine systems on given representative IDs and access to individual survival bits of the real Gram test with one total equation at a time. The hidden token orientations may reverse any ordinary group. The task is recovering all site signs up to one global reversal. A query must leave at least $h$ sites with zero reduced coefficient. The [untyped token reader](two-hits-in-the-same-token-row.md#untyped-acquisition) can inspect more information and already recovers the signs in polynomial time.

The [earlier full prefix](../experiments/first_gram_prefix_for_paired_demand_rows.py) at `9d04a65e` toggled each group on the full support and used the index of the first hit. Here each search query omits $`d=\lceil h/30\rceil`$ ordinary groups and retains $u=m-1-d$ of them, plus the 43-site root. Assume $`1\le d\le u`$. This covers all sufficiently large $m$ when $`1\le h\le C\sqrt{m\log m}`$ for any fixed $C$. It rounds the requested omission up by at most 29 sites.

Use [column signs](../experiments/orient_disconnected_fields_by_the_first_surviving_gram_total.py) in the order-three projection to recover groups and relative signs inside them. The columns of different groups are independent and each column in a group equals a fixed column up to sign. This remains true in any row basis since each group has its own conservation law. Identify the root by size. Verify any proposed sum by reduction against **both** row spaces with zero coefficients outside its support. Since 30 is divisible by fifteen, the ordinary groups contribute zero modulo fifteen under either orientation.

The first nonnegative eligible integer is 14 on a wrong trial. On an honest trial it is 0 or 13. Choose the root sign so that 0 is replaced by 13 by complementing all 43 terms. Fourteen remains fourteen. The first eligible integer $r$ is now 13 or 14, the same value for every proposal in the search. Take the true orientation globally aligned to this chosen root. Globally reversing the true convention leaves the allowed band of weights unchanged.

## What one bit measures

Let $a$ measured ordinary groups agree and $b$ disagree with the hidden orientation, $a+b=u$. Write $z=a-b$ and $N=43+30u$. The exact attainable integer interval of the query is $`[D,N-D]`$ where

```math
 D=\max(0,k-30d-30b,\;30b-k-13)
  =\max(0,15(1+z-d),\;15(-1-z-d)-13).
```

To see this, a query value of zero requires all $30b$ reversed sites positive and all other measured sites negative. The omitted sites can absorb up to $30d$ more positives. The distance from this range to the true band $`[k,k+13]`$ is $D$. Make up the deficit by changing measured sites. Complement to maximize. All intermediates occur since one can flip from one endpoint assignment to the other, staying in the true band by choosing the inward flip at a boundary. The [placement argument](two-hits-in-the-same-token-row.md#all-counts-in-the-interval-can-be-used) and real witnesses apply on either trial.

The rounded Gram test has the same integer interval. With $L$ labels and $`\gamma=1/(2(L+1)^2)`$, use the [column and site estimates](two-hits-in-the-same-token-row.md#full-support-gives-the-answer). The true band widens by at most $`3L\gamma`$ per endpoint. Each reversed measured site can reduce the sum by at most $`1+4\gamma`$, each omitted site by at most $`1+2\gamma`$. Each measured term is at least $`-2\gamma`$. Apply the same argument to the opposite orientation, and to the complementary measured sum. All bounds lose at most $`(3L+4n)\gamma<1`$, proving the integer assertion.

Since $`N\ge73`$ and $`D\le N/2`$, $r$ is below the upper endpoint. The first integer fails precisely when

```math
             z\ge d\qquad\text{or}\qquad z\le -d-3 .
```

Both failure intervals matter. At $m=9,d=1$, a starting word disagreeing on all seven measured ordinary groups fails. Its complement fails too. Flipping two coordinates makes the first word pass. A transition alone may therefore point to the wrong sign.

## A crossing recovers even the omitted groups

Use [covering_guesses](../experiments/attachment_reads_on_switched_triangles.py) at `974bbd02` on the $u$ retained ordinary groups, with correlation deficit $d$. Its [four-wise construction](reading-attachments-to-pass-the-switched-triangles.md#an-explicit-deterministic-list) gives at most $`O((u+1)^3 2^{\lceil 6d^2/u\rceil})`$ proposals, one with $`z\ge d`$. This is the operation being reused. The variables in that earlier application were unread attachment choices.

Take any failed word. Walk through its coordinates in order, flipping them successively, then walk the same order back from its complement. In this closed walk one of the endpoints has correlation at least $d$ and the other has negative correlation. Hence some step exits the positive failure interval. Only one measurement per word is needed. Select a step for which

1. the word fails,
2. the next word passes, and
3. the complement of the word, reversing only the $u$ ordinary groups, passes.

These three conditions identify the positive exit. A step changes $z$ by two in absolute value. Leaving the negative interval from a failed word would keep its complement failed. Thus at the selected word $z$ is $d$ or $d+1$ and the flipped coordinate was aligned. Conversely leaving the positive interval always satisfies the three conditions.

Flip each measured ordinary group separately from this word. The resulting probe passes exactly when that group was aligned. Now replace the known aligned exit coordinate by each omitted group in turn, trying its fixed initial orientation. The correlation is unchanged if that orientation is correct, so the probe still fails. It falls by two otherwise, so the probe passes. All probes have exactly the same support size $N$.

The [search and list](../experiments/first_integer_on_partial_signed_gram_sums.py) at `d9f2fc95` use at most the covering length plus $O(m)$ adaptive queries. The nonadaptive `plans` outputs both walks from every cover word, all single flips, and all replacements of the coordinate about to flip at each step. This multiplies the covering length by at most $2um$. Each candidate, reduction and one integer screen has polynomial cost. For every fixed $C$ in the stated bound on $h$, the whole list and work are polynomial. The search remains correct without that bound when $`1\le d\le u`$, with the displayed cost.

For the converse, the [all-positive response argument](two-hits-in-the-same-token-row.md#a-missing-fraction-matters) gives, for $`h>30`$ and $M$ adaptive queries, success under independent fair reversals at most

```math
     2M\exp\left(-\frac{(h-30)^2}{1800(m-1)}\right)+2^{1-m}.
```

This grants all integer survival bits on arbitrary weighted directions and access to both markings. Thus for $`h=\omega(\sqrt{m\log m})`$ no polynomial number guarantees inverse-polynomial recovery on every orientation. The comparison is for this observation model and known groups.

## A final full test has a different job

Even on the wrong mark every proper subset of sites admits **one common restriction** of a modular assignment and a real witness. Choose a missing site $i$. Set fourteen positives at the root and fifteen in every ordinary group in the true token convention, with $i$ negative. This is possible in whichever group contains $i$. The two modular systems hold, including in ordinary groups whose links are reversed. The total is $k-1$. Change $i$ alone to positive. This gives a real witness of weight $k$. All measured coordinates still agree.

Consequently even arbitrary weighted proper-support queries have an allowed integer that survives whenever the proposed modular list is sound and complete. This includes simultaneous measurements confined to that same proper subset. Separate Boolean outcomes of the entire `settle` loop therefore give no information. In contrast the outcome at the **first** integer recovers all signs. This compares observations, without assuming the algorithm must ignore the algebra of its input.

To exclude a trial by the original rule, the implementation rechecks the proposed full direction in both projected systems, then pays for one full `settle`. On the wrong trial the $2m$ candidates $`14,29,\ldots,30m-1`$ miss $`[k,k+13]`$ and all fail. On the honest trial the aligned endpoint $k+13$ survives with the chosen residue 13. Only independently verified failure authorizes exclusion. The proper-subset witness shows the cost of exclusion by a single common-sum test. It imposes no general lower bound on inferring a marker by other means.

## Evidence

[PartialDemandCrossing.lean](../lean/PartialDemandCrossing.lean) at `d9f2fc95` checks the arithmetic `rangeTest` from the interval premise, `crossing`, `leaving`, `decoded` and `rounding`. Lean 4.19 with `--trust=0 -DwarningAsError=true` lists `propext`, `Classical.choice`, `Quot.sound`. Coverage, realization of the interval and the acquisition argument are separate.

Run [the checker](../experiments/check_first_integer_on_partial_signed_gram_sums.py) at `94dc8a4b`. It enumerates the attainable range independently by varying the two classes of measured sites. For $m=3$ through $11$, all $`1\le d\le (m-1)/2`$, both first integers and all hidden orientations gave 17752 successful runs. All 387124 calls of the simple learner, including repeated requests, belonged to the fixed list. There were 584 starts in the negative failure interval. Reordered field controls exercised $h=1,30,31,59,120$, all three initial residues and both orientations.

On 3389790 binary observations, 354312 table scopes and the same 103 recovered representatives beginning $341,425,1062$, three different 73-site probes sufficed on each trial. The crossing masks were 0 and 1 for first integer 13 and 14 respectively. Every one of the 103 possible omissions was separately realized by the modular pattern and a legal paired placement. These large checks used the actual sparse field projection and the independently computed feasible ranges. The dense screen was run only on a two-site repeated-label arithmetic control, which rejected 13 and 14 and accepted 28 and 29 respectively.
