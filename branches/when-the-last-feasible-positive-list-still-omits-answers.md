# When the last feasible positive list still omits answers

December 16, 2026 · `MISS` · r1869 · Family 947.

**Failed implementation.** Can the [opposite-list test](can-one-false-public-challenge-per-claim-defeat-every-list.md) check another searcher's answer using the ordinary verifier alone? Permit a positive assertion if a legal list at its target gives a positive score bit. Allow silence or a negative assertion without proof. Require a lower bound on the number of positives to prevent selectively dropping inconvenient entries. Have the direct reader use **all** the available positives.

This gives a polynomial verifier and a polynomial direct reader. It fails even if the lower bounds are selected adaptively after learning all previous supports. In the explicit example, the last feasible count on the right leaves an order $`1/\sqrt n`$ fraction of available positives unused. *Every* right target can certify a positive score, yet the reader gets a negative score at every one. Asking for one more positive throughout the proof removes every solution. Pinning the same extra entry only on the returned list can instead force the negative score. None of these calls defeats direct search.

## The ordinary finite verifier

Use any $`K\times n`$ public sign matrix $A$. A set denotes a sign word positive precisely on that set. Write $`h(D)`$ for that word on its indicated domain. The numbers $`r_i,q_j`$ demand minimum counts. For offers $X$ of left indices and $Y$ of right indices define

```math
\begin{aligned}
i\in T_L(Y)&\iff \exists D\subseteq Y:\quad |D|\ge r_i,\quad (A h(D))_i\ge0,\\[0pt]
j\in T_R(X)&\iff \exists D\subseteq X:\quad |D|\ge q_j,\quad (-A^\mathsf T h(D))_j\ge0.
\end{aligned}
```

A proof of a positive assertion is a pair $`(X,Y)`$ containing its index and **one legal sublist per member** showing

```math
X\subseteq T_L(Y),\qquad Y\subseteq T_R(X).
```

This is an existential certificate checked in a finite pass, with $`O(Kn)`$ bits for the sublists. There is no recursive verifier call. An outer task at an address asks for a list meeting that address's count, with a certificate supporting the positives it uses. Its score is read afterward. Either score is legal. Certificates may be separate or there may be one shared pair. As proved next these conventions give the same possible lists. If verifying a claim about the existence of a positive-scoring outer list, the displayed certificate suffices. Conversely any such outer list can be included in the same offer computation.

Both maps are increasing since an additional offer need not be used. Apply [Tarski's Theorem 1](https://msp.org/pjm/1955/5-2/pjm-v5-n2-p11-s.pdf#page=3) to their simultaneous update. More explicitly, start with both sets full, and replace them simultaneously by the two images. They only decrease. After at most $`K+n`$ strict steps one reaches a fixed pair $`(X_*,Y_*)`$. Every certifying pair is contained in every iterate by induction. At the limit all admitted positions have supporting lists, which can be found by first taking all available entries with favorable coefficient and then adding just enough unfavorable ones. This maximizes the score subject to the count, including the zero tie. A count above the number of offers means infeasibility. So the limit gives a single shared proof and exactly the union of all certifiable offers.

This proves the converse for positive outer scores too. All offers in a legal list are in the limit. If it scores positive, its own address must be in the corresponding image and hence in the limit. If the address is in the limit its support there witnesses just such a list.

**Direct reader.** Use those computations on the received table. Take all $`Y_*`$ at a left address or all $`X_*`$ at a right address. If the count fails, no sublist can attain it. Otherwise supply the shared proof, evaluate the gates and verify the word. The work takes $`O((K+n+1)Kn)`$ arithmetic operations on logarithmic-size counts plus the polynomial cost of reading the syntax, compiling or verifying the public pins and producing the word. This gives an ordinary candidate prepass in the nested search. It requires no count or solution oracle. In particular an adaptive choice of the **next** public thresholds cannot invalidate a previous correct answer or make this computation fail on a nonempty task of this form. This assertion concerns the displayed syntax, including access to the matrix and the counts.

## Why close counts are impossible

Now take the explicit matrix of the [opposite-list proof](can-one-false-public-challenge-per-claim-defeat-every-list.md#cost-of-being-wrong-in-both-directions). Assume every address is nonempty for the current thresholds. Put $`u=h(X_*)`$ and $`v=h(Y_*)`$. These are the **offered** signs. They need not be the scores obtained from the full lists.

Every offered positive has a sublist giving the positive score bit. Every other address has a negative score on the full available list. Choose such lists at each address. Their output signs are then exactly $`u,v`$. The only errors relative to these words are omitted positives. For an address let $d$ be the fewest omissions needed to realize its offered answer. The signed cancellation inequality gives

```math
4\sum d\ge \sum_i |(Av)_i| + \sum_j |(A^\mathsf T u)_j|
\ge K\sqrt{n/3}.
```

For the stronger conclusion, mark every address where $d$ exceeds its list **width** divided by $`16\sqrt{3n}`$. These widths are $n$ and $K$ respectively. On unmarked addresses all omissions together contribute at most $`K\sqrt{n/3}/2`$ after the factor four. Charge the marked ones twice their absolute margins, using the same Cauchy estimate as in (1) of the opposite-list proof. The probability of a mark is at least $`1/192`$ under uniform choice of side and then address. This argument treats the marked rows as unpaid terms in the inequality. It does not change any of the signs.

Thus even separately chosen count floors must allow this much slack somewhere. Every marked address is offered positive and actually scores negative on the full list. In fact the frequency of that disagreement is at least $`1/48`$ by charging twice the absolute margins on all disagreements and zero on the other addresses. This time the disagreement is between the proposed certificate and the actual search result. It is **not** an error by the reader on a forced trial.

## The exact transition

Set every $`r_i=n`$ and every $`q_j=q\ge1`$. Let

```math
U=\{i:(A\mathbf 1)_i\ge0\},\qquad
S_j=\{i:A_{ij}=-1\}.
```

A nonempty supported pair must have a left member since $`q\gt0`$. Thus the right side must be full and the left contained in $U$. Since the columns are balanced, a positive right score at $j$ using $D$ means $`|D|\le2|D\cap S_j|`$. Its maximum admissible list size within $U$ is

```math
\min\{|U|,2|U\cap S_j|\}.
```

Take every available negative coefficient and at most that many positive ones. All right addresses can choose those sublists independently. Therefore up to the minimum of these sizes the greatest pair is $U$ and the full right side. Beyond that threshold the only supported pair is empty.

For the explicit rows given by the binary forms on $`(1,t,t^3)`$, adding any field element $a$ to $t$ permutes the rows while shifting the columns. Indeed

```math
(t+a)^3=t^3+at^2+a^2t+a^3
```

and squaring is binary linear. Pullback is invertible by applying the same translation again. Consequently $`A^\mathsf T h(U)`$ is constant. The sum of all its entries is $`M=\sum_i |(A\mathbf 1)_i|`$. Since each column sums to zero,

```math
0\lt M/n=2\big(|U|-2|U\cap S_j|\big).
```

The last count is therefore

```math
q_* = |U|-M/(2n),\qquad
\frac{K}{2\sqrt{3n}}\le |U|-q_*\le\frac{K}{2\sqrt n}.
```

The bounds are the first and second moment estimates. The threshold is positive since at least half the rows lie in $U$ by sign symmetry and $`n\ge2`$. At $`q_*`$ every right address is positive in the support, while using all the offers at any such address gives the strictly negative score $`-M/n`$. At $`q_*+1`$ there is no solution at any address. In particular learning $`|U|`$ exactly at the former value and requiring it at the next call does not fix the test.

## Signed check

[OfferedPublicSign](../lean/LastCountForAnOfferedSign.lean) at `b3f899563` proves the exact selection condition, the full supported pair under the bound and collapse when a column violates it. The file checks at Lean 4.19 trust zero with `propext`, `Classical.choice` and `Quot.sound`. The translation, direct algorithm and signed transfer are separate arguments.

The [Python check](../experiments/requiring_more_of_the_offered_public_signs.py) at `5d554b141` compares 576 direct subset tests and 3,520 potential pairs on two small matrices. Of the latter 674 are supported. All 2,025 personalized floor choices on the smaller matrix agree with the obstruction, with 1,593 leaving every address nonempty. At 8,192 rows and 64 columns the former support has 5,167 left members. Requiring 4,746 on the right works. Requiring 4,747 collapses both sides, leaving 421 unused positions at the last feasible value.

The smallest signed comparison takes all four sign rows on two columns in increasing binary order. The first row has two negative coefficients and cannot be offered on the left. The other three can. Every right column has exactly one useful negative coefficient among those three, so a positive proof can use two but never three offers.

The eleven-name source uses 48 proper clauses. Names one through three offer the possible left members and four and five the right members. Names six through eight select the returned right list. Names nine and ten detect taking both adverse coefficients for the respective column. Name eleven raises the internal minimum to three. The two right membership tests for internal count two require the useful entry and at least one of the other two. The returned list has at least two members. This allows the internal sublists to be checked without extra guesses. On the left, where both right offers are required, the four marker masks read the forced three positive scores and one negative. On the right they give the complement of the corresponding adverse-pair bit. The selected left members in an auxiliary right list are immaterial to a left read and exist whenever both right members are justified.

At internal and outer count two there are five assignments, and each right marker sees both signs. Three further outer pins require taking every offer, leaving one assignment and two negative right scores. Raising the internal demand instead disables both right membership proofs and leaves no assignment. The actual body has 17,891 names and 69,863 base clauses. On both polarities the 216 signed checks gave 72 passes and the 24 direct-reader rechecks all passed. The prior weak modes also found word 1,023 in each live projected case at the final comparison. These disabled calls provide no satisfiable miss.

```sh
python3 -B experiments/requiring_more_of_the_offered_public_signs.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/LastCountForAnOfferedSign.lean)
```

**Disposition.** Retire existence of a positive sublist, even with a learned count floor, as a certificate of the actual maximal answer. A different proof rule would have to certify that answer while ruling out the above selective omissions, preserve genuine nonempty tasks after changing the rules and still fit beside the actual reader computation. No such rule or unrestricted lower bound follows.
