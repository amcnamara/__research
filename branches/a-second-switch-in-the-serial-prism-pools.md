# A second switch in the serial prism pools

The [serial branch reduction](reading-a-serial-prism-branch-with-two-unobserved-names.md) works with fewer binary clauses. Write $b=n+1+m$, $h=14m+4b$, $B=7h+4$ for the switch on a nonempty $m$-clause formula over $n$ variables. For precision $`p\ge1`$ the following length suffices.
```math
 r=B+p+1,\qquad k=\left\lceil 10r/7\right\rceil .
```
Use the same order of source names and pool contacts, and the same independent default as in the original construction. The old length was $2r$. The stronger count retains the original erasure estimate.

## Which bits can change

Call the nonconstant primary words with the positive start of $z$ equal to one or zero $E$ and $H$ respectively. Use the [two signed paths and sorted heads](two-directed-choices-at-the-six-regular-guarded-prism.md). When the lock is active each red one needs a red one successor and each blue zero needs a blue zero successor. Take the $k$ prepended clauses in their original order. In cell $i$ let $`s_i,y_i`$ denote the two primary positions for $`\neg z,x_i`$. Their four contacts, in order within each pool, are the two $P$ sites with ordinary value zero and the two $Q$ sites with ordinary value one.

Here are the boundary conditions used below.

* The starts of the two contact intervals in zero-based pool order are $k+4m+2$ and $k+b+2$. Each corresponding switched head sees one blocked rail target and its occurrence. The opposite heads targeting these intervals from outside the pools are on inactive rails. Indeed the largest contact index is at most $`3k+\max(4m,b)+1`$ and twice this plus three is below the rail length $10k+6m+8b+3$. This uses the same sorted-list convention, and $`k\ge4m`$ suffices for the prescribed red equalizing chain.
* A switch in $P$ needs a one at its occurrence. A switch in $Q$ needs a zero. Two successive switches within one pool are impossible. An ordinary site immediately before such a run would lose both successors. Conversely any set of isolated switches satisfies the ordinary chain heads, provided the initial sites stay ordinary and the active lock is kept.
* In $E$ the negative start of $z$ is zero. The blue walk forces all $`s_i=0`$ and the red clauses then force all $`y_i=1`$. The new variables have private starts $(1,0)$. Hence the second $P$ and first $Q$ contacts alone may switch. All $4^k$ possibilities occur with ordinary exterior pools on the all-one source completion.

Project an easy word away from all six positions per cell, the old core and every pool site touching the old core in a signed clause. Also erase the immediate exterior neighbors of both intervals. Write $C$ for the resulting set of retained words. The old core consists of $6m$ old shared positions, $8m$ old red private sites and $4b$ old blue private sites. Each has six incidences, each touching at most one pool name except a possible inactive head with two pool targets. In that case an incoming edge of its live route comes from outside the pools, with no pool target on that incoming row. Thus the cost is at most six pool names per old site, including an exit. The $4$ exterior neighbors give the total $B$ together with the old core. None of the erased pool sites is a contact. Consequently
```math
 4^k\le |E|\le |C|2^B 4^k.
```

On a satisfiable formula fix one old satisfying assignment and set $z=0$. For an old disjunction $(u,v,w)$ take the switching bit of $`(z,u,\neg t),(t,v,w)`$ equal to the truth of $u$. Fill the old core with the corresponding truth values at occurrences and the prescribed private route values. The positive arm of $z$ now has zeros and the negative arm starts at one. Keep the new private starts $(1,0)$ and all retained bits. Clear all erased pool sites to ordinary. Every retained switch still has its old supporting target. Every inactive core head whose value changed can use its cleared targets. The outside pool neighbors are now ordinary regardless of the projected word.

## The two counts at this boundary

First set every $`s_i=1`$. The $`y_i`$ are individually free. The red clause has a continuation already, and a zero at $`y_i`$ can continue to the blue exit of its variable. Each first $Q$ site is ordinary. Keep track of just the preceding second $P$ switch, with zero meaning ordinary. If $`y_i=0`$, the second $P$ site stays ordinary and either second $Q$ value works. If $`y_i=1`$, the second $Q$ site stays ordinary and the second $P$ site can switch exactly when the first one stays ordinary. The first $P$ site can switch only after a clear second $P$ site. With input state indexing rows this gives
```math
 M=\begin{pmatrix}6&1\\3&1\end{pmatrix},
 \qquad (v_j,w_j)=(1,0)M^j,\qquad S_j=v_j+w_j.
```
The old six choices return to state zero. Retaining the extra choice and its actual outgoing state gives $`S_1,S_2,S_3=7,46,301`$. Distinct pairs of a retained word and an interior give distinct hidden words. Thus $`|H|\ge |C|S_k`$.

One can count the whole six-site interior at the same fixed exterior. The blue constraint makes all zeros of $s$ a suffix. This arm has no later old negative occurrence of $z$ and ends at a zero. After $j$ leading ones the number ending with the second $Q$ site switched is $`D_j=2v_{j-1}+w_{j-1}`$ for $`j>0`$, with $`D_0=0`$. At the first zero, $y$ is forced to one. The second $P$ switch is free and the first $Q$ switch needs the preceding second $Q$ site clear. Further zeros have four independent choices each. This gives exactly
```math
 S_k+\sum_{j=0}^{k-1}(4S_j-2D_j)4^{k-1-j}
```
interiors, starting $11,86,619$. The expression counts extensions after the specified exterior restoration. Other core and exterior settings may contribute additional words.

For the reduction, $`v_j\ge5w_j`$ follows by induction since $`6v+3w\ge5(v+w)`$ when $`v\ge2w`$. It gives $`2S_{j+1}\ge13 S_j`$. As $`13^{10}>2^7 8^{10}`$, taking tenth powers gives $`S_k\ge 2^r4^k`$ when $`7k\ge10r`$. The extra bit in $r$ pays for $`|E|+1\le2|E|`$. In particular $`|H|\ge2^p(|E|+1)`$ on YES. On NO $H$ is empty by the blue and red path implication.

[SerialPoolTransfer.gain](../lean/SerialPoolTransfer.lean) checks the matrix growth and integer exponent comparison. A clean Lean 4.19.0 run with `lean --trust=0 -DwarningAsError=true lean/SerialPoolTransfer.lean` reports only `propext` and `Quot.sound` for `step` and `gain`. The identification of the signed slots, the injection and the tap calibration are mathematical premises of this use.

## Signed controls

The [independent replay](../experiments/check_the_boundary_of_the_two_serial_prism_pools.py) uses `amplified` to produce signed rows and the probe index. It recovers the cells by following the blue arm opposite that index and reading the other red successor at each shared occurrence. It takes the old core from blue predecessors before the first fresh variable and red descendants after the last fresh clause, excluding the replacements. Literal incidences give the pool coordinates to erase. No generating positions or head labels enter that reconstruction.

For $(1,-1,-1)$ with $k=1,2,3$, raw enumeration of fixed interiors gave both sequences above against $4,16,64$. The old and erased pool sizes were $(26,78),(26,78),(26,80)$. A separate Z3 test sought an easy exterior and a legal sequence violating even one restored literal row. Each query was unsatisfiable. Retaining the next $Q$ site can instead violate $(-196,197,198)$ at $k=1$, with analogous failures at both larger lengths. The contradictory clauses $(1,1,1),(-1,-1,-1)$ at $k=1$ have no nonconstant hidden word.

Counting by [signed projection and residual branching](../experiments/check_a_late_prism_fork_from_raw_signed_clauses.py) gives the following totals. The independent default and constant zero each read zero. Constant one reads one.

| Input | Distinct active cores | Zero bin | One bin |
| --- | ---: | ---: | ---: |
| Satisfiable, $k=1$ | 68 | 58,611,506,690 | 225,853,834,465 |
| Satisfiable, $k=2$ | 132 | 27,442,518,729,122 | 36,129,663,823,105 |
| Contradictory, $k=1$ | 328 | 2 | 4,509,781,263,187,201 |

On each first-cell input, both marker orientations gave valid numbered selections for the default, both constants and one example in each available nonconstant branch. The two slots read complementary values. The ordered indices were $(72154,72153)$ and $(94996,94995)$. At $p=8$, the reduced lengths $279,459$ gave $16,371$ and $26,889$ primary sites and actual erased widths $116,189$. These larger checks cover layout and the exponent comparison.

Using the [registered calibration and heat bound](reading-a-serial-prism-branch-with-two-unobserved-names.md#normalization-and-decision), common lift multiplicities cancel. The probability of XOR one at the floor is $`(1+|E|)/(3+|E|+|H|)`$. It is at most $`2^{-p}`$ on YES and at least $`1-2^{-p}`$ on NO. With $N$ logical spins add at most $`2^{-13N-217}`$ error. The first bit is fair, so the same error applies to the whole pair law. The replay stops at numbered selections and grants the earlier physical decoder. It does not run a new microscopic printer, acquire a sampler or assume a hard case for generic SAT.
