# Why a short certificate can reject every corrected cut

December 16, 2026. Family 947, BIAS. A [public procedure](choosing-a-parity-by-compressing-the-local-clause-tables.md) gets a small separating key on some inputs. Try a stronger version. Select many dense parities, with different local corrections, after reading every clause. Fit a distribution to them that guarantees a positive advantage on each pair of distinct solutions. Verify the margin by real sum of squares in the Fourier basis. Include ordinary fair parity as a safe fallback with known separation one half on every distinct pair.

**This strategy can be forced to use only the fallback.** There are proper formulas with exactly two solutions on which no polynomial list of the permitted cuts admits a polynomial certificate of even one half for the list alone. This includes lists that actually separate the two solutions on every draw. It also covers a proof by local determination of a short key. We give an explicit family, the format of the certificate that fails and the size charged. Reading and transforming the input by other means is still allowed in BIAS.

## The proposed certificate

Let $F$ be the printed formula, $N$ its number of positions, and $`X,Y`$ two independent lists of position variables. Let

```math
 \begin{aligned}
 s_i(X)&=(-1)^{a_i\cdot X+\phi_i(X_{J_i})},\qquad |J_i|\le h,\\[0pt]
 S(X,Y)&=\sum_{i=1}^m w_i s_i(X)s_i(Y),
       \qquad w_i\ge0,\quad\sum_i w_i=1,\\[0pt]
 D_j(X,Y)&=[X_j\ne Y_j],\qquad H=\sum_{j=1}^N D_j-1 .
 \end{aligned}
```

The exponent uses binary arithmetic. Weights, positions, linear forms and correction tables can all be chosen with arbitrary knowledge of $F$. For a pair of distinct solutions, separation with probability at least $p$ is equivalent to $`S\le 1-2p`$. The certificate is an identity of functions on the **whole** cube,

```math
 1-2p-S
   =\sum_a Q_a^2 + H\sum_b R_b^2
     +\sum_{C,\ Z\in\{X,Y\}} U_{C,Z}\,v_C(Z),
 \qquad (1)
```

where $C$ runs over clauses and $`v_C`$ indicates a violation. Coefficients are real, including in the multipliers. Count the total number of Fourier terms in the $Q$, $R$ and $U$ lists before squaring or multiplying. A Fourier term costs one regardless of the size of its support. This permits polynomial degree-bounded certificates in the raw positions at any fixed degree, as well as sparse calculations with dense parities. A parity and every partial XOR of its inputs each use one sign character. We charge the Fourier expansion in the actual positions if further arbitrary gates are substituted. No sparsity of an arbitrary circuit under that expansion is assumed.

Use the construction below on a satisfiable old formula with $n$ old names, with grid side $n$. Then $`N=O(n^5)`$ for old formulas without repetitions. Take $`h=o(n)`$, $`\log_2 m=o(n)`$ and total Fourier charge $`2^{o(n)}`$ or smaller. For all sufficiently large $n$, (1) is impossible even at

```math
 p=\frac12-\frac{1}{4m}.
```

The proof works with a fixed sufficiently small linear bound on the three logarithmic costs (count $h$ itself). In particular any fixed correction size and polynomial budgets qualify. This is a restriction on **proving** a guarantee. It rules out an exact maximizer that gives positive weight to a certified list in a mixture with fair parity. Indeed any positive weight, however small, must certify at least half on that list to match the fallback by the proposed comparison. A rule requiring no such certificate need not behave this way.

The comparison is with Fourier size in algebraic proof complexity. [Sokolov, STOC 2020, Theorem 4.2 and Remark 2.2](https://jakobnordstrom.se/docs/publications/Sokolov20_SemialgebraicProofs.pdf) lift a degree lower bound using a compliant gadget and explain why direct parity substitution can fail. [Bonacina, Galesi and Lauria, Computational Complexity 2023, Theorem 4.10](https://doi.org/10.1007/s00037-023-00242-z) treat the corresponding lift over roots of unity. Those statements concern refutation. Here the formula is satisfiable, includes every private gate in proper triples, and the objective itself can be chosen after the input. We need to keep that objective under control when changing a freely assignable letter. The proof below gives the required calculation directly. The comparison to sparse Fourier refutation, independent support and two-copy determination does not establish priority.

## The actual proper input

Begin with any **satisfiable** proper ternary formula on $n$ old names. An assignment of its old names, satisfying or otherwise, is called a label. For each old clause separately, replace it as follows. Set a bit $B$ equal to its violation indicator by two AND gates with signed inputs. Install a fresh copy of the following system, active when $`B=1`$.

Take a square torus of side $r$, at least three. Each cell has a vertex on a horizontal cycle, a vertex on a vertical cycle and a rung between them. This gives $`2r^2`$ vertices, $`3r^2`$ edges and degree three. Charge one fixed vertex by one, the others by zero. Require the XOR of incident edge values to equal the charge. This is impossible since each edge occurs twice. We implement the test **without printing the edge values as separate wires**.

- For each edge $e$ print a selector $`s_e`$ and two bits $`u_{e,0},u_{e,1}`$. Its effective value is $`u_{e,s_e}`$.
- At a vertex with ordered incident edges $`e_1,e_2,e_3`$, take each of the four forbidden triples $b$ and every selector tuple $`a\in\{0,1\}^3`$. For this choice print three private bits $z$ and the three clauses
```math
 (s_{e_j}\ne a_j)\ \lor\ (u_{e_j,a_j}\ne b_j)\ \lor\ z_j,\qquad j=1,2,3 .
```

- Print $`t=B\land z_1`$ and the clause $`\neg t\lor\neg z_2\lor\neg z_3`$.
- When $B$ is zero, require all selector and data bits to be zero and all $z$ bits to be one. Use implications from $`\neg B`$. Use the usual three AND clauses per gate. Expand each short clause by adjoining distinct spare names with every choice of padding signs. A true short clause satisfies all its copies identically. No spare variable is allocated.

If $B$ is one, the selector tuple matching the actual selectors excludes each forbidden triple, so the charged system would hold. Thus every genuine solution uses $`B=0`$ in every copy, and every satisfying old label has exactly one extension. Each old clause costs $`265r^2+2`$ names. We can take the old input to be just a cycle of implications expanded into proper triples. Its only words are constant, so the printed examples then have exactly two words and size $`O(n^3)`$ at $`r=n`$. All claims concern the printed proper clauses. The parts are identified for the proof and may even be disclosed.

## One shared moment table

Here is the formal substitute for an extension of a **false** label. It is not a Boolean solution. First use one common set of binary letters $`y_e`$ on the edges for **all** copies. Extra independent binary letters are called free. They are separate between copies. Reuse the same letters on both sides of every comparison of labels.

For each copy choose independent fair selectors. Put $`y_e`$ in the selected data position and a fresh free letter in the other. At a matching selector tuple set $`z_j=[y_{e_j}=b_j]`$. Otherwise pick one of the mismatches uniformly, independently at each tuple and forbidden triple. Set its $z$ to zero, every other mismatched $z$ to a fresh free letter and every matched $z$ to one. These choices are made once. For each label, substitute the true controller values and the pinned bits in the inactive copies. In the active copies use these common choices and put $`t=z_1`$.

Each site now holds an affine form in the letters. Every clause violation is identically zero or the indicator of one forbidden star on $y$. This follows directly on the three outer clauses. On a nonmatching tuple the selected mismatch blocks the final clause from failing. On a matching tuple the final clause fails exactly at the specified forbidden pattern. An unselected data letter occurs in outer clauses only where a selector literal is already true. A free $z$ has a different mismatch blocking the final clause. Thus **any one free letter can be replaced by an arbitrary affine form**, consistently in all its occurrences for that label, preserving the clause calculation.

We specify a real linear functional $L$ on characters in these letters. The constant one has value one. A character using any free letter has value zero. For an edge mask $A$ use the following rule with $`d=\lfloor r/8\rfloor`$, taking $r$ large.

```math
 L\big((-1)^{\sum_{e\in A}y_e}\big)=
 \begin{cases}
 (-1)^{\mathrm{charge}(U)},&|A|\le d,\ A=\partial U,\quad |U|\lt (2r^2)/4,\\[0pt]
 0,&\text{otherwise}.
 \end{cases}
```

Here $`\partial U`$ is the edge cut. A cut of size at most $d$ always has this unique small side. After deleting its edges at least $`r-d`$ horizontal cycles and as many vertical cycles are intact. The intact cycles all lie in one connected component. Any two intact horizontal cycles have a common intact vertical cycle with both rungs present, since at most $d$ rungs are lost. Every intact vertical cycle meets that component by a remaining rung. This accounts for at least $`2r(r-d)`$ vertices, more than three quarters of the graph.

Two facts follow.

1. A product of any character with a forbidden star indicator has value zero if it has a free letter or its initial edge mask has size at most $`d-3`$. In the latter case pair the terms in the expansion by toggling the full star. A noncut stays a noncut. For cuts the small side changes by that vertex, since the changed side has size less than half. The moment then changes by the required charge sign. The forbidden pattern has opposite parity.
2. Take a list of character masks such that for **every pair with equal free part** the difference of edge masks has size at most $d$. Its moment matrix of pair products is positive semidefinite. Group by free part and coset of the cut space. Different groups have zero entries between them. Within each group, take the sign of the difference from one reference mask. The product of two reference signs is the sign for the pair, since the symmetric difference of the two small sides has size less than half. This gives a signed all-ones block. Consequently the square of any linear combination in the list has nonnegative value. [HeavyCutInOneTable.blocks](../lean/HeavyCutInOneTable.lean) checks the finite sum at this last step.

The functional is used only on controlled lists. Requiring positivity at arbitrary Fourier support would fail on the contradictory graph.

## Holding the most heavily weighted sign fixed

Choose $j$ with $`w_j\ge1/m`$. Take any satisfying old label for this analysis only. For each of the at most $h$ addressed positions of its correction, fix at most three old bits to their values in that label. If the position belongs to a copy, fix the old clause inputs for that copy. Thus the copy stays inactive. All these addressed positions are now constants, including any intermediate controller bits.

Examine the linear mask of $j$. In a copy that can still be active, work on the active state. Fold $t$ into the corresponding $`z_1`$ by adding their coefficients. Controllers and selectors will be constants on each label once the random choices are made. If any such copy has a remaining data or $z$ position, choose one such position and fix at most three further old bits to activate that copy. This is feasible by the test for possible activity. Before choosing any selectors take a list of $`4m`$ different labels satisfying the fixes. They exist because at least $`n-3h-3`$ bits remain unrestricted.

The designated position becomes a free letter with probability at least $`5/24`$. For data this probability is one half. For $z$ there are on average $`3/2`$ mismatches and probability $`7/8`$ of at least one. Exactly one mismatch is reserved when present. By symmetry each position is free with probability

```math
 \frac{3/2-7/8}{3}=\frac5{24}.
```

In this event its letter appears with coefficient one in the exponent for $j$ on every listed label. Replace this letter, separately within each label, by the rest of that affine exponent. This makes the sign identically one. Each use of a given label has the same substitution. All formal labels still use one common set of remaining letters. If no such position was available, no adjustment is needed. The sign is already constant within each label, though it can differ between labels. In either case retain a subset $T$ of $`2m`$ labels on which this sign agrees.

## Sparsity survives the adjustment

First consider any fixed XOR of printed positions at any fixed list of labels, before the change of letter. For each label we know its active copies, and can cancel duplicates of $z$ and $t$ and of any other position within and between labels. Ignore constants, including selector positions. Whether a position is retained in this accounting depends only on its coefficient and the old labels. The remaining $s$ sites are data and $z$ positions, each contributing at most one edge letter. Each site has its own distinct potential free letter with probability at least $`5/24`$, so a zero free part requires that none of them be free.

One selector enters the choices of at most

```math
 2+2\cdot4\cdot8\cdot3=194
```

such sites, counting two data sites and both ends of the edge. Each site reads at most three selectors. Greedily retain sites with disjoint selector sets, discarding at most $582$ sites at each step. The retained events are independent, since any shared choice of a blocking mismatch would also share selectors. The probability that the free part vanishes and the edge support exceeds $`d-3`$ is at most

```math
 (19/24)^{(d-3)/582}.
```

Indeed otherwise there must have been more than $`d-3`$ sites to start with.

Prepare the following finite list of masks **before** any random choices, over the original $`4m`$ labels.

- Include the zero mask.
- For all ordered label pairs include the Fourier supports of the proposed $Q$, $R$, $U$ and every $`D_\ell R`$, using those two labels for $`X,Y`$.
- For each single label include all the Fourier masks of each $`s_i`$. Each sign has at most $`2^h`$ such terms before substitution.

For every two list entries take their sum as masks. Include also all variants adding the linear mask of $j$ on any subset of their at most four label occurrences. This covers the actual pair difference **after** changing a free letter. On each occurrence, the change either does nothing to that character or multiplies it by the original sign of $j$, whose correction was fixed. Constant factors do not change supports. This enumeration also covers a later choice of the $`2m`$ labels.

There are $`2^{o(n)}`$ tests. The sum of failure probabilities tends to zero and is eventually less than $`5/24`$. The same holds for sufficiently small fixed linear bounds on the logarithmic costs, since the list length is polynomial in $N$, $m$, $`2^h`$ and the total charge. Thus we can meet all tests simultaneously with any required designated position free. Fix such a choice. In particular every difference with no free part has edge support at most $`d-3`$. Taking differences against zero gives the same assurance for each single mask.

## The common comparison

For distinct labels of $T$, a differing old bit has disagreement indicator identically one. Use it to cancel the negative constant in $H$. The other terms of $`H R^2`$ become squares $`(D_\ell R)^2`$ because the indicators are idempotent. Hence every such term and each $`Q^2`$ has nonnegative value under $L$. Every $`U_{C,Z}v_C(Z)`$ has value zero, by the single-mask assurance and the forbidden-star calculation.

For each $i$ let $`s_i[t]`$ be its sign after substitution at label $t$ and put

```math
 K_i(t,u)=L\big(s_i[t]s_i[u]\big).
```

Each diagonal entry is one. Each entire matrix has nonnegative sum of entries, by applying positivity to the square of the sum of signs. Matrix $`K_j`$ is all ones. Thus

```math
 \sum_{t,u\in T}\sum_i w_i K_i(t,u)
 \ \ge\ \frac{|T|^2}{m}=4m.
```

The diagonal contributes $`2m`$. Some off-diagonal entry of the mixture is strictly greater than $`1/(2m)`$. [HeavyCutInOneTable.obstruction](../lean/HeavyCutInOneTable.lean) verifies this implication. Use those two labels in (1). The left side has strictly negative value, the right side nonnegative. This contradiction proves the claimed bound. The two labels need not be actual solutions. The contradiction uses the identity on the full cube and only the stated tests for positivity.

## Consequence for keys

Suppose a key of $b$ corrected bits has all its correction arguments together on $h$ sites. Write $`f_\ell`$ for the corresponding signs. For two copies put

```math
 E_\ell=\frac{1-f_\ell(X)f_\ell(Y)}2,\qquad
 \Delta=\prod_{\ell=1}^b(1-E_\ell).
```

Suppose we can certify that there is no distinct pair with equal key. Use (1) with left side $`-1`$ and the additional ideal generators $`E_\ell`$. Multiplying the identity by $`\Delta`$ gives a certificate for $`-\Delta`$ without these additional generators. They vanish on multiplication, and each square can absorb the idempotent factor inside it. The charge grows by at most $`2^{b+2h}`$, since each subset of key bits gives a single parity times a function of at most $`2h`$ sites.

Now take the uniform list of all nonzero binary linear combinations of the key, with $`b\ge1`$. The resulting correlation satisfies

```math
 -S=\frac{1-2^b\Delta}{2^b-1}.
```

Thus positive rescaling and adding one constant square gives (1) at $`p=1/2`$. In particular no key of logarithmic width with logarithmically many distinct correction arguments can have such a polynomial refutation on the family. We do not need the output combinations to have constant correction size here. The bound already allows $`h=o(n)`$.

This applies to the [table rule](choosing-a-parity-by-compressing-the-local-clause-tables.md#a-total-rule) even if reordered. For each inferred raw position $v$, agreement on the earlier required positions implies agreement at $v$ when both local tables hold. So there is an inequality

```math
 D_v\le
 \sum_{\text{prerequisites }u} D_u
 +\sum_{\text{local clauses }C}\big(v_C(X)+v_C(Y)\big).
```

For the first table take disagreements of the initial output bits as prerequisites. For an appended raw key position use equality with its own key disagreement. Every slack is a sum of squares on a constant number of positions. Use the point indicators times the square roots of the slack values. Starting with one copy of each $`D_v`$ on the left, eliminate dependencies in reverse order by adding the corresponding inequalities with nonnegative integer weights. Each position needs just one final weight, at most an exponential number of paths in the dependency graph. Their bit lengths are polynomial. This proves

```math
 \sum_\ell a_\ell E_\ell+
 \sum_{C,Z} b_{C,Z}v_C(Z)-\sum_v D_v
   =\sum_a Q_a^2
```

with polynomial charge. Adding $H$ and subtracting the key and clause terms yields the required refutation of $`-1`$. Consequently the table rule on the guarded cycles requires width $`\Omega(n)`$ under **every** ordering. Its positive advantage can shrink as $`2^{-\Omega(n)}`$ despite the promise of exactly two words.

## Checks and limits

[The printer](../experiments/guarding_each_old_clause_against_a_certified_key.py) checks real outputs as well as formal clause violations for the lifted cycle. [The dictionary test](../experiments/one_moment_table_for_a_whole_bank_of_corrected_parities.py) enumerates $223$ local alternatives and verifies the probability $`5/24`$. On the small layout it tries eight lists of four dense masks with two-position corrections. Each list has both data entries of one edge in the designated mask. The selected labels keep its copy active. The adjustment is made on the unselected entry, and every clause is checked again. The lists separate the true pair on respectively

```math
 4,2,3,1,3,4,2,2
```

of four draws. Each has a common table on eight labels with maximum off-diagonal mean correlation respectively

```math
 1/4,\ 1/2,\ 1/4,\ 1/2,\ 1/2,\ 1,\ 1/2,\ 1 .
```

This uses exact cut elimination at side three. For those lists the test directly checks that every difference **within a common residual class** has either empty edge part or a single star and that the signs multiply correctly. Side three is outside the asymptotic guarantee. This control tests these dictionaries only, without testing every potential multiplier or claiming the full lower bound there.

```sh
python3 -B experiments/guarding_each_old_clause_against_a_certified_key.py
python3 -B experiments/one_moment_table_for_a_whole_bank_of_corrected_parities.py
cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/HeavyCutInOneTable.lean
```

The Lean file checks the two finite implications on real sums with the standard axioms. Substitution, the simultaneous support estimate and the passage to (1) are mathematical arguments above. They exclude one class of certification methods. A public algorithm could use an uncertified rule, a different proof system or a distribution with large support. Even the old cycle can be recognized on the numbered print and solved immediately. The general BIAS decision remains open.
