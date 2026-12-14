# Branching on the effects of a binary component

December 13 UTC · Family 947 · [Receiver](../experiments/branching_on_visible_binary_effects_in_prism_guards.py) · [Joint tests](../experiments/check_visible_binary_effects_in_prism_guards.py) · [Forced and advance pins](../experiments/check_forced_pins_before_prism_effects.py) · [Numbered measurements](../experiments/recovering_the_numbered_prism_guard_with_six_binary_effects.py) · [Lean](../lean/VisiblePrismEffects.lean)

**Result.** A signed guard can have exponentially many assignments to its short clauses but only quadratically many different effects on its remaining clauses. The reader discovers those effects, checks each one once and recovers all its completions under arbitrary primary pins. It samples the two unobserved names exactly in expected polynomial time on its accepted inputs. In the example below all primary variables in the binary component also occur in ternaries. A single sign edit removes the entire marked sector.

## Recovering and using a list of effects

Grant the [numbered parse and two-sign branch budget](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md), the [previous list of actual binary assignments](branching-on-a-recovered-binary-component-with-few-allowed-assignments.md) and ordinary 2-SAT extension. The input consists of the same numbered guard, disjoint two-name measurements with their outcomes and two unobserved addresses. Require the two-split inversion, signed primary parse and unique default check. No partition of the primaries, list of effects or assignment is given. Preserve all earlier successful branches. On a branch refusal restart from the recovered CNF, retaining successful previous tests on each initial incidence component.

Consider a component with literal volume $L$ and excess $e$ equal to the sum of $`\max(0,|C|-2)`$ over clause occurrences. Try each component of its unit and binary rows in order of decreasing row count. Let $S$ be the names on the chosen short rows. Leave disjoint rows in the outside formula. Reject this trial if a longer row uses more than two names in $S$. Each remaining long row touching $S$ consists of an inside disjunction $I$ of one or two signed literals and a nonempty outside disjunction $J$. Use the sorted inside list as a key.

1. A pattern specifies the truth of every distinct $I$. List only realizable patterns. At each prefix test the short rows on $S$ together with the true keys as clauses and the negations of **every** literal of each false key as units. All these tests are binary. Stop at the first $L+1$ realizable patterns. An empty list certifies inconsistency of the short rows.
2. For each pattern drop every row on a true key and retain the outside clause of each occurrence on a false key. Recompute the outside incidence components. As before write $P(a)=a(2a-1)$. Require the sum of $P$ on all resulting component excesses over all patterns to be strictly less than $P(e)$. Require the previous single-name forest construction to succeed on every residual. Only one new branching operation per initial component is allowed.
3. At extension time apply **all current pins** to the appropriate sides. Solve the internal 2-SAT again on each candidate pattern, passing the resulting assignment as additional pins to the disjoint outside test. Accept exactly when each original component has a feasible pattern. Restore [disappearing names](when-a-pinned-primary-disappears-from-the-guard.md), respecting supplied pins. Any remaining free primary may have either value.

For correctness, every full word determines its pattern on all keys. Given the pattern, any compatible internal witness and any compatible outside witness splice into a full word satisfying every crossing occurrence. Two different patterns on present keys cannot include the same internal word. This proves exact extension for **every** set of pins, including contradictory branches and pins on internal names absent from the outside. A fixed representative of a pattern can fail this test.

Each successful prefix extends to a leaf. Ordered depth-first enumeration therefore uses polynomially many binary tests per leaf and to certify exhaustion. There are at most $L$ candidates, each with at most $L+1$ visited leaves before stopping. Per candidate, before any descendant construction, price at most $L$ residuals of volume at most $L$ each. Once affordable, the [partial-forest bound](../lean/UnbalancedGuardBudget.lean) charges at most $P(e)$ ordinary internal decisions even on a failed descendant attempt. The list cap pays for zero-excess children too. There is no nested product of effect counts. Thus construction including failed attempts, and each subsequent extension query, take polynomial time.

Traverse prefixes of the **original primary word**, pruning only on failed extension. This yields every marked completion exactly once with polynomial delay. If there are $W$ such completions, first replacement gives the floor XOR with masses $1,W$ and expected visits at most $`1+\log(1+W)`$ plus an exhaustion check. Use the [same exact thermal correction and fair second bit](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#the-returned-pair), including the fresh floor-zero test on the nonfloor arm. This gives the original positive-temperature pair law in expected polynomial time. The inherited short coin gives strict joint variation below $1/4$ under its checked tail bound. Numeric counting and a uniform sample of a full marked assignment are unnecessary.

## Two connected banks

The first screen was a monotone chain of seven transition bits. Link $`q_i`$ to $`q_{i+1}`$ by implication, put $`q_{i+1}\lor a_i`$ on positions zero through six and $`\neg q_i\lor b_i`$ on positions one through seven. Enforce $`a_i\lor b_i`$ at both ends. Only the position of the transition can have a false disjunction. Direct enumeration gives 3,840 words and seven patterns. For a comparison where no transition variables have to be hidden, use the following larger construction.

Take $`k\ge3`$, $m=k+5$ and two banks, each with $k$ positions indexed from zero. At each position put three primary bits $`a_i,b_i,h_i`$. Impose
```math
 a_i\Rightarrow h_i,\qquad b_i\Rightarrow h_i,\qquad
 b_i\lor a_j\quad(i\lt j).
```
Join the two banks by one positive disjunction of their respective $`h_0`$ bits. Call the first bank's $`h_0`$ bit $s$. These are all the short rows.

Use $m$ disjoint [42-word cells](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale) numbered from zero. Each has three groups $A,B,C$ of three bits, with 27 ternaries and no q-Horn chart. Its solutions have a constant zero group and a constant one group. Join **each** position of **each** bank to **every** cell by
```math
 (a_i,b_i,A_0),\quad
 (-h_i,-x,u),\quad(-h_i,-u,v),\quad(-h_i,-v,x)
 \quad (x=B_0,C_0).
```
Use one first row and two triangles with distinct fresh private pairs $u,v$. A minus sign denotes negation. The triangles copy $x$ when $`h_i=1`$ and leave both private bits free when $`h_i=0`$. Using separate private pairs avoids making the other contacts redundant as soon as one triangle is active. The incidence graph contains a complete bipartite minor with parts of size $2k$ and $m$ by contracting the connected position gadgets and each cell.

Add three positive rows $`(s,X_0,X_1)`$ at cell zero and three negative rows $`(-s,-X_0,-X_1)`$ at cell one, with $X=A,B,C$. Cell zero forces $s=1$ because a constant zero group otherwise violates its pair. Then cell one is impossible because it has a constant one group. On the positive source change just $`-A_0`$ at the latter contact to $`A_0`$. Now $A$ must be all ones at cell one. There are eleven choices there, obtained by taking $B,C$ with neither first pair both one and at least one group all zero. Every binary assignment with $s=1$ extends, for example by taking $A$ all ones, $B,C$ all zero everywhere and all private bits zero. In particular the sign gadget is simple given its roles. We compare actual extension algorithms on recovered rows.

### Counts and cost

A hole is a position with $`a_i=b_i=0`$. There is at most one per bank. At a hole the value of $`h_i`$ is free. Elsewhere it is one. A hole forces $`b_j=1`$ before it and $`a_j=1`$ after it, leaving $`D=2^{k-1}`$ settings for each choice of position and $`h_i`$. Without a hole the positions different from $(1,1)$ consist of a string of $(0,1)$ followed by a string of $(1,0)$ in their inherited order. Choosing those positions and a cut gives
```math
 \sum_j \binom{k}{j}(j+1)=(k+2)D.
```
Thus there are $(3k+2)D$ words and $2k+1$ patterns per bank. A contact sees exactly the hole indicator and the value of $`h_i`$. The extra tests on $s$ are already determined. The cross-bank row rules out a single pair of patterns, each with $D$ settings. The totals are
```math
 \big((3k+2)^2-1\big)D^2\quad\text{words},\qquad 4k(k+1)\quad\text{patterns}.
```
The former exceeds the old literal cap $3E+2(k^2+3k+1)$ for $E=m(14k+27)+6$. For $t=k-3$ even the lower bound $`D^2\ge16(1+t)`$ leaves a surplus $144t^3+1156t^2+2415t+208$.

Every pattern leaves the $m$ cells disjoint with their 27 core rows intact and only short additions. Their ordinary constructors succeed by the existing cell proof. The total charge is $4k(k+1)mP(27)$. Subtracting it from $P(E)$ gives
```math
 392t^4+4412t^3+10896t^2+14579t+72666>0.
```
For an independent count put $F=16^m$, accounting for the two free triangles per cell when a position has $`h_i=0`$. The weighted binary count with $s=1$ and its part with no holes are
```math
 Z=(2k+2+(k-1)F)(2k+2+kF)D^2,\qquad Z_0=(k+2)^2D^2 .
```
Any hole requires $`A_0=1`$ everywhere. This leaves all eleven allowed words at cell one and halves the other cell counts by complementation. Thus the positive marked count is $`11(Z_0\cdot42^{m-1}+(Z-Z_0)\cdot21^{m-1})`$. The receiver never uses this formula.



## Comparisons on the same signs

All singleton truth patterns on any ternary are possible in the binary background. For a contact on $`a_i,b_i`$ set those two arbitrarily with all $h$ bits one and all other bank bits one. Either value of one $`h_i`$ is possible by allowing a hole there. Cell and private names are initially unrestricted. Thus the [implication-chain cleanup](adaptive-implication-pins.md) does nothing. Any exact bijunctive residual obtained only by pinning still needs to touch every ordinary cell on the branch with all bank bits one. Otherwise, fixing the other cells, take the three constant-group patterns $100,010,001$ on that cell with the private copies adjusted. Their majority violates a positive row, whereas projections of binary formulas are closed under majority. Here touching a private bit counts as touching its own cell.

The forced value of $s$ precludes complementary witnesses. The [free-half rule](../experiments/reaching_a_late_exhaustive_search_on_the_guarded_prism.py) would require an affine family containing at least half of the marked possibilities. Fix the bank bits in such a family. Each ordinary cell projection has at most 32 choices out of 42 or 16 out of 21, since its size must be a power of two. The exceptional cell has at most eight out of eleven. Free private bits contribute at most their full factor. Summing over bank values bounds the proportion by $`(16/21)^{m-1}(8/11)<1/2`$.

### Initial single-variable cost

Here even unit propagation after both signs of any first guess leaves too much excess for the earlier single-variable test. Use the following lower bounds on the excess of **one connected child on each sign**.

| Guessed name | First bound | Second bound |
| --- | ---: | ---: |
| $`h_i`$ | $(14k+21)m$ | $(6k+12)m$ |
| $`a_i`$ or $`b_i`$ | $(14k+20)m$ | $(6k+18)m$ |
| Cell or private name | $(14k+20)m$ | $(14k+20)m$ |

For $`h_i=1`$ at most six rows per cell and the six special rows stop contributing. For $`h_i=0`$ we get a hole, hence $`A_0=1`$ everywhere. The other bank retains at least $k-1$ untouched positions, each with six triangle rows per cell, in addition to 18 surviving core triples. The possible extra positive contacts at cell zero are satisfied or binary. A true $`a_i`$ or $`b_i`$ also fixes $`h_i`$ and loses one more row per cell. A false value forces some other positions of the same bank through the triangular rows but leaves the opposite bank and the cores intact. In these cases surviving positions join all cells, with the private triangles still attached to $`B_0,C_0`$. A cell or private name affects at most $4k+10$ rows, causes no units and leaves the other links connected. When the anchored bit of a triangle is guessed, its remaining private-to-private triple still touches $`h_i`$.

For $t=k-3$, subtracting $P(E)$ from the sum of the two prices in each of the first two rows gives respectively
```math
\begin{aligned}
72t^4+1536t^3+10626t^2+23616t+318,\\[0pt]
72t^4+1624t^3+12576t^2+37915t+34966 .
\end{aligned}
```
The last row only increases the second comparison. The old joint branch also fails on this sole short component by the assignment cap, or earlier by its accumulated price.

### Granting the earlier probe and more

The [two-extra-bit refusal test](which-local-probes-refute-a-binary-guard-switch.md) detects the special switch in the tested positive instances. Give the earlier methods every forced literal at the start. These are $s=1$ and $A=111$ at cell one. All other bank bits vary individually by the hole construction. In other cells one can vary each group using no holes and the six constant-group choices. Either of the last cell's $B,C$ bits can vary with the other group zero. The private bits can copy varying anchors. The next argument applies to a full extension traversal, which must retain even a particular prescribed solution.

Follow the positive solution with all bank names one, every $A=111$, other cell groups zero and private bits zero. Allow $p=o(k)$ further advance pins on this path. Protect the positions in each bank except position zero and positions touched by a pin, counting a private pin against its position too. Protect cells from index two on except those touched by pins, counting a private pin against its cell. Include **all** private bits at a protected cell in that cell. Thus at least $k-1-p$ positions in each bank and $m-2-p$ cells are protected. Call their endpoint bits and cell bits, including those private bits, the protected names.

Until the first decision touching protected names, arbitrary assignments **along this path** elsewhere leave each protected name individually variable. A hole with $`h_i=0`$ in either protected bank position permits the change of all three of its bits, keeping other banks and cell groups at the designated word. To vary a protected cell or one of its copies, keep the banks all one and vary its constant groups. Unit propagation therefore cannot fix any protected name. The protected contacts and cores form one connected subformula containing a full cell, so a q-Horn chart cannot finish it.

At the first single-name decision touching this subformula:

* For a position name, its designated sign still allows every other protected position to have a hole and every protected cell to vary. For the other sign take a hole at that position. A hole at any one protected position in the opposite bank remains possible simultaneously. Each protected $B,C$ bit and each corresponding copy can still vary with $A$ all one and the other group zero. Hence all six triangle triples per protected opposite position per protected cell survive together. They connect via the anchors and the common $h$ names even if all $`A_0`$ bits become fixed.
* For a cell name or a private copy choose the affected cell's constant groups and copies to realize either sign. All other protected cells can still vary independently with every bank bit one. To see why **unit propagation** leaves every protected position untouched, leave those positions unset, complete all other names as above and copy the anchors. Each triangle is satisfied by the copies alone. Every unsatisfied bank implication or cross-position row has at least two unset literals, as does each remaining $`(a_i,b_i,A_0)`$ row. This is a consistent partial assignment stable under unit propagation even if the challenge fixes $`A_0=0`$. That last value could cause additional semantic implications under a stronger solver.

Consequently, in suitable sign order, connected excesses are bounded below by
```math
 a=(m-3-p)(27+14(k-1-p)-7),\qquad b=6(m-3-p)(k-1-p).
```
Their ratios to $E$ tend to $1$ and $3/7$. The prices sum to more than $P(E)$ for large $k$, hence exceed even the original parent budget. The same refusal holds for any fixed positive power of the excess.

If the previous joint reader branches on a short component containing a protected position name, that component contains the protected part of its bank, interconnected by the binary implications and triangular rows. It has at least $`2^{k-1-p}`$ settings. Set all the protected $b,h$ bits to one and vary their $a$ bits freely, keeping every other short-row value at the designated word. The cap is polynomial. A short component touching a protected cell but no protected position can meet it only through activated private triangles. It copies one anchor at this one cell, with both values possible. Each value leaves all other protected contacts and cells, again exceeding the price jointly. A short component touching neither set still has to process the designated branch by the single-name rule. This proves the asserted obstruction for the previous full-extension constructors with initial correct pins and unit closure. It permits other algorithms to decide the signs, or to find a single satisfying assignment by choosing a favorable subset of the effects.



## Checks and boundaries

The [signed comparison](../experiments/check_visible_binary_effects_in_prism_guards.py) used both signs of $k=3$ under a primary permutation and sign changes. It recovered 94,869 labels, 282 primary names and 577 clauses. The older pin test needed 263 against 17. All 1,920 binary words were counted independently. The positive marked count was 35,084,775,709,092,077,360,918,905,856,400 and the negative count zero. Bank and private pins were exercised on the returned extension. The minimum single-variable charge after unit closure was 622,488 against 622,170. Pricing 48 patterns gave 549,504. The positive $k=4$ primary replay had 12,480 assignments and 80 effects. The overflow control stopped on effect 57 at cap 56. A long row with three internal names triggered the arity refusal.

On the positive source after the [two-probe inference](which-local-probes-refute-a-binary-guard-switch.md) of $s=1$, the minimum single-variable price at $k=3$ was 530,376 against 507,528. [Granting all forced values](../experiments/check_forced_pins_before_prism_effects.py) left 455,781 against 443,211, and at $k=4$ left 915,994 against 865,270. The earlier joint reader declined throughout. At $k=96$ a disclosure on one private triangle was followed by fixing all 2,340 names outside the protected set, including that disclosure. The remaining connected component had 76,713 names. The six sampled splits, including a copy on an exposed position at a protected cell, respected $a=129592,b=54708$ against original excess 138,477.

For the [numbered replay](../experiments/recovering_the_numbered_prism_guard_with_six_binary_effects.py) take the [earlier compact three-cell control](branching-on-a-recovered-binary-component-with-few-allowed-assignments.md#received-evidence-and-boundaries). Append two names 36 and 37, one binary exclusion per new name against switches 28 and 29 respectively, and the fifteen triples $(36,37,x)$ for $x$ in the first three $A$ and first two $C$ positions of each cell. Eight binary words give six effects. The first two cells force both switches off. In the positive case each of the three nonzero settings of the new pair leaves 19,404 choices. At zero it forces $A=111$, the first two $C$ names one and therefore $B=000$ in every cell, leaving eight choices. The marked counts are 58,220 and zero. Keeping just one successful representative per effect would give 19,412 on the positive input.

The single-variable price was 34,986. Eight joint assignments cost 34,344. Six effects cost 25,758 against 25,878. The earlier joint and free-half readers declined on all four numbered inputs, crossing the sign edit with both tap signs. In a canonical **predecoded bundle frame**, the receiver took 6,408,472 bundles, 20,237,114 shuffled measured pairs with outcomes and the two unobserved addresses. It recovered 18,738 labels and checked the default plus all four pinned outputs when feasible on 192,254,160 free physical names. The native templates and repetitions were implicit. The short-coin variation bound passed. The rare thermal rejection experiment was not simulated. The growing test above starts at labelled triples or primary clauses.

The [Lean development](../lean/VisiblePrismEffects.lean) proves `allNegative`, `uniqueKey`, `splice` and `pinned` in namespace `VisiblePrismEffects`. The last theorem states extension equivalence for arbitrary signed clause lists split into inside, outside and crossing parts, with both sets of pins outside the existential witnesses. This implies the required binary case. Key uniqueness is on the **observed keys** only. The checked proof grants the partition. Acquisition, complexity and pricing are separate arguments. Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reported no axioms for `uniqueKey`, and only `propext` and `Quot.sound` for the other three.

```sh
python3 -B experiments/check_visible_binary_effects_in_prism_guards.py
python3 -B experiments/recovering_the_numbered_prism_guard_with_six_binary_effects.py
python3 -B experiments/check_forced_pins_before_prism_effects.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/VisiblePrismEffects.lean
```

The test can still reject when even the visible effects form an exponential list. Separating small interfaces without enumerating all joint effects is a distinct question. General guarded sampling and the conditional complexity target remain open.
