# Choosing disjoint terminal pairs on unary guard trees

Let $n$ ordered flags be optional. Setting a flag requires its guard to be true. Each guard is a constant or one literal of a strictly later flag. There are $k$ lists of pairs. Each endpoint occurs once across **all** lists, and no guard reads any endpoint. Each list requires the XOR of its pair products to be one.

**There is a deterministic search in $`2^{O(k\log(k+2))}(n+1)^{O(1)}`$ time.** It returns a full word or reports impossibility. This rules out the proposed parameterized hardness transfer on this intersection unless $`\mathrm{FPT}=\mathrm{W}[1]`$. The two [earlier reductions](disjoint-quadratic-readouts-on-ordered-binary-flags.md) respectively test internal positions and use two-input guards. Either change matters. The order and the guard list here are supplied.

## What a pair forces

Link each flag with a positive literal guard to its required parent. Each component is a rooted tree. For a terminal $p$ write $`P(p)`$ for its path to the root, including both ends. Drop pairs reaching a root with constant zero guard. Keep those roots as possible targets of other guards. A root with negative guard requires one further flag $`b(p)`$ to stay zero, called its blocker. A free root has no blocker.

Any solution contains one active pair per list. Conversely pick one pair per list. Make just the union of their positive paths active. This works exactly when no selected endpoint's blocker lies on a selected path. Indeed each blocker is outside its own positive component by the strict order. A conflict is impossible in any original solution, and without conflicts the union obeys all guards. Every tested flag is terminal, so a path activates no other tested flag. Global disjointness makes the contribution exactly one in each list.

This already explains a failed threshold relay. Number positions on a positive chain from its free root. Give one fresh terminal the guard at position $p$ and another the negation of position $`q+1`$ (free beyond the end). A path union activates both exactly for $`p\le q`$. On four labels this admits six false equalities. The search below covers **arbitrary** unary trees and either polarity.

## One order for both constraints

Give every flag a distinct rank $`\pi`$. The order has three properties.

1. The root of a positive tree precedes its descendants. At every branch visit a largest-subtree child **last** in depth-first order. Call its edge heavy and all other child edges light. Each positive ancestor path meets at most $`1+\lfloor\log_2 n\rfloor`$ heavy chains, counting singleton chains. Every light edge at least halves subtree size. The number of light edges above a chain is its light depth.
2. If $`P(p)`$ meets the heavy chain containing $q$, then
```math
 q\in P(p) \quad\Longleftrightarrow\quad \pi(q)\le\pi(p).
```
If the path leaves that chain before reaching $q$ in root-first order, it ends there or enters a light subtree visited before the continuation to $q$.
3. For flags with blockers,
```math
 \pi(r)\le\pi(s) \quad\Longrightarrow\quad \pi(b(r))\ge\pi(b(s)).
```

To realize the last property, contract each positive tree. Draw a link from each component with a blocker to the component containing that blocker. This is a forest by the supplied order. Give a component depth equal to the number of such links to a root. Order depth zero arbitrarily by components. Build each next depth by sorting its components by decreasing position of the blocker in the preceding depth. Break ties arbitrarily and keep every component consecutive, internally ordered as above. Finally concatenate the even depths in increasing order and the odd depths in decreasing order. Passing from a positive depth to its predecessor reverses this depth order, both between parities and within each parity. The within-depth sort takes care of equal depths.

## Finding prefixes without knowing the solution

Orient the printed pairs arbitrarily. Their left and right positions give $`h=2k`$ separate roles. Each role has all the surviving endpoints in that position, sorted by rank. For the proof fix an unknown successful selection $`v_i`$ in each role $i$. We will enumerate restrictions of the lists such that in at least one restriction all selected endpoints remain and the prefixes ending at them contain **no conflict across distinct roles**. Conflicts within one role are harmless.

Hash heavy-chain heads into $`O(h^2)`$ buckets. For each role $j$ guess absence of a blocker, or the light depth and head hash of the chain containing $`b(v_j)`$. Require the guessed data of every remaining candidate in that role. At a given light depth a path meets at most one chain. Give each candidate $p$ the profile consisting of the indices $j$ for which its path has the guessed chain hash at the guessed depth. Guess one such profile per role and keep only candidates with that profile.

For the fixed solution it suffices to avoid hash collisions on at most $`h^2`$ unequal pairs of heads. These are the actual blocker heads compared with the heads met at the corresponding depths by the selected paths. Choose a successful hash as below. The selected profiles now record real chain intersections.

Consider candidates $p$ and $r$ in the retained prefixes of distinct roles $i$ and $j$. If $`b(r)`$ lies on $`P(p)`$, the profile of $p$ contains $j$. Thus $`P(v_i)`$ meets the heavy chain of $`b(v_j)`$. The original choices are compatible. The second and third order properties give

```math
 \pi(p)\le\pi(v_i)\lt\pi(b(v_j))\le\pi(b(r)).
```

This contradicts ancestor order. Collisions involving candidates other than the solution are allowed.

**Profile count.** For each marked blocker chain its column of incidences is the set of selected roles below its head, including the head. Two columns are nested or disjoint, since they come from rooted subtrees. Keep only these laminar families, checking the condition after every guessed role. Every restriction to the first $a$ roles remains laminar. The number of partial families is at most $`(h+1)^{h+a}`$. Arrange distinct nonempty sets by inclusion, order copies of an equal set in a chain and give each empty column an isolated root. Encode the parent of each of the $h$ columns (or none) and the deepest containing column of each role (or none). Following parents reconstructs every incidence. Each visited family tries at most $n$ extensions, since only observed profiles are used.

**Hash count.** For $`k\ge1`$ take powers of two $M$ and $B$ rounding up $n$ and $`4h^2`$ respectively. Number heads by their flag indices starting at zero. If $`M\le B`$ use identity. Otherwise try all odd multipliers $`a\lt M`$ and use

```math
 H_a(x)=\left\lfloor\frac{(ax\bmod M)B}{M}\right\rfloor.
```

A difference $`2^e w`$ with $w$ odd becomes a uniform odd multiple of $`2^e`$ modulo $M$ under uniform odd multiplication. Collision requires circular distance strictly below $`M/B`$. This is impossible for $`2^e\ge M/B`$. Otherwise the two end intervals contain a fraction $`2/B`$ of these multiples, by counting odd integers. A union bound gives the needed hash. There are $`O(n)`$ trials.

## The binary clauses return an actual word

One variable per remaining terminal indicates inclusion in the prefix. Implications make each role a prefix. Forbid every conflicting pair from distinct roles by a negative clause, including roles of the same list. For one list consider every pair of initial segments of lengths $a$ and $b$ with no printed edge inside. Require the next left terminal or the next right terminal to be included, interpreting an exhausted side as false. These are positive binary clauses. They are necessary for a pair in the prefixes, and the actual lengths violate one such clause whenever no pair is present. The implementation uses only the largest bad right length for each left length. It is just before the earliest right mate encountered, or the whole right list if there is no such mate.

Solve by implication components. Choose any included edge per list and activate the union of its paths. Recheck the original word. This is sound even on a bad hash, and the compatible prefixes proved above ensure completeness. An empty list rejects immediately. With no lists the zero word works.

Processing a profile choice costs polynomial time. The per-role guesses before profiles cost at most

```math
 (1+B(1+\lfloor\log_2 n\rfloor))^h
   =2^{O(h\log(h+2))} n^{O(1)},
```

since $`(1+u)^h 2^{-u}`$ is at most $`(O(h))^h`$ for nonnegative $u$. Combining this with the profile and hash counts gives the claimed time. In particular $`k=O(\log n/\log\log n)`$ gives polynomial search. The argument leaves the full logarithmic regime open.

## Checks

[Search](../experiments/terminal_pairs_on_ordered_unary_guard_forests.py) and [independent full-word comparisons](../experiments/check_terminal_pairs_on_ordered_unary_guard_forests.py), signed at `7eb5d6aad`, checked the order on all 46,080 six-flag guard forests. Of 20,736 six-flag test instances 7,938 passed. Of 1,980 mixed instances 1,059 passed, including trials with multiple nonsingleton lists in the comparison. Exhaustive search agreed throughout. In the 512-flag control, two initial multipliers confuse the heads at 510 and 511. The third returns exactly the active flags $`1,3,4,5,510`$. The two-pair shared-root control accepts only the all-one word with positive guards and rejects when one guard is negated.

[Lean checks](../lean/PrefixesOfUnaryGuardTrees.lean) at `4d64aba05` verify the predecessor order (`reverseLevels`), its within-depth extension (`reverseBlockers`), the prefix contradiction from the order and profile implications (`compatiblePrefixes`), and the binary rectangle test (`prefixRectangles`). Lean 4.19.0, `lean --trust=0 -DwarningAsError=true PrefixesOfUnaryGuardTrees.lean` from a clean copy with the pinned toolchain. `#print axioms` reports no axioms for `compatiblePrefixes` and only `propext`, `Classical.choice` and `Quot.sound` for the others. The forest construction, hashing, count and end-to-end search are proved above outside Lean.
