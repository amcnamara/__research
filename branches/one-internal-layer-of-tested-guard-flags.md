# One internal layer of tested guard flags

In the [ordered matching problem](choosing-disjoint-terminal-pairs-on-unary-guard-trees.md) let an endpoint appear inside guards. Keep one literal or a constant per guard, globally disjoint products and $k$ lists whose XORs must all equal one.

**If every positive implication path contains at most two tested flags, deterministic full search still costs $`2^{O(k\log(k+2))}(n+1)^{O(1)}`$ on $n$ flags.** Bounding all directed guard paths by two tested flags implies this premise. Negative links need no depth bound here. The [hard positive chains](disjoint-quadratic-readouts-on-ordered-binary-flags.md) can use many internal positions on one path.

## The parity problem

A high endpoint has no other tested flag on its positive ancestor path. Every other endpoint is low and has exactly one high ancestor. Write $`a(v)`$ for that ancestor, or $v$ itself for a high endpoint. A high pair has two high endpoints. Every other pair is low. A word is feasible if each selected flag's positive path is included, no such path meets a disabled root and every blocker stays zero. As in the terminal search, discard edges with disabled endpoints but retain their original names and matching incidences.

Take one pair of low flags. Require the first endpoint of high pair $i$ for the left flag and the second endpoint of high pair $j$ for the right flag. Odd parity in the high row might seem to test equality. With two high pairs, in either off-diagonal case a spare high endpoint can complete a pair. Both wrong choices survive even if the second low guard is negated.

Conversely, pruning a witness to one pair per row can destroy parity. Take two low singleton rows on four endpoints. Each low flag requires its own high flag, in the same order. The high row pairs those four high flags consecutively and adds one independent high pair. The only solution has all ten flags on. Pruning to either already forced high pair activates exactly **two** high products. It misses the required correction.

## What the search guesses

Use the [compatible prefix construction](choosing-disjoint-terminal-pairs-on-unary-guard-trees.md#finding-prefixes-without-knowing-the-solution) as a subroutine. Its ordering and profile proof concerns arbitrary compatible positive paths. Terminal status was used only to score the final word. For $h$ roles with specified domains, it enumerates $`2^{O(h\log(h+2))}(n+1)^{O(1)}`$ restrictions. Any particular compatible choices occur in a restriction where the prefixes through them have no conflicts across roles. Every restriction keeps the same global order.

An edge name is its smaller original endpoint index. Color the names by the odd-multiplier family of the prefix construction, with parameter $`3k`$. Some coloring separates any specified set of at most $`3k`$ edges. Use the **row and color** together as a key. An endpoint tag consists of the key of its own edge and its side in that edge's written order. Guesses on a low edge use the two tags of its **high ancestors**.

For each row choose one of three actions.

* **Low.** Choose a low edge, guessing just its ordered pair of ancestor tags. The two inherited high flags will be kept even if the low edge is later unnecessary.
* **Spare.** Choose a high edge by key. At least one of its two tags must be absent from the set of all guessed low-row ancestor tags.
* **Rigid.** Mark each key of this row for which both tags occur among those same ancestor tags. Require an odd number of marked keys and one high edge of each marked key.

Give every requested edge two roles, one for each side. The domains contain the endpoints of all edges matching the guesses. Each vertex occurs in at most one domain. With $l$ low rows there are at most $`2l`$ inherited tags, at most $l$ rigid edge requests and at most $`k-l`$ spare requests. Thus $`h\le4k`$. Every menu per row is polynomial in $`k+1`$, even before the profile search. Empty lists reject and zero rows admit the zero word.

## The binary test

On each restriction use one inclusion variable per surviving endpoint. Within each low role, first remove any candidate $v$ with a marked ancestor key whose high flag $`a(v)`$ is absent from its corresponding rigid role. This deletion takes place **before** prefix closure. For candidates that remain with a marked ancestor key, include

```math
 A_v\ \Longrightarrow\ A_{a(v)}.
```

Require prefix closure in each role, forbid conflicts across roles and require at least one available edge per requested pair of prefixes as in the terminal procedure. An edge is available when both endpoints are included.

For a rigid key additionally require **at most one** available edge. For every two distinct candidate edges with left and right positions $`(x,y)`$ and $`(u,v)`$ in these two orders, forbid simultaneous inclusion at left position $`\max(x,u)`$ and right position $`\max(y,v)`$. Prefix closure makes this exactly the two-edge prohibition. All constraints are unary or binary. Solve by implication components.

### From prefixes to a literal word

Pick any available edge per request. Start with the high ancestors of the chosen low edges and both ends of each chosen rigid edge. Include their positive paths. These are subpaths of the chosen endpoint paths, so they are compatible. No other tested flags occur yet.

In a rigid row each marked key contributes exactly one product. Indeed any extra pair with both ends already forced by low choices has both tags represented, hence a marked key. Its two endpoints must be included in the corresponding rigid prefixes by the implications. This would be a second available edge. An endpoint activated by a rigid request belongs only to its own pair. These arguments permit even a coloring with collisions.

In each spare row, if its current high parity is even, activate the chosen spare pair by taking its paths. The missing tag ensures at least one endpoint was off. No other product changes, since the pair is disjoint and its high paths contain no other tested positions.

Finally activate the chosen low edge in each low row whose current parity is even. Its high flags are already active. Its new low endpoints belong only to that edge and introduce no other tested positions. This toggles precisely the required row. The final union lies within the jointly compatible chosen paths, with each retained flag's own positive path present. This proves soundness and gives the whole word.

### Why a successful restriction exists

Begin with any solution. For every row with an active low edge, take one such edge. Let $T$ be the set of inherited high endpoints. In every remaining row with even parity on $T$, choose an active high pair with an endpoint outside $T$. Such a pair exists because this row has odd parity in the original word and no active low edge. These are the first spare requests. Keep the paths of all chosen low and spare edges, so far compatible in the original word.

Greedily add a spare request in any remaining row whenever a high pair with an endpoint outside $T$ can be added compatibly with all kept paths. Here compatibility also checks its two ends against one another. Keep $T$ fixed. When this stops, every remaining row has an odd number of high pairs entirely in $T$, and no compatible high pair outside those. Use those rows as rigid, asking for the pairs entirely in $T$. Their paths are already present.

Choose colors separating the edges incident to $T$ and all spare requests. There are at most $`3k`$ such names. Hence the tags and parities give a legitimate guess. Choose a profile restriction in which the prefixes through the specified choices are compatible. Removing low candidates without an available ancestor name leaves every chosen endpoint. Moreover, in the positive-tree order, earlier low-role candidates have high ancestors no later than the chosen one's ancestor. Distinct high roots of these subtrees are incomparable and their subtrees are disjoint intervals in depth-first order. Consequently the retained prefixes meet every ancestor implication.

If a second edge of a rigid key were available, it would be compatible with all the kept actual paths. Indeed the low and spare roles are distinct from this rigid request, and both ends of the second edge are in compatible prefixes of distinct roles. At least one of its endpoints is outside $T$ by separation of the edges incident to $T$. This contradicts the stopping condition. Thus the rigid upper clauses also hold. The prefix construction and the polynomial binary test now give the stated cost.

## Checks

[Solver](../experiments/one_internal_layer_of_guarded_matching_pairs.py) and [direct word checks](../experiments/check_one_internal_layer_of_guarded_matching_pairs.py), `a79c05f50`. Both these tests and the earlier terminal suite passed in the signed archive.

* For five flags, four tested positions and at most two tested positions on any directed guard path, all 77,952 ordered comparisons agreed with exhaustive words, with 23,830 feasible. The mixed cases on seven through twelve flags gave 668 feasible and 652 infeasible.
* The two-label tables have counts $`(3,2,2,3)`$ with positive guards and $`(1,2,2,1)`$ after the second polarity is reversed. The ten-flag example requires word 1023 and rejects 255. Removing the spare makes the instance impossible. With a deliberately colliding color, erasing the ancestor implications leaves a false prefix solution.
* A 2,048-flag example has three mandatory high pairs. The first coloring merges two and fails. The second recovers all three and returns twelve active flags.

[Lean](../lean/OneTestedAncestor.lean), `f9dfc7b9c`, checks the implication from ancestor links and unique availability to the exact rigid products (`noExtraProduct`), uniqueness from saturation and separation (`saturated`), monotone ancestor lookup from disjoint intervals (`orderedParents`), and the two-edge rectangle (`twoProducts`). Lean 4.19.0, `lean --trust=0 -DwarningAsError=true OneTestedAncestor.lean` in a clean copy with the pinned toolchain. `#print axioms` reports no axioms for the first three and only `propext` for the last. The construction of the compatible prefixes and the global parity argument remain outside these declarations.
