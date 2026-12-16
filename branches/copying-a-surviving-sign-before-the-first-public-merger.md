# Copying a surviving sign before the first public merger

16 December 2026. Family 947, BIAS. The [reset reader](which-reset-first-distinguishes-the-two-public-words.md) used assignments of constants on the deleted positions. Giving it one **signed literal of a surviving position** per deleted position is enough to get past the following test. The [paired markers](when-every-certified-affine-projection-keeps-both-words.md) give a further obstacle to this larger class.

## How to check a replacement

After the single binary shortening pass, try a short list of signed pins. Take their unit closure. On the remaining positions take binary clauses newly exposed by the closure. Each pair $`(a,b),(-a,-b)`$ with at least one new member forces the corresponding literals to have opposite values. Use these relations to write every member of a connected component as a signed copy of one chosen representative. Reject conflicting signs. Propose deleting the constants and all nonrepresentatives. Require that **every** clause touching a deletion is true as a Boolean identity after the proposed replacements. Check this directly by testing for a true constant or opposite literals.

The overwrite preserves solutions and fixes those satisfying the pins. The projection to surviving positions is exact because the replacement supplies an extension of every residual solution. We can use several moves checked at once if their deleted domains are disjoint and all their representatives survive. Every clause touched by any move becomes a tautology after that move, hence also after simultaneous substitution. For two solutions, if one move changes one word it sends it to the other, so the difference is supported in that move alone. No other move in the batch can then change either word. The changed word must differ on a trigger pin from the word obtained by overwriting. If no move changes a word, all pin values are shared.

Thus on a sequence of such batches the first merger still contributes a nonzero slot difference once. All earlier trigger values agree, even though **deleted copies can already differ**. Apply the shared parity of trigger slots. On its all-zero draw use a fresh fair parity on all positions and otherwise add independent fair parity on the final survivors. This gives $`1/2+2^{-k-1}`$ at a merger with $k$ slots, exactly half if there was none. Equivalently, in the [ticket method](which-reset-first-distinguishes-the-two-public-words.md#giving-a-nonlinear-correction-the-right-weight) use as outside positions just the other triggers and the final survivors. The earlier result about greedy order for constant assignments is not needed and is not asserted for copies.

## A formula that requires the extra freedom

Use the [unequal private dimensions](why-an-affine-symmetry-can-fix-both-public-words.md) on an old formula with $m$ coordinates. For every non-old variable $v$ and every signed old literal $a$, add an output

```math
    y_{v,a}=v\lor a.
```

Use the ordinary three defining clauses, padding binary ones in both signs. At each $a$ also repeat on the corresponding outputs the private implications to the guard, including the implications from a free position to its pair of guards. For instance $`z\Rightarrow g_0\lor g_1`$ gives $`y_{z,a}\Rightarrow y_{g_0,a}\lor y_{g_1,a}`$. These uses of the outputs agree with the gate equations. The enlargement is polynomial. The old word extends by setting the private positions to zero and the added positions to their indicated old literals. This lift works on dummy inputs too, keeping each addressed bit a literal or constant. Thus the previous transfer of [corrected parity choice](two-public-words-with-a-local-correction-to-the-cut.md) still applies.

On the tested system all gate definitions survive binary shortening. Every nonempty constant autarky must be total. Indeed it extends to a solution and can assign an original private position only zero. Touching that position forces each incident old variable to be assigned, because the affected gate then copies its literal. More explicitly the ternary gate clause requires a true $a$ or a false output, and a false output requires a false $a$ by the other clause. Conversely, assigning an old position makes one of its two signed literals false. In those gates, the ternary clause then requires a false output since the corresponding private input cannot be true. This in turn requires assigning the private input zero. Assigning a gate output first touches its ternary clause or both binary clauses in the same way, forcing some input to be assigned. Once all inputs are assigned the definitions force all outputs.

A two-pin unit closure cannot assign everything on the tested print. At a solution meeting the pins there are six available groups. Each pin reads at most one group's private coordinates. Activate just one copy of a group missed by both, with formal private string $Y$, and keep the free bits zero. Calculate all outputs. The old literals are fixed, so every coordinate in this substitution is affine in $Y$. Every clause violation is zero or a violation of the private core. This remains true in the degree-three proof space after shortening, since summing the two padded violations gives the binary violation. A guard in the active copy is one on this substitution. A derivation of its real value zero would refute the private core at degree three, impossible by the checked cubic independence. Unit propagation uses only degree three, by substituting each forced value in a clause via multiples of its unit equation.

## Why the older injective test still fails

The original rank argument applies, with a check needed for **dropping the new outputs**. Use its hypotheses on dimensions, affine questions and certifying an injective affine map $T$. At a fixed real old word the added coordinates are affine functions of the private coordinates. The activation columns and free variation spaces therefore pull forward affinely to the larger cube, and satisfy the same rank estimates in the questions. For active substitutions the repeated implications cost zero. As before the image of each certified equation belongs to the private proof space.

The output OR equation is quadratic. To obtain it from the three certified clause violations, after summing over padding, use the binary combination

```math
    (1+a)v(1+y)+a(1+y)+(1+v)(1+a)y=y+v+a+va.
```

The first multiplication is allowed at degree three even after applying $T$, since the factors are affine before the products. Thus each output OR equation holds identically on the activation substitutions, by the absence of nonzero quadratic consequences of the core.

Let $e$ be any allowed free variation of one input group. Compare images with and without $e$ at each of the three nonzero simultaneous two-guard switches of the previous proof. The increment in an added output must agree with the derivative of OR on its two input values, with the increments of these inputs fixed by the linear part of $T$. That derivative is affine in the base input values. At fixed $Y$ the base values are affine in the two switches. Hence the same incremental identity holds at switch zero by adding the other three identities. Switch zero has the same base image for every group.

It follows that equal increments on the original coordinates, even from two different groups, give equal increments on **all** coordinates. In particular the original projection is injective on each free variation space and on the sum of any two of them, since in characteristic two cancellation there means equality of two increments. These are exactly the individual and combined rank bounds used by the [index comparison](why-an-affine-symmetry-can-fix-both-public-words.md#what-remains-after-the-questions). Its availability test still uses just the original output equations. Thus $T$ fixes each reached real word.

## Signed replay

The [program](../experiments/recognizing_clause_resets_that_copy_public_literals.py) starts with the 12-group print at zero affine questions. It checks all 256 derivatives on the switch square, both real words against every signed row and survival of the 81,144 added gate definitions after shortening. The input has 94,671 names, 532,842 proper rows and 352,542 shortened rows. It proposes the falsifying settings of signed pairs occurring at least 32 times among surviving triples, trying higher binary incidence first. Representatives are selected by total incidence. Both choices use only the clauses.

Of 84 proposals the batch uses 12. It resets 13,524 positions to constants and 81,144 to signed copies. The reader sees only the six remaining binary rows on three positions and takes one final pin. The trigger difference is zero through the batch and one at that pin. Of the original positions 81,147 already differ between the two solutions. The shared two-slot read gets five of eight paired tapes, including the fair fallback. No unrestricted choice guarantee or priority claim follows.

```sh
python3 -B experiments/recognizing_clause_resets_that_copy_public_literals.py
```
