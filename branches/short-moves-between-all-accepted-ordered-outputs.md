# Short moves between all accepted ordered outputs

A polynomial-size ordered binary system with one affine guard per bit and logarithmically many final affine tests cannot expose the whole cubic graph by an affine decoder. It still cannot cover a constant fraction of the graph with even a constant multiple of that many additional distinct outputs. Private witnesses, arbitrary sharing of earlier effects and an unknown affine change of coordinates are allowed. The same conclusion holds with logarithmically many additional quadratic tests and logarithmically many AND gates in the decoder.

The obstacle concerns a **single representation carrying the output relation**. A decision reduction can inspect an instance, change the representation for different pins, or return just one valid witness. The example itself has an immediate solution. No decision lower bound follows.

## The first prefix that works

Use $m$ binary flags in a supplied order for the construction. The lower bound needs only existence of such an order. A flag can take zero or its given affine permission bit on strictly later flags. More generally the two permitted values may be affine expressions. Subtract the first expression from the current flag at every position. This is an invertible triangular affine map, and after substitution the permissions have the stated form. Affine decoding and upper bounds on Boolean degree are preserved.

Let the final Boolean test $F$ have multilinear degree at most $d$. An AND of affine indicators costs at most one degree per indicator, and a quadratic indicator costs at most two. A solution must obey the guards and have $`F=1`$. The decoder is initially affine.

At a cut after the first $i$ flags, fix the later suffix $y$. As in [ordered selector interpolation](one-affine-guard-per-bit-with-logarithmically-many-readouts.md), use control bits $z$ for the prefix. Descending through that prefix, set each flag to its permission bit times the corresponding control. Write $`x(z,y)`$ for the resulting prefix. Every legal prefix occurs. With $z$ fixed, the entire substitution is affine in $y$. Consequently

```math
 f_z(y)=F(x(z,y),y),\qquad
 \dim\mathop{\mathrm{span}}\nolimits\{f_z\}
 \le B_i=\min\left(2^i,\sum_{j=0}^{d}\binom{m-i}{j}\right).
```

Binomial coefficients beyond the available variables are zero. We have not multiplied by an indicator for suffix legality. Legality of a fixed suffix is independent of the prefix.

Order the controls by increasing Hamming weight, breaking ties by their unsigned value, with flag zero least significant. At each boundary with a successful control take the first. Two observations matter.

1. Its actual prefix **equals that control**. The actual ones are a subset of the control ones. Using the actual prefix as the control reproduces the same prefix by descending induction, so strict containment would violate minimality.
2. The distinct first controls have independent response rows. For each, use a boundary witnessing its priority. Earlier rows vanish there and that row is one. This triangular comparison allows arbitrary successes by later rows. There are at most $`B_i`$ such controls at the entire cut.

The [fixed-predicate computation](../experiments/first_ordered_prefix_under_a_boolean_test.py) keeps the first linearly independent subsequence, retaining original rows. Start with $F$. For the next flag extend a row by substituting either zero or the affine guard. Both substitutions are linear on the space of functions. Appending the same control bit preserves priority, so every discarded row still has each extension spanned by earlier extensions. Eliminate among extensions of retained rows only. This gives the first prefix at **every** boundary, by evaluating the list in order. For an explicit multilinear polynomial the work is polynomial in the input length and the number of multilinear monomials of degree at most $d$ on $m$ flags. For a supplied degree promise the polynomial can also be recovered by Boolean interpolation on that many small-support points. The proof of the bound does not depend on performing this recovery.

For $k$ affine readouts, [a second computation](../experiments/first_control_lists_for_ordered_affine_outputs.py) works simultaneously for **all** choices of the guard constants and readout targets. Use the $i$ earlier constants and the $k$ target bits as independent boundary variables, keeping the linear parts fixed. With a control fixed, the response is the product of $k$ affine indicators. The dimension bound becomes

```math
 \min\left(2^i,\sum_{j=0}^k\binom{i+k}{j}\right).
```

When appending a control one, toggle the earlier constants and the target by the new guard constant times the incoming column. Appending zero leaves them as they are. These are affine substitutions, so the same priority argument applies. This universal version need not give the smaller fixed-input bound.

## Connecting the image

Start at any accepted word. Sweep from the shortest prefix to the whole word, replacing each prefix by the first successful prefix for its current suffix. All later flags stay unchanged. At every step the new word is accepted. Every walk ends at the same word. This proves connectivity even in the presence of arbitrarily many private witnesses.

Between cuts $`i-1`$ and $i$, the old prefix on $i$ flags consists of one of the previous first controls followed by a bit. The new prefix is one of the current first controls. All other bits cancel in the difference. Applying the linear part of the decoder, the distinct output values are therefore connected by edges using at most

```math
 M=2\sum_{i=1}^m B_{i-1}B_i
 \le 2m(m+1)^{2d}
```

distinct nonzero differences. Here a difference means binary XOR. The crude last bound encodes subsets of size at most $d$ by padded tuples of length $d$. Remove zero moves and merge repeated output vertices. This proof uses none of the guard coordinates in the public output. Invertible affine mixing of private flags before decoding has no effect.

The lists themselves can grow with a power of the number of readouts. Take $k$ groups, each with one anchor and $s$ other flags. Require odd parity in every group. Put the anchors first, then the other flags, then one common switch, then independent suffix bits. Each anchor requires the switch and each other flag requires its own suffix bit. Start at the accepted word with all anchors on, switch on and exactly one suffix bit set per group. Up through the cut before the switch the first prefix uses the anchors. Once the switch can change, the least weight uses the other available flag in each group, saving the switch. This one cut exhibits $`s^k`$ differences on the raw words. It is a cost for this sweep. The raw image in this control need not be Sidon.

## What a bounded number of directions can cover

Write the distinct output set as a disjoint union of $t$ valid points and $e$ spurious points. Suppose $`t\ge1`$ and the valid points are Sidon, meaning a nonzero difference identifies at most one unordered pair of valid points. Missing valid points do not spoil this property. Use any connected graph on these outputs with at most $M$ nonzero edge differences.

With no errors, a spanning tree already gives $`t\le M+1`$. Two bounds handle errors.

**Few errors.** Root a spanning tree at a valid point. At most $M$ valid children have a valid parent. For a spurious parent $v$, let $`c_v`$ count its valid children. A pair of these children determines an unordered pair of distinct edge labels. This assignment is injective across the whole tree. Equal label pairs would give the same XOR, hence the same pair of valid children, and a child has only one parent. Thus

```math
 \sum_v \binom{c_v}{2}\le\binom M2,\qquad
 t\le 1+M+e+\sqrt{e M(M-1)} .
```

For the second inequality charge one child to each spurious parent, and apply Cauchy–Schwarz to the remaining counts, whose squares are at most $`c_v(c_v-1)`$.

**A constant fraction of valid points.** Traverse the spanning tree in both directions starting at a valid root. Record valid points once, on their first visits. The segments between consecutive recorded visits have total length at most $`2(t+e-1)`$, and their $`t-1`$ endpoint differences are all distinct. A segment of length at most $L$ produces the XOR of at most $L$ distinct labels after even repetitions cancel. Therefore for every positive integer $L$,

```math
 (L-1)(t-1)\le
 2e+(L+1)\sum_{j=1}^{L}\binom Mj .
```

Indeed every segment beyond the short ones costs at least $`L+1`$. If $`e\le Ct`$ for fixed $C$, choose an integer $`L\gt 2C+1`$. Then $`t=O_C((1+M)^L)`$, also when the spurious outputs outnumber the valid ones.

There is a real limitation to an argument using only these directions. For any set of $t$ points on $`2b`$ bits, order them arbitrarily and connect consecutive points by changing blocks of $`\lfloor\log_2 b\rfloor`$ bits one block at a time, for $`b\ge2`$. This uses polynomially many possible differences in $b$ and at most $`O(tb/\log b)`$ extra points. For $`t=2^b`$ Sidon points this order of error is necessary for any polynomially bounded $M$. In the last inequality take $`L=\lfloor\alpha b/\log_2 b\rfloor`$ with $`\alpha`$ sufficiently small for the polynomial bound. The binomial sum is then at most $`2^{b/2}`$ for large $b$, giving $`e=\Omega(tb/\log b)`$. The path example alone does not give a small ordered encoding.

## Private gates and the whole SAT relation

Allow a decoder using affine gates and $g$ binary ANDs, with a final acceptance filter in the same circuit if desired. Fix one input of each AND in topological order. On each branch that input is affine after earlier substitutions, and the AND becomes zero or the other input. Enforcing this costs at most $g$ extra degree in the final predicate, plus one for an affine filter. More generally take any cover by $R$ affine pieces with membership in each branch tested on the entire word by polynomials of degree at most $h$. Apply the preceding argument at degree $`d+h`$ within each piece. Connect nonempty images to one another by at most $`R-1`$ bridges, irrespective of overlap. A common upper bound for the number of moves is

```math
 R\bigl(1+2m(m+1)^{2(d+h)}\bigr)-1 .
```

For the decoder take $`R\le 2^g`$ and $`h\le g+1`$. The same accounting applies to conditioning the [double-guard directions](shared-directions-in-the-tails-of-ordered-flags.md) on all values of a basis, charging the dimension once in the exponent of the branch count and once in degree. Within a piece the simplified one-guard rules need only be equivalent on the branch, since the branch indicator remains in the final test.

Take the [cubic graph](sidon-interfaces.md#si-sum-a-lower-bound-with-a-distributed-output-decoder)

```math
 S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}.
```

Its Sidon property is elementary. For a nonzero difference $`(u,v)`$ of graph points, $`u\ne0`$ and $`v=ux^2+u^2x+u^3`$ has at most two preimages, paired by adding $u$. See also [Nagy on binary Sidon sets](https://arxiv.org/abs/2212.05887). A field representation may be included in the input. Squaring is linear in binary coordinates, multiplication bilinear. Compute all cross-bit products and use XOR gates to form the output. Enforce each gate by a constant number of clauses of width at most three and equate the displayed output to those gate results. This gives a polynomial-size SAT relation with unique private completion on the graph. It has the trivial solution zero. Allow the ordered representation to have different private witnesses with arbitrary multiplicities.

For $m$ polynomial in $b$, retaining even $`2^{\Omega(b)}`$ points of this graph and adding at most a constant multiple of that number of false outputs forces

```math
 (d+g+1)\log_2(m+2)=\Omega(b) .
```

Thus logarithmically many tests of bounded degree and logarithmically many decoder ANDs cannot suffice. In particular this applies when the ordered basis exists but has not been supplied. A fully nonlinear decoder can simply cube the free input. The bound concerns counts of **distinct** outputs. For example, let four one-hot labels include just one valid label. Five free optional bits each requiring the valid label give 32 valid lifts among 35 words. Requiring one wrong label instead gives one valid lift among 35 words, with the same output set.

## The earlier additive support circuits

The [binary union and sumset model](sidon-interfaces.md#si-diff-bounded-differential-multiplicity-and-imperfect-output-sets) admits the same walk estimate. With empty or singleton leaves, add a single bridging difference at each union of two nonempty sets. A sumset requires no new difference, since one can change the first and second summands in succession along previous paths. Thus a circuit of $N$ gates needs at most $N$ directions, even with repeated subexpressions. This reasoning differs from a unique-translation charge on each large gate. For classical nonnegative-vector circuits see [Jukna on Minkowski complexity](https://web.vu.lt/mif/s.jukna/boolean/minkowski.html).

Consequently the [three-row table representation](existential-encodings.md#ex-tree-deterministic-exact-counting-on-the-entire-low-deficiency-three-row-table-model) of bit length $s$ and deficiency $`\Delta`$ has at most $`4^{\Delta+1}\mathop{\mathrm{poly}}\nolimits(s)`$ possible moves under distributed additive decoding. At polynomial length and any fixed ratio of spurious to valid outputs it needs $`\Delta=\Omega(b)`$ to retain $`2^{\Omega(b)}`$ cubic graph points. For $`t=\Omega(2^b)`$ and $`e\le 2^{\epsilon b}`$ with fixed $`0\le\epsilon\lt1`$, the first error bound gives

```math
 \Delta\ge (1-\epsilon/2)b/2-O(\log(s+2)).
```

This improves the earlier absolute-error estimate for this interface. The ordered-guard argument did not presume a monotone support circuit. Binary selector interpolation itself has cancellations.

## Verification

* [Response lists](../experiments/first_control_lists_for_ordered_affine_outputs.py) and [walk checks](../experiments/check_ordered_supports_and_cubic_output_walks.py) compared 50,176 boundary answers and 98,496 whole walks with exhaustive order-priority search. The 28-flag example had rank 216 at the switch cut and 64 different moves there. A repeated affine image with 236 physical words had 16 correct and 24 spurious outputs. The block paths on eight input bits used 32 differences and 477 extra points.
* [Fixed test substitution](../experiments/first_ordered_prefix_under_a_boolean_test.py) and the [literal relation test](../experiments/check_the_whole_cubic_satisfying_output_relation.py) verified 48,600 suffix queries on 168 instances and 857 walks. The eight-bit graph used 165 variables and 612 clauses. Enumerating all 65,536 visible assignments and evaluating the uniquely forced private gates gave 256 solutions. Fixing the first seven input bits made the decoder affine on 128 pieces. The additive control covered 3,000 circuit gates. The original `sidon_interfaces.py` and `readout_frontier.py` suites passed in the same archive.
* [Lean](../lean/FirstOrderedControls.lean) checks priority independence and the dimension inequality, extending the [orthogonal comparison](../lean/OddSelectorLeaves.lean) to a strict triangular zero pattern. Lean 4.19 with Mathlib `c44e0c8e` at trust zero reported `propext`, `Classical.choice` and `Quot.sound`. The path, degree and counting arguments above remain separate.
