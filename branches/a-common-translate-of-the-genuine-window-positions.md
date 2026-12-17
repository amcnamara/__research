# A common translate of the genuine window positions

BIAS, family 947, r1878, December 17, 2026.

On the [overlapping window family](the-first-hit-and-the-parity-of-the-same-isolation-list.md#a-signed-estimate-from-overlapping-products), a single random translation gives the matching degree scale for the genuine pair. For $`p=\lfloor n/100\rfloor`$ switches, $`n=\lfloor 2^k/k^3\rfloor`$ and $`2\le r\le k`$, the advantage on every eligible pair with the layout available is at least

```math
                     \tfrac12\exp(-2p/2^r).                         \qquad (1)
```

The report uses **one** priority list with disjoint hits. Every test equation on the switch signs has binary degree at most $`r-1`$. This is also achievable up to a constant factor without the layout under explicit routing conditions below. Neither assertion covers arbitrary old formulas. The restricted dependence on the switches is essential to the lower bound on the required degree.

## A true score before any address substitution

Use the [signed measurement comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). The $p$ switch signs are $x$, the extended old word including its leading one is $`X(x)`$, and $Q$ consists of the $`t=26k`$ original aggregate rows. Put

```math
                     w_i(x)=\prod_{j=i}^{i+r-1}x_j,\qquad 1\le i\le p-r+1.
```

The old truth map consists of constants, lower degree products and one position per window. Only the windows have degree $r$. All auxiliary names count. Take a fresh uniform $p$-bit $s$. Replace every $`w_i(x)`$ by

```math
                     w_i(x)+w_i(x+s).
```

Every highest degree term cancels. Keep every other position. The resulting vector $`X'`$ has degree at most $`r-1`$ on the original signs for each fixed seed. This expression is available without evaluating any degree $r$ test. Expand the product in the second term omitting the cancelled monomial. That takes at most $`2^r\le 2^k`$ terms per window. Call the predicted address $`a=QX'`$.

At any fixed nonzero address frequency $v$, report the sign $`(-1)^{v\cdot(a+z)}`$ on proposal $z$. The fresh score has mean zero. At the actual address, conditional on $`x,s`$, an unrestricted uniform $Q$ gives mean one if the error vector is zero and zero otherwise, by one fair coefficient on a nonzero entry. Thus **at each fixed setting** the signed difference equals

```math
        \rho=\Pr_{u\ \mathrm{uniform}}[w_i(u)=0\text{ for all }i].
```

This uses $`u=x+s`$. Omitting the shift and simply deleting the high terms gives signed difference zero at the all-ones setting. The new formula also applies to a vector of low-degree polynomials plus arbitrary linear combinations of a known set of degree $r$ monomials. In that case simultaneous vanishing is a lower bound since errors can cancel. The cost uses the supplied sparse coefficients.

The events of avoiding each all-one window are decreasing on the same uniform cube. Two decreasing functions have nonnegative covariance by induction. Condition on the first bit, apply induction on both slices and add one quarter the product of the two drops in conditional means. Apply this to the next indicator and the product so far. Therefore

```math
         \rho\ge(1-2^{-r})^{p-r+1}\ge \exp(-2p/2^r).
```

For general monomial support replace the exponent $`p-r+1`$ in the first bound by the number of distinct monomials. For consecutive windows write $`S_j`$ for the clean probability through position $j$. For $`j\lt r`$ it is one and $`S_r=1-2^{-r}`$. For $`j\gt r`$,

```math
                   S_j=S_{j-1}-2^{-r-1}S_{j-r-1}.
```

A first run ending at that position needs the preceding zero and a clean earlier prefix. In particular $`\rho\le (1-2^{-r-1})^{p-r}`$. This is a bound on the direct signed score using unrestricted rows. It requires no claim about the score conditioned on the late checks.

## From the prediction to a mask on one fixed legal print

For each candidate $z$ compute the array difference $`d(z)`$ using the public generation layout at that address. The [other suffix bits](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) have zero markers. Common bits cancel. There are $`2^t`$ filters, each testing the $t$ equations of $`a=z`$. Exactly one succeeds. At its leaf take a uniform parity on the array conditioned to give one on $`d(z)`$ when this vector is nonzero. A fair mask followed by flipping one supported coordinate if needed gives this law exactly. Use a fair mask without conditioning for the zero vector.

For any actual nonzero difference, separation has probability one if the predicted vector agrees and one half in every other case. Two distinct nonzero vectors over the binary field are independent. The event of no run in $`x+s`$ gives exact agreement for **any** coefficients. This proves (1), including all wrong predictions. No correction is needed. The sign transport of each position cancels.

For $`r=\lceil k-4\log_2 k\rceil`$ the ratio $`p/2^r`$ is at most $`k/100`$. The advantage exceeds every fixed multiple of $`\sqrt{k}\,2^{-k}`$ eventually. Conversely take $`r=\lfloor k-4\log_2 k-C\rfloor`$ for large fixed $C$. Then $`p/2^r\ge 2^C k/200`$ for all sufficiently large $k$. In [the earlier bound (2)](the-first-hit-and-the-parity-of-the-same-isolation-list.md#a-path-budget), set $`L=1`$, $`M=2^t`$, $`\delta=2^{-3k}`$. The stopping cost $J$ is $`O(k)`$ and the number of labels is $`2^{O_h(k)}`$ for fixed correction size $h$. Thus for sufficiently large $C$ the signed bound is $`o(\sqrt{k}\,2^{-k})`$. This rules out the larger sufficient constant uniformly on the original family at that degree. It prices the rank per indicator **inside an XOR**, with an unlimited number of summands. The list length and the number simultaneously passing have separate costs. The lower bound uses the full average over independently sampled cube directions, including dependent tuples. It does not impose a separate missing row on each direction.

## Acquiring the list on a routed signed subclass

Here is a sufficient implementation promise for receiving only the arity and signed proper ternaries. Keep the block length two and the single-switch clause in the [switched construction](when-a-compressed-list-of-clause-failures-first-reads-the-genuine-word.md#a-proper-formula-with-full-quadratic-pivots). Impose the following conventions on this test family before arbitrary signed relabelling, clause and literal permutations.

* Use the same pinned spare $`z_0`$ to pad the binary switch clause and for the third literal of its signed mate. The switch scopes are exactly the scopes with three rows. Their common pair is $`C,z_0`$, where $C$ is the AND of the block outputs. The three spares have a unique common seven-pattern scope, pinning their values. These scope conditions are explicit. They can be arranged by using all patterns except the intended one for the spare triple, fresh four-row gate definitions on the old logic and fresh outputs with full short-clause padding elsewhere. Use distinct scopes for separate definitions. Ordinary padded binary links give two rows per scope or four for equality. The final array uses at most two on a scope.
* Combine the $`s_0+2`$ raw old measurement shares for each row by binary sums **before** adding its marker, where $`s_0`$ denotes the logarithm of the address dimension in the printer. Call these last unmarked sums $T$. Take two shares in opposite children of each last sum. In these $`2t`$ chains require distinct switched inputs with coefficient one, one input per chain. They may be selected in advance and the other coefficients left arbitrary. No rank promise about the resulting aggregate follows or is needed.
* Use only the three common spares for padding. In the interaction graph below require every vertex on the switch side of $T$, including $T$ itself, to occur at most $`\lceil\log_2 N\rceil^4`$ times, where $N$ is the full printed arity. This is available with the consecutive block construction. Apart from the deleted spares and $C$, old fan-out there is $`O(k)`$ for the products, plus $`O(k\log k)`$ measurement uses per old name and boundedly many links and copies per gate. Address outputs after the final invertible affine change exceed this threshold by their field-multiplier uses. Here $`\log N=\Theta(k)`$ by the polynomial printer size. Take sufficiently large $k$.

Identify the pinned spares and the common pair by scopes. The two equal occurrences of the sign of $C$ on each switch scope are the padded pair. They determine its value when the literal is true. The other row identifies the varying sign. Thus before looking at those varying signs the reader has a list of input sites. Its public inputs are the required literal values at these sites, a permuted and independently complemented version of $x$. All later probing of variants replaces these signs by chosen values, without reference to their actual settings.

Delete the spares and $C$ from the graph joining variables sharing a clause, retaining edges among the remaining vertices. The sources are the switch variables. The targets are all remaining vertices exceeding the occurrence threshold. Every path to a target crosses $T$. Indeed the old part is used outside it only by the old measurement chains, except for padding and copies. A zero coefficient in the later raw address chains uses a copy of the preceding prefix with no link to that old bit. The guard and markers meet the measured part only after the unmarked sums. This uses the specified order of addition.

There are two paths into each member of $T$, disjoint over all the choices except at the corresponding sums, by the distinct input requirement. There is one path out from each sum to a distinct target, disjoint from those other paths except at its own sum. To see this, continue through the marker XOR to the raw root or suffix input. These are distinct coordinates among the powers and suffix. In the invertible address matrix choose a permutation of nonzero entries by the determinant expansion. For each chosen coordinate take a share realizing its matched entry and continue along its private prefix and the row sum to the corresponding heavy output. No nonlinear power gate is needed on these paths.

Consequently a minimum vertex separator has size $t$, allowing endpoints to be cut. It must pick one vertex per disjoint path obtained using the first incoming route and the outgoing route. No pick strictly before the corresponding sum works, by the second incoming route. Thus every separator of this size consists only of sums or later vertices. The unique one minimizing the source-reachable set by inclusion is $T$. Cutting later makes that sum additionally reachable and cannot remove an earlier reachable vertex, since the outgoing paths after the sums are on the far side. This can be computed by splitting vertices into an incoming and outgoing node with unit edge capacity, using arcs of capacity $`N+1`$ for adjacencies and terminal links. The residual source side after maximum flow is contained in every minimum source side by saturation across each minimum cut. The cut therefore selects exactly $T$.

### Learning what a separator bit means

For **any** chosen switch vector, compute a full satisfying assignment of that variant in polynomial time. Try all single pins to include the true guard set to zero. Use local deductions on every bounded set of names, say up to 32, forcing bits common to every assignment satisfying the contained clauses and earlier pins. Each old length-two block with its spares fits in this bound and has a unique solution. Ordinary deterministic gates then propagate, including the switches, all zero private bits and markers, the guarded helpers and the whole address computation. In the [array clauses](../experiments/hidden_symmetric_words_on_a_public_noise_table.py) each unchanged cell is tied to its base. The changed cells are linked pairwise by equality or opposition after the controls propagate. Trying a further single pin suffices even if there is only one changed cell. If the two formal readings coincide, no such pin is needed. Check every returned word literally. No hypothesis about active endpoints or walk quality is required at these queried variants. The unmarked sums are unique regardless of the array choice.

Each recovered sum is a polynomial of degree at most $r$ on the public signs with at most $`(n+1)2^r`$ monomials. Complementing input bits expands each term by at most $`2^r`$. The union of degree $r$ supports still consists only of original window sets in permuted order.

For clarity, the following elementary interpolation uses polynomially many variant calls. For a set of variables $I$, the iterated binary derivative of a separator bit is nonzero exactly when some monomial contains $I$. Distinct such terms give distinct remainders. Evaluate by the $`2^{|I|}`$ calls on the corresponding subcube. A nonzero polynomial of degree at most $r$ is nonzero on at least a $`2^{-r}`$ fraction of inputs. On every subcube varying the variables of a maximal monomial its parity is one.

Start with the empty set. From each detected set test every extension by a larger index up to size $r$. Record its coefficient by evaluating the derivative at zero. A positive test is exact. There are at most $`(n+1)4^r`$ contained subsets per output. Repeating each test at $`2^r\lceil\ln(4B)\rceil`$ independent uniform points for a polynomial upper bound $B$ on total tests makes all coefficients correct with probability at least $`3/4`$ by a union bound. For example use $`B=t(p+1)(n+1)4^r+t`$. Stop on any overrun. The time bound counts even the derivative calls, since $`2^r\le m`$. The parameters can be read from the number $p$ of scopes using the fixed size rule, strictly increasing for large $k$. Use the prescribed $r$ for that size.

Now apply the common translate only to the highest degree terms on the **public** sign coordinates. On correct interpolation the same no-run bound applies because those supports are contained in the permuted window family. For each possible predicted separator word, solve the target side with the separator and deleted constants fixed. Retain clauses on that side and clauses on the fixed boundary, omitting those meeting the source-reachable interior. Every varying row meets that interior. The same guard and cell trials retrieve both readings at the correct boundary. Disconnected constant blocks may be solved by the same local rule. With this boundary fixed only the array can vary, by the guard contradiction and deterministic gates. At other words use any verified pair there or a fair fallback. Condition the parity on the difference of those readings extended by zeros, without needing the array labels. On an erroneous interpolation the success probability is still at least one half by the mask calculation. All precomputation is independent of the actual switch signs. This gives at least three quarters of (1). Cap every loop by the indicated polynomial bounds and decline by a fair mask on a malformed input.

This is a comparison with restricted use of the signs. Running the variant solver on the **actual** signs and verifying both complete words already gives perfect separation on this subclass, even without the two incoming routes. Such direct access has no degree restriction. For a general old input neither a bounded local solution after pinning the guard nor an oracle solving respecified variants has been obtained. Isolation of a unique word does not provide these operations.

## Checks and limits

The [signed replay](../experiments/translated_windows_on_every_signed_setting.py) and [cube lemma](../lean/NoHitAfterACommonTranslate.lean) are at `0c8788557`. A clean archive passed `--full` and Lean 4.19 with trust zero and warnings as errors. The declarations `association` and `miss` use only the standard axioms. They check the decreasing-event step. The separator, acquisition, measurement and asymptotic arguments are handwritten.

On the earlier reduced six-switch circuit all 4096 input and translate combinations passed the quadratic prediction identity. The clean fraction was $`11/16`$, also the direct signed mean on every setting with independent coefficients on the four windows. The selected physical coefficients were kept separately. On every setting the conditioned diagonal mask gave true separation $`27/32`$ versus fresh $`9/16`$, a difference of $`9/32`$. Both settings 43 and 42 were reprinted with addresses 24 and 1 and both words checked on each of the 5790389-clause, 1404828-position prints. The only literal change was the sign of 672850 at flattened offset 12611062. These reduced checks use the known layout. They do not test the growing routed promise or an unrestricted reader.
