# How many quadratic terms must cover the wrong words?

December 17, 2026. BIAS, family 947, r1880. The [counting energy test](approximating-the-real-pair-with-quadratic-signs.md#from-the-walsh-equations-to-an-address-score) would produce a signed score or verified words if a suitable menu could be found. Its coefficient bound left an immediate possibility. A linear solve can use numbers of exponential magnitude with polynomial bit lengths. Here is the price of allowing that cancellation **within each clause**, even with compact restrictions to affine spaces.

Use the same old length $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$, $c=1$. Write $`V_i`$ for a clause violation and $`f=1-\sum_i G_i`$ where $`G_i=V_i h_i`$. Count one term for

```math
               a\,{\bf1}_E(y)(-1)^{q(y)}
```

with $a$ real, $E$ any binary affine flat and $q$ any binary polynomial of degree at most two. Multiplying by $`V_i`$ costs no additional terms. Allow arbitrary cancellations. The energy is the sum of squares on the **whole** cube.

On the adverse old formulas and genuine signed prints constructed below, if the energy of $f$ is polynomial, there are $`\Omega(n)`$ distinct clauses $i$ for which at least one of the following holds, with a fixed small $`b\gt0`$.

* $`\|G_i\|_\infty\ge 2^{bn}`$.
* The number of terms in $`G_i`$ is at least $`b n^2/\log_2 n`$.

Thus even completely unrestricted coefficients **inside** uniformly bounded parts need $`\Omega(n^3/\log n)`$ terms in total. This applies also to the two ordered copies with complete inequality gates. The same alternative holds in the two signed-gain tests at the end. The counts concern the sum of the separate representations. They do not charge a general circuit once per use or require an algorithm to supply such representations. A direct comparison of the two real solutions is still possible on the examples with no extra payload.

## A prior comparison and the norm that is needed

[Sinha and Lovitz, Theorem 1.2 and Corollary 1.4](https://arxiv.org/pdf/2610.06819#page=3) already price a menu of **unrestricted-domain signs**. Here unrestricted domain means $E$ is the entire cube. Expand each three-bit violation in at most eight characters and include the constant. The diagonal operator with entries $f$ on $d$ bits then has a decomposition into at most $`s=1+8\sum_i s_i`$ Clifford unitaries if $`s_i`$ signs are used for $`h_i`$. An arbitrary binary quadratic phase is diagonal Clifford, as a product of single-bit signs and controlled signs. The maximum entry of $f$ is at least one in absolute value because of a satisfying word. The squared coefficient norm in their theorem is therefore at least one, by the triangle inequality for operator norm. It gives

```math
  1\le 2^{O(\sqrt{s\log(s+1)})}2^{-d}\sum_y f(y)^2 .
```

This needs $`\Omega(d^2/\log d)`$ terms for polynomial energy, even if different clauses cancel by arbitrarily large amounts. Expanding an affine restriction of large codimension can cost exponentially many signs. In particular a single compact term describes a point. I use a different norm comparison, together with the requirement that each part be supported on its own violation.

## A supremum bound independent of affine codimension

Write $`A_2(v)`$ for the least absolute coefficient sum using full quadratic signs. On $d$ bits let $v$ be a sum of at most $s$ compact terms. For $`s\ge2`$,

```math
 \log_2\frac{A_2(v)}{\|v\|_\infty}
 \le O\left(\sqrt{s\log(s+1)}
         +(d s\log(s+1))^{1/3}\right)\qquad (v\ne0).
```

I use the code merging and the block projections of [Sinha and Lovitz, Lemmas 3.2–3.4](https://arxiv.org/pdf/2610.06819#page=11). The change is in the nearly orthogonal case. Iterate the sum of the projections in a residual calculation, paying different costs for its Euclidean and supremum norms. This allows even a one-point term to have cost one.

Here are details over the reals. A signed Pauli acts by translation and multiplication by a signed binary character. A code is a common fixed space of a group of commuting signed Pauli involutions without minus identity. Its projector is their average and is contractive in supremum norm. Such a group of order $`2^j`$ gives dimension $`2^{d-j}`$ by taking the trace. A code has an orthonormal basis of normalized compact terms. Indeed its diagonal subgroup restricts support to an affine flat. On it the translations act in orbits, each an affine flat. On each orbit a value at one representative prescribes all the other signs consistently because the stabilizer of that point is the diagonal subgroup. Apply generators for a basis of translations in order, each raised to a binary coordinate of the target. The accumulated sign has quadratic exponent since each step adds the product of the step bit with an affine function of previous bits. Extend those coordinates affinely off the orbit. Conversely each nonzero compact term spans a one-dimensional code, using its support equations and the translations within its flat corrected by the sign derivatives.

For any unit vector $u$ in this basis, $`A_2(u)\le\|u\|_\infty`$ by the character expansion of an affine flat, and $`\|u\|_\infty\|u\|_1=1`$ by constant absolute value on its support. Thus for a code projector $P$ of rank at most $D$,

```math
                  A_2(Pv)\le D\|v\|_\infty . \qquad (1)
```

Also $`(I-g)/2`$ for a group element $g$ is contractive in supremum norm and takes any compact term to zero or a compact term. If $g$ commutes with its one-dimensional code group then it acts on that line by a sign. Otherwise keep the index-two subgroup commuting with $g$ and adjoin $`{-g}`$, giving a one-dimensional code for the projected vector.

Fix integers $`2\le r\le s`$ and $`l\ge1`$. Start with one code per term. Merge two clusters of projector overlap $`\|P_iP_j\|_{\rm op}\gt\eta=2^{-l}/s`$ by keeping the common signed group. Its code dimension is at most the product of the two dimensions divided by $`\eta^2`$. Indeed, opposite signed group elements would force orthogonal codes. In their absence the trace of the projector product is the product of the dimensions divided by the common code dimension, and dominates squared overlap. Stop upon reaching $r$ terms in a cluster. All code dimensions up to then are bounded by $`D=(1/\eta)^{4r}`$, since each merge tree on $u$ leaves has $`u-1`$ internal nodes and the first large cluster has fewer than $`2r`$ leaves.

If no large cluster occurs, put $`P=\sum_i P_i`$ on the final codes. The synthesis operator $T$ adds vectors from their orthogonal direct sum into the ambient space. Its Gram operator $`T^*T`$ differs from identity in operator norm by at most $`s\eta`$ by the off-diagonal bounds. Therefore on their sum, which contains $v$, $`P=TT^*`$ has all eigenvalues in $`[1-2^{-l},1+2^{-l}]`$. For $`J=\lceil d/l\rceil`$ use

```math
         v=\sum_{j=0}^{J-1}P(I-P)^j v+(I-P)^J v .
```

The last term has counting Euclidean norm at most $`2^{-lJ}2^{d/2}\|v\|_\infty`$. Its linear Fourier mass is at most this Euclidean norm by Parseval and Cauchy–Schwarz. For every earlier term pay at most $`sD(s+1)^j\|v\|_\infty`$ by (1) and supremum contraction of each separate projector. This gives factor $`1+D(s+1)^J`$ in front of $`\|v\|_\infty`$.

Otherwise a code projector $P$ fixes at least $r$ terms. For uniform $g$ in its group write

```math
                 v=Pv+2\,\mathbb E_g[(I-g)v/2] .
```

By (1) the first term costs at most $`D\|v\|_\infty`$. Each projected vector in brackets has at least $r$ fewer terms and supremum norm at most that of $v$. Iterate with unchanged parameters, including the no-large-cluster bound for every smaller list. The log of the total factor is

```math
             O\left(s/r+r(l+\log s)+(1+d/l)\log(s+1)\right).
```

Take $`l=\lceil\max(\log_2(s+1),(d\log_2(s+1))^{2/3}s^{-1/3})\rceil`$ and $`r=\lceil\sqrt{s/l}\rceil`$ when $`l\lt s`$. If $`l\ge s`$ use the single-term projection recurrence instead. Remove just the first ray at every step, giving factor at most $`2^s-1`$, which suffices in that range. The case of one term follows from the affine expansion. This proves the bound.

## Leaving a linear number of contributions uncharged

Use the construction and constants of [the dense quadratic test](approximating-the-real-pair-with-quadratic-signs.md#the-lifted-old-formula). I spell out the additional quantifier. For any chosen set of at most $`a_0n`$ exceptional clauses, for a sufficiently small constant $`a_0\gt0`$, one can take its signed functional $L$ **zero on every function supported on a violation of any of those clauses**. The choice of clauses can follow the public print and the proposed proof.

Indeed after substitution each exceptional clause is automatic or tests a single logical clause. This choice is independent of the address. Collect the at most $`3a_0 n`$ logical bits of those clauses. Take one supported pattern of these bits from their joint local law and fix them. On the other logical bits prescribe the original small means conditional on that pattern. In the truncation defining $`L_0`$, set the heavy masks on the other bits to zero, substituting the fixed bits **before** truncation. This gives exact support on the exceptional clauses for every function, even outside the small logical domains. All small means still have magnitude at most one.

The sizes fit by taking $`a_0`$ small compared with $`\delta N/n`$ there. To verify joint positivity on the small functions, multiply every function on the list by the same indicator of the fixed pattern and divide the Gram matrix by its positive probability. The enlarged supports fit under the simultaneous positivity bound. No lower bound on that probability is needed for the signed norm estimates. The logical support bound, the uniform estimate $U$ and the unconditional costs of exceptional substitution events are unchanged.

There is a dependence issue for the cut estimate. We must choose one late print working even if the exceptional clauses were chosen from it. At a fixed correction support every early bit is a constant depending on the proposed parameter plus an affine mask whose linear part is independent of that parameter. This follows from the fixed raw measurement answers and the same linear pivot solution on the fillers. At a fixed substitution, when the support test passes, the joint distribution on these bits is a mixture of constant binary shifts of the prescribed early data **with the same mixing weights at every parameter**. To see it, delete the parameter constants. Average the same private coins and use the same conditional local law on the union of supports of the surviving masks. This union fits by the test. The fixed logical pattern is chosen once per substitution.

In the [simultaneous cut estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate) include every constant shift of those early bits for each support, at most $`2^{2h}`$ choices. Preserve equality of the common old readings between the copies. The conditional correction is still bounded and has sign one when none of the visible positions changes. This extra constant factor in the union preserves the high-probability estimate. Convex combinations then work even if the mixing weights depend on the late data. Thus a single genuine print works for all exceptional sets. This argument also allows choosing the pattern after seeing the substitution, before taking the address mixture.

## Applying the bound at the physical dimension

For any fixed proposed address collapse the occurrence copies, gate values and pivots to the last raw layer and the free fillers as in the dense quadratic test. This is an affine pullback on the whole raw cube of dimension $`d\le C n`$, including for inequality on the two words. It precedes the random substitution. Each compact term stays compact or becomes zero. The supremum of a part does not increase. For the old formula do the same collapse without choosing an address.

If a nonexceptional part $`G_i`$ is below both thresholds, its pullback has quadratic coefficient mass at most $`2^{\tau n}`$, where $`\tau`$ can be made arbitrarily small by decreasing $b$. Indeed the log bound divided by $n$ is $`O(\sqrt b+b^{1/3})+b`$ with fixed construction constants. Multiply the part by the same pulled-back violation, which does not change it. The [violation estimate](approximating-the-real-pair-with-quadratic-signs.md#testing-a-violation) holds for every quadratic on the raw cube conditionally at this address, with the same exponential bound as on printed signs. Hence $`|L(G_i)|\le e^{-\Omega(n)}`$ for sufficiently small fixed $b$. Here the quadratic expansion may depend on the address. It is chosen before the random layer substitutions. Exceptional parts contribute zero regardless of their size.

If at most $`a_0n`$ clauses met either threshold, declare all such clauses exceptional. The number of actual clauses is polynomial and $`L(1)=1`$. This forces $`|L(f)|\ge1-o(1)`$, contradicting the exponential counting-norm bound on $L$ for polynomial energy. This proves the stated price. It allows a different heavy set for every attempted representation on the same signed input.

The identical calculation works in [the two proof tests](approximating-the-real-pair-with-quadratic-signs.md#bounds-for-the-implementation-and-the-proof-of-a-gain), substituting $`\sum_i G_i`$ for the violation sum. On the ordered pairs take an additional advantage $`\eta`$ above $`1/2+C_h\sqrt{k}/m`$, and on the old cube take an averaged signed gain or squared gain at least $`\eta`$. If $`\eta`$ is inverse polynomial, the residual has subexponential counting norm and the sum of the squared quadratic coefficient masses of the functions being squared is $`o(\eta n^2/\log^2 n)`$, the same alternatives are necessary for a proof of the displayed form. Use the same localized positive matrices with the conditioned small laws. This is a lower bound on that justification even when a proposed sampler happens to work.

In particular, on the old cube an exact nonnegative partition of the nonsolutions by their violated clauses has $`0\le G_i\le1`$ and leaves just the real word. The price applies regardless of the signs and size of the coefficients **inside** its parts. The remaining escape in the menu test is a sufficiently large list or large opposite contributions from different violated clauses. These results do not block solving and verifying an input directly, nor do they give a method for finding a successful menu.
