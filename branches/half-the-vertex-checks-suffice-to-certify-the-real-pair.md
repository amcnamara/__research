# Half the vertex checks suffice to certify the real pair

December 17, 2026. BIAS, family 947, r1876. Working proof.

**The number of whole vertex checks that a term can inspect has a sharp threshold in the parallel-edge example.** Give a term all the selected inputs and all the printed intermediate parity results at the vertices it inspects. With fewer than half the vertices per term, even the positive factors can have this access and the exponential lower bound survives. With half the vertices, a law knowing the true pair can certify perfect separation with scalar terms. Either side of the identity can use this extra vertex. In particular there is a concrete obstruction to extending the rank argument to unrestricted use of the helpers.

## Costs on the printed table

Use the [genuine prints and test columns](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#printed-inputs-and-test-columns) of `18483b6c0`, increasing the constant slot count. Use the notation there, putting
```math
            H=\ell M,\qquad B=2^{128H^2},\qquad N=Hd,\qquad
            L=\ell d,\qquad t=p/2-1.
```
Thus $p$ is even, the number $h$ of address correction taps stays fixed, and $`N=\Theta_h(n)`$ in the number $n$ of old positions. The number of slots $B$ and vertices $p$ are constants as $n$ grows. A star consists of all edges incident to a vertex. Write $`X=Y_\sigma`$ for the selected slots and $`X_J`$ for their restriction to the union $`E(J)`$ of the stars in $J$. Work separately at each retained vector $u$, hence in particular for every surviving genuine measured answer.

Use the same separation identity on the column of true pairs and all active columns $`(Y,z)`$. Here $`P_\sigma`$ is the probability of separation on that column under the law for row $`\sigma`$. On active columns allow
```math
 P_\sigma-\beta_\sigma
   =\sum_{v,i} V_v(X) f_{\sigma vi}(X_{J_{\sigma vi}})\,g_{vi}(Y,z)
      +\sum_i\mathrm{tr}\big(A_{\sigma i}(X_{J_{\sigma i}})\,Q_i(Y,z)\big).
                                                                    \qquad (1)
```
Use the active check violations $`V_v`$ as in the earlier calculation. All other clauses are satisfied there. Require the same zero and positivity conditions on the true column, in particular $`\beta_\sigma\le1`$. For the lower bound only this last inequality on the true column will be needed.

* The signed part allows $`2^N`$ common functions per check. Each term has $`|J_{\sigma vi}|\le t`$ **including** $v$. The row function is otherwise arbitrary.
* The positive part allows total matrix size $`2^N`$. Each row matrix is positive semidefinite and may depend arbitrarily on $`X_{J_{\sigma i}}`$ for some $`|J_{\sigma i}|\le t`$. The column matrices are common positive semidefinite functions. The vertex sets on both sides may vary with the row and term. All factors can be real, of arbitrary magnitude. A dependence of the row factors on the proposed $z$ can also be allowed by splitting into separate terms for its polynomially many values.

Even with these allowances at most a $`2^{-\Omega_h(n)}`$ fraction of all placements can jointly certify
```math
              \beta_\sigma\gt\tfrac12+C_h\sqrt{k}/m+2^{-N}             \qquad (2)
```
at the given costs. As in the [earlier claim](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#claims-and-costs), there is no uniformity restriction on the choice of the law at a row, and the law is tested on every column of that row. This is a price in the decomposition (1), even allowing function tables that need not be constructed efficiently.

## Discarding the locally incorrect values

Use the cut density from [the calculation on local stars](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#testing-all-local-stars), now summing over **all** $`|U|\le t`$. Distinctness holds because $`2t\lt p`$. For any $`|J|\le t`$ and $`v\in J`$, equation (4) of that calculation continues to hold for an arbitrary mask supported in $`E(J)`$. Indeed any listed cut within $d$ of a mask supported there must have its small shore inside $J$. Otherwise it includes a full outside bundle on which the mask vanishes, since $`p-2t\ge2`$. Toggling $v$ on such a shore still gives a shore contained in $J$. This also explains why the signed budget counts the checked vertex.

In every positive term replace the row matrix by zero at a local value failing any check of $J$. Compensate in the signed part using the first failed vertex there, with the entries of $`Q_i`$ as common functions. For a fixed $J$ the event that this is the first failure is a function of $`X_J`$. This costs at most the sum of the squared sizes times a constant depending on $p$. It preserves the identity exactly and uses only allowed stars. A true value is unchanged. Average over surviving $z$.

Collect the remaining positive terms into one direct sum for each $J$, duplicating for each possible choice and using zero on the other rows. Add a scalar term for $`\beta_\sigma`$ with $`J=\varnothing`$. Write $F$ for this resulting table of $`\beta_\sigma`$ plus the retained positive terms on the set $S$ of rows claiming (2). We may suppose $S$ nonempty. This table is at least $`1/2`$ on every entry. Apply the [same positive rectangular scaling](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#balancing-a-claim-and-bounding-the-large-matrix), using [Idel, Theorem 3.1](https://arxiv.org/pdf/1609.06349#page=5). The scaled table $`F'_\sigma=u_\sigma' v F_\sigma`$ has row and column means one. As before $`\mathbb E_S u_\sigma'=1`$, $`0\lt v\le2`$ and $`\beta_\sigma u_\sigma'\mathbb E v\le1`$. The letter $v$ in the scaling denotes a function of $Y$. In particular
```math
               0\le F'_\sigma(Y)\le |S|\le B^N,\qquad
                            \mathbb E_Y F'_\sigma=1 .                \qquad (3)
```

## Controlling the projection against a tall column

Use the [alternating projection](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#testing-all-local-stars) on the scaled common functions in the signed part, including the entries from the discarded values. Their count is at most $`2^{3N}`$ for large $N$. The omitted fraction in the dimension count is at most $`2^{4N}B^{-d}`$. With the notation there let $`W_0`$ have the enlarged cut density. The correction $`W-W_0`$ has density equal to that cut density times a sign times a sum $R$ of degree $N$ slot characters. The coefficient norm, hence $`\|R\|_2`$, is at most $`B^{-d/4}`$ except on a fraction at most $`2^{4N}B^{-d/2}`$ of all placements. The exact zeros used in (1) follow by the same projection, using the preceding toggle argument.

A bound in absolute variation times $`B^N`$ would fail here. Instead set $`a=\log_2 B=128H^2`$. By [Boolean hypercontractivity, O'Donnell, Theorem 9.21](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=262) and (3),
```math
 \begin{aligned}
 |(W-W_0)(F'_\sigma)|
    &\le 2^p\|R\|_a\|F'_\sigma\|_{a/(a-1)}\\[0pt]
    &\le 2^p a^{N/2}B^{-d/4} B^{N/a}\le 2^{-10N}.
 \end{aligned}                                                      \qquad (4)
```
Indeed $`B^{-d/4}=2^{-32HN}`$, $`B^{N/a}=2^N`$, and $`(\log_2 a)/2+1\lt 32H-10`$. The factors in (1) themselves need no sup bound.

## Normalizing one set of inspected stars at a time

This is the step that allows local information on the positive side. Fix $J$ and condition on the choices $s$ of slots for all edges in $`E(J)`$. Write $`S_s`$ for the claimed rows with those choices. If this is empty there is nothing to test in this part. For **each** assignment $x$ on those edges, restrict the scaled column matrix of this block to $`Y_s=x`$ by multiplying by the indicator. Its scaled row factor on $`S_s`$ is now just the matrix evaluated at $x$. Compress to the range of the mean row matrix on $`S_s`$ and make that mean identity as in [the compression argument](real-column-factors-at-arbitrary-precision-on-the-genuine-address.md#a-positive-table-equal-to-clause-charges). Denote the two matrices by $`C_{\sigma,x}`$ and $`G_{s,x}(Y)`$, suppressing $J$. An incorrect $x$ produces no term because of the preliminary deletion.

For each nonempty term the column trace is the mean over $`S_s`$ of its nonnegative contribution. Thus by (3)
```math
       \mathbb E_{S_s}C_{\sigma,x}=I,\qquad
       \mathrm{tr}(G_{s,x}(Y))\le B^N,\qquad
       \mathbb E_Y\mathrm{tr}(G_{s,x})\le1 .                          \qquad (5)
```
The trace bound of one need not hold pointwise after this conditioning. The mean bound holds because the contribution on every row has mean at most one. There can be exponentially many assignments $x$, but there will be no sum of exception probabilities over $s$.

For fixed $`s,x`$ put $`G=G_{s,x}`$. In the cut expansion of $`W_0(G)`$ every shore $`U\subseteq J`$ contributes $`\mathbb E G`$, since $x$ is correct there and internal edges cancel in the product of checks. Consider another shore, $`|U|\le t`$ and $`U\not\subseteq J`$. Its cut has at least $L$ edges outside $`E(J)`$. On the support of $G$ the part inside $`E(J)`$ gives a constant sign. The remaining mask selects one slot in each of $`j\ge L`$ groups outside. Conditional on $s$, it is uniform on $`B^j`$ choices over **all** remaining placements. The column matrix is fixed in this average. It was normalized using the *whole list* $`S_s`$, irrespective of which remaining placement is tested.

To bound the squared level $j$ mass of one entry $g$ use (5). Put $`b=Na/j\ge2`$. Then $`\|g\|_1\le1`$ and $`\|g\|_\infty\le B^N`$, so $`\|g\|_{b/(b-1)}\le 2^j`$. Apply Hölder to its pairing with its degree $j$ Fourier level and use the cited hypercontractive estimate on that level. This gives
```math
             \sum_{|T|=j}\widehat g(T)^2\le (4b)^j .
```
Consequently the conditional mean square Frobenius norm of the remaining coefficient matrix is at most
```math
           2^{4N}\left(\frac{4Ma}{B}\right)^j
                      \le 2^{4N}B^{-L/2}\le 2^{-60N}.                \qquad (6)
```
Here the block size is at most $`2^{2N}`$, $`N/j\le M`$ and $`4Ma\le\sqrt B`$. There is no union over the $`B^j`$ masks.

Use threshold $`2^{-12N}`$ and sum the exception bound over at most $`2^N`$ values and $`2^p`$ shores. Average these fractions over the fixed-slot choices $s$, then sum over the at most $`2^p`$ choices of $J$. Outside an exponentially small fraction of **all** placements we have simultaneously
```math
                 \|W_0(G)-2^{|J|}\mathbb E G\|_F\le2^p2^{-12N} .
```
By (5), first averaging on each $`S_s`$ and then over $S$, the mean of the sum over $`J,x`$ of the compressed row traces is at most $`2^{p+3N}`$. On at least three quarters of $S$ that sum is at most $`8\cdot 2^{p+3N}`$ and $`u_\sigma'\le 8`$. For these rows outside the exceptions the nonnegative leading terms dominate the original mean because $`2^{|J|}\ge1`$. Equations (3) and (4) now give
```math
                        W(F'_\sigma)\ge 1-O_h(2^{-9N}).              \qquad (7)
```

## Applying the bound

The [wire argument](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#what-the-early-wires-can-expose) and the [one representative per bundle argument](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#correcting-every-subset-of-one-support-at-the-same-time) still apply. In those arguments the vertices touched by a support number at most $`2h`$, and $`2h+t\lt p`$. Any listed shore close to a mask on just those stars still lies in the touched vertices. The number of exceptional edges in a bundle for the simultaneous correction is at most $`2^{2h}d\lt L`$. All other coefficients have mean square at most $`4B^{-d}`$. Only the constant number of possible shores and the improved value of $B$ have changed. Thus for all the cut laws, with the scaled column function and the enlarged cut density,
```math
                 W(v\overline P_\sigma)
                 \le b_*\mathbb E v+O_h(2^{-8N}),
           \qquad b_*=\tfrac12+C_h\sqrt{k}/m .
```
The projection correction here costs at most $`2^{p+1} B^{-d/4}`$ by Cauchy–Schwarz since the observable is bounded. The signed terms all integrate to zero. Multiplication by $`u_\sigma'`$ therefore makes (7) impossible because $`b_*/\beta_\sigma\lt1-2^{-N}`$. This proves (2) with an exponentially small exceptional fraction.

The [matched excess and exact feasibility versions](an-exponential-price-for-the-selected-positions-in-a-real-pair.md#matched-excess-and-simultaneous-feasibility) admit the same local access. For the first, the common deletion of columns changes the row means from one to $`1-o(1)`$ after extension by zero. For the second, include as zero tests the permitted products with all functions of the indicated stars. Positivity on a block with those local inputs means that the column matrix restricted to **each** specified local value must integrate to a positive semidefinite matrix. This is precisely the dual permission to use a separate positive semidefinite factor at each such value. In the approximate refutation remove the locally incorrect values by adding the same constraint multiples as before, using entries of the common matrices as additional common functions in the projection. The approximate error is unchanged. The constant in the positive table stays one, so scaling still bounds the error by $`2^{-NB}`$ times the scaled table. In both applications the pointwise density bound $`2^p B^{N/2}`$ and the earlier residual estimates apply, while (7) stays bounded away from zero.

## What changes at exactly half

Use the same table and fix $u$. The two true words are the same for all placements. Select an ordinary parity of a single position separating those words. This choice uses the true pair as allowed in the certificate question. On active columns its separation $P$ is a function of $z$ alone, since ordinary parity cancels the shared positions. Take $`\beta=1`$. Partition the vertices into two halves. Let $`a_0,a_1`$ be the failure counts on these halves on an active assignment. Their sum is odd by the total charge. Put $`o(a)=a\bmod2`$ and $`q(a)=o(a)/a`$ for positive $a$, with $`q(0)=0`$.

* Allow half the vertices in each **signed** term. Give each failing check on side $i$ the multiplier $`(P-1)q(a_i)`$. This uses the one common column function $`P-1`$. The sum is $`(P-1)(o(a_0)+o(a_1))=P-1`$. No positive term is needed.
* Instead allow half the vertices in each **positive** term. Give each check the signed multiplier $`-1`$. On active columns the positive part is the sum of $P$ and the two nonnegative scalars $`a_i-o(a_i)`$. Use the active column indicator for the latter two terms, and extend the column factor for $P$ by zero at the true column. These three scalar terms give exactly the needed surplus.

On the column of true words the left hand side and all charges are zero. Thus increasing either allowance from $`p/2-1`$ to $`p/2`$ defeats the lower bound with the other allowance unchanged. This sharp threshold concerns these printed table columns. It does not assert that the displayed short certificates apply to arbitrary inconsistent settings of the auxiliary gates.

[PayingWithHalfTheParityChecks.lean](../lean/PayingWithHalfTheParityChecks.lean) at `060428832` checks both payments, the zero count and elementary erasure, with Lean 4.19 at trust zero and standard axioms. The probabilistic and analytic argument is handwritten, using the checks cited in `18483b6c0` and `3809fe79e`. The price is a property of the certificate representation, even when the choice of cut is free. It does not imply a separation of complexity classes.
