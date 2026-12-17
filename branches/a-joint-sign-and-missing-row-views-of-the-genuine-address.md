# A joint sign and missing-row views of the genuine address

December 17, BIAS, r1879, family 947.

Two restrictions on the reported cut can be combined. Give the reader both an XOR of arbitrary calculations each missing one row of pins **and** a calculation using all rows, of limited binary degree in just one designated row. The coefficients in that polynomial can be arbitrary functions of all the other rows. The mixed output still cannot reach the [sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on every genuine pair. This is a bound on a reader model, with no conclusion on unrestricted search.

Grant [the prior XOR of majorities comparison](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#a-second-measurement-of-the-same-bit) at `44ef47bb9`. In particular its degree result already covers the pure low-degree consequence in [the overlapping views test](when-the-printed-address-reader-combines-overlapping-views.md) on a different hard input and with a higher degree threshold. The latter test at `a9b394b66` allows unrestricted calculations on the separate views and lookups from arbitrary precomputed tables. Neither proof alone bounds their combination. A global quadratic sign can survive the corner calculation, and even one local factor can have high degree on the pins.

## The combined rule

Use the [same access convention](when-the-printed-address-reader-combines-overlapping-views.md#what-the-public-calculation-may-use). There are $p$ rows, $`q=2^p`$ corners, $b$ bits of communication among parties each missing a different row, $`\ell`$ bits of replies to public requests, and at most $`2^d`$ possible ordered request lists per communication string. Arbitrary functions of all the old pins can be stored before the fresh coefficients $U$ are seen. In addition to the XOR of local outputs, allow a joint output string combined by XOR. For each fixed public choice and transcript, each bit of that string can be **any polynomial of degree at most $D$ in the last row over the binary field**, with all other rows fixed. Use one common last row. Include the correction code among the output bits.

In each of the $B$ blocks, each row now has $L$ groups of $r$ independent uniform pins, with $r$ odd. Replace a row entry in the product construction by the binary polynomial of length $L$ whose coefficients are the majority bits of those groups. As before, store every coefficient of each full product $`V_i`$ of the $p$ row entries. All intermediate gates are old positions too. Each product block uses $`O(pLr+p^2L^2)`$ positions. To compute one majority in linear size, repeatedly compress three equal-weight bits into a sum bit of that weight and a carry bit of twice that weight with a constant number of complete gates. Each compression removes a bit. At most two bits per weight remain, all weights at most $r$ by conservation of the weights counted with multiplicity. Finish with ordinary binary addition and comparison. Use proper padding and the [ordinary unique extension](when-the-printed-address-reader-combines-overlapping-views.md#a-family-with-nonzero-mixed-differences).

Let $`\eta\le 1`$ bound correlation with the XOR of $j$ independent $r$-bit majorities by $`\eta^j`$ for all binary polynomials of degree $D$ or less, including the trivial bound at $`j=0`$. Take $`\eta=\min(1,4D/\sqrt r)`$ by [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, version 2, Theorem 1](https://arxiv.org/pdf/2609.28839v2#page=2). Put

```math
 \rho=1-(1-2^{-L})^{p-1},\qquad
 \alpha=\rho+(1-\rho)\left(\frac{1+\eta^2}{2}\right)^L .
```

The actual minus substituted signed score $`G(X)`$ at the old pins $X$, with $`t=26k`$ measurements and $`j_0`$ correction bits, satisfies

```math
 \mathbb E_X|G(X)|
 \le 2^{j_0}(2^t-1)\,2^{b+\ell}
           (2^{d-\ell}\alpha^B)^{1/(2q)} .
 \qquad (1)
```

## Remove the missing-row factors first

Fix the proposed correction code, candidate address and nonzero address character as in [the transfer with every tap](when-the-printed-address-reader-combines-overlapping-views.md#every-physical-correction-and-the-actual-cut). Fix also all random data except the coefficients $U$ on all product output positions in the reserved measurement chains. The fixed nonzero character selects a uniform row $`u(U)`$ on the concatenated product vector. Every fixed nonreserved contribution can be grouped into a bounded real function $`A(X)`$ independent of $U$. This includes all other majority and product wires and the sign of the gap at those pins. None of their values is given to a party for free.

For a fixed communication history $`\gamma`$, request list $s$ and reply string $v$, write $`I_{s,v}`$ for the event on the pins that the list has those replies. Suppress $`\gamma`$ in the notation. Let $`S_{s,v}`$ be the event on $U$ that the public requests along that history give list $s$. Fixed histories determine their list without using $X$ except through the fixed messages. Use empty events for impossible histories. With padding, for fixed $s$ the $`I_{s,v}`$ are disjoint over $v$. For fixed $v$ the $`S_{s,v}`$ are disjoint over $s$.

As before use the real cylinder inequality of [Viola and Wigderson, Lemma 3.4](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=20). Apply it **before** removing the joint weight. It removes every missing-row sign, including the constraints on the communication transcript. With $`X^\omega`$ the corners from two copies of every row, write

```math
 \begin{aligned}
 C &= \prod_\omega A(X^\omega) I_{s,v}(X^\omega),\\[0pt]
 H_U &= (-1)^{\sum_\omega \big(u(U)\cdot V(X^\omega)+P_U(X^\omega)\big)},\\[0pt]
 R(U) &= \mathbb E_{\rm corners} C H_U.
 \end{aligned}
```

Here $`P_U`$ is the chosen parity of the joint output on this history. Its degree in the last row is at most $D$ since addition is binary. Each term at fixed $U$ is bounded in magnitude by $`R(U)^{1/q}`$. The corner moment is nonnegative. Values of $`P_U`$ outside the request event can be set to zero. We now need the **restricted** average $`m_{s,v}=\mathbb E_U{\bf1}_{S_{s,v}}R(U)`$.

## Pair the coefficients inside a fixed request

We claim a nonnegative majorant $`K(U,U')`$ satisfying

```math
 \mathbb E_{\rm corners} H_U H_{U'}\le K(U,U'),\qquad
            \mathbb E_{U'} K(U,U')\le\alpha^B
            \quad\text{for every } U.
 \qquad (2)
```

Freeze the two copies of every row except the last. In block $i$ form $`a_i`$ by multiplying the $`p-1`$ differences of the two row entries. The sum of the corner product vectors in the block is $`a_i`$ times the difference of the two remaining majority vectors. This is the distributive identity in [the earlier Lean check](../lean/CancellingTheReservedProductOnAnAddressCube.lean). Pull the block of $`u(U)+u(U')`$ back through multiplication by $`a_i`$, obtaining an $L$-bit selector $`z_i`$. If $`a_i=0`$ the selector vanishes. Otherwise multiplication is injective in the polynomial ring since the whole product is retained. Its binary transpose is surjective.

The remaining sign tests the XOR of $`2\sum_i |z_i|`$ independent majorities against the sum of all the joint polynomials at both challenges and all corners. This sum still has degree at most $D$ in the two last-row copies together. Fix unused inputs before applying the correlation bound. Thus we may take $K$ to be the average of $`\eta^{2\sum_i |z_i|}`$ over the frozen rows, with exponent zero interpreted as one. For each fixed $U$, varying $`U'`$ makes every nonzero multiplication's selector uniform independently across the surviving blocks. The chance of a zero multiplier is $`\rho`$ independently per block because the entries are balanced independent strings. This gives (2).

Put $`t_{s,v}=\Pr[I_{s,v}(X^\omega)\text{ for every }\omega]`$ and $`p_{s,v}=\Pr_U[S_{s,v}]`$. Cauchy–Schwarz over the corners and then (2) give

```math
 \begin{aligned}
 m_{s,v}^2
 &\le t_{s,v}\,\mathbb E_{U,U'}
       {\bf1}_{S_{s,v}}(U){\bf1}_{S_{s,v}}(U')K(U,U')\\[0pt]
 &\le t_{s,v}\,p_{s,v}\,\alpha^B .
 \end{aligned}
```

In the second line discard the second indicator using nonnegativity and use the uniform row bound. There is just **one** factor of the public event probability. Replacing it by its square would require the conditional pair bound to hold on every selected list.

Now $`\sum_{s,v}t_{s,v}\le2^d`$ and $`\sum_{s,v}p_{s,v}\le2^\ell`$. Another Cauchy–Schwarz gives $`\sum_{s,v}m_{s,v}\le(2^{d+\ell}\alpha^B)^{1/2}`$. The [two finite inequalities](../lean/PairingChallengesInsideAnOverlappingView.lean) at `941c804fc` prove these steps in unnormalized and normalized form respectively. Sum over the $`2^b`$ communication strings, then take the $q$-th root by Hölder with the $`2^{b+\ell}`$ histories and the uniform $U$ measure. Only one list occurs at a given history and $U$. This gives $`2^{b+\ell}(2^{d-\ell}\alpha^B)^{1/(2q)}`$. Summing over the correction codes and nonzero address characters, with the uniform candidate factor canceled by its sum, proves (1).

## Consequences on the genuine input

For fixed $`p\ge2`$, take $`L\ge\max(3,\lceil\log_2(4(p-1))\rceil)`$ constant and $`D=\lfloor\sqrt r/8\rfloor`$. Then $`\rho\le1/4`$ and $`\alpha\le1/2`$. Allow $`d\le B/2`$ and $`b+\ell\le B/(8q)`$. Equation (1) is at most $`2^{j_0+t-B/(8q)}`$. For the larger constant test choose $`B=C_{p,h}k`$ with a sufficiently large integer constant so this is at most $`m^{-2}`$ for $`m=2^k`$. Fit $r$ odd of order $`m/k^4`$ in the old length $`\lfloor m/k^3\rfloor`$, using a sufficiently small proportionality constant. Thus even degree of order $`\sqrt m/k^2`$ in the chosen row with unrestricted coefficients on every other row is covered for such constants. The [actual and substituted sign inequalities](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would force absolute gap above $`1/m`$ on average if the sufficient gain held on every genuine print. This excludes that guarantee, including all loss terms in the original laws.

For the directional planting test one can instead take $`B=k^2`$, $r$ odd of order $`m/k^5`$ and the corresponding $D$. Then the same argument as for [the paid signed observations](when-the-printed-address-reader-combines-overlapping-views.md#a-consequence-for-the-planted-signs) gives negligible signed agreement even with the joint term, charging any extra replies in the same budget. At a fixed paid slot keep the independent challenge only on its product columns. Genuine auxiliary answers can be supplied as precomputed replies because their projected matrix is independent of this challenge. The resulting fixed-offset sign is included in $A$. A polynomial menu and a common nonzero inverse-polynomial conditional planting mean on an inverse-polynomial paid fraction would contradict this bound, provided the mean holds at the records determining payment and the corrected selected weight obeys the access rule. This concerns a genuinely observed signal, not the price of formally proving it.

The joint term changes the allowed operations. For two rows take a sign exponent

```math
 \mathrm{Maj}(Y) + \sum_{i=1}^B u_i X_i Y_i
```

where $`X_i,Y_i`$ are selected pin pairs and $`u_i`$ are independent fresh coefficients. The first term can be one odd majority of $r$ second-row pins computed by the party missing the first row. It has degree above $D$, for instance by the same majority correlation bound after the first row is set to zero. The second term is linear in the second row. Even precomputed tables in the separate-views model at small budgets cannot supply the entire sign exactly. Indeed use [the earlier cylinder estimate (1)](when-the-printed-address-reader-combines-overlapping-views.md#the-calculation-with-a-lookup-chosen-after-the-measurements) with scalar blocks $`X_iY_i`$ and absorb the majority as an arbitrary fixed weight. There $`\theta=(3/4)^B`$, so exact supply at those budgets would give correlation one against a bound tending to zero. Here choose $`d\le B/8`$ and $`b+\ell\le B/64`$, within the above budgets.

Nor can one replace XOR at the final join by arbitrary products for free. With two rows each party knows the $L$ majority bits in every block from the row it sees. Products across the two views followed by XOR compute all the measured product coordinates. That would cancel the very phase on which (2) relies. The theorem assumes a common designated row in each joint output calculation. It gives no general bound on readers computing the actual two words.

## Checks on the joint term

The [exact contraction](../experiments/pairing_the_product_address_inside_a_local_view.py) at `d3f3c6b1e` uses $`p=L=2`$, one block and three pins per majority. For this small case enumerate affine functions of three bits to obtain $`\eta=1/2`$. The corresponding bound for an affine sign on several groups follows by factoring it over independent groups. This finite value comes from enumeration, since the general degree estimate at this size is too weak.

For the mixed term replace each last-row majority in the product by its first pin and take the requested binary coefficient sum. At **all 64 ordered pairs** of the eight selectors the resulting four-corner product attains (2) before its row average. The mean is $`139/256`$, agreeing with $`\rho=1/4`$ and the two surviving coefficient factors $`5/8`$. Truncate the highest product coefficient, equivalent to reducing modulo $`T^2`$ in the two-bit polynomial variable $T$, and the mean increases to $`77/128`$. Multiplication by $T$ then has a kernel. For one fixed singleton request with the matching precomputed phase, the restricted squared moment is $`1/64`$. The invalid two-probability estimate gives $`139/16384`$, too small. The one-probability estimate gives $`139/2048`$.

The second control interleaves a choice of two old joint records with a reply-dependent mixed term and two local signs. The candidate test multiplies the predicted sign by the first proposed address sign. Over $`4096`$ real old inputs and eight first-row variations it gives signed mean $`-85/16384`$ versus zero on the fair replacement. The absolute gaps average $`4061/16384`$. The sum of the four restricted moments before taking roots is $`288669/16777216`$. The `--print` case verified both true words on $`552240`$ signed sites and $`2242283`$ clauses at actual address one. This single legal check is separate from the sign averages and estimates no promise success rate. A clean archive reproduced the outputs. Both Lean 4.19 declarations passed with trust zero and only the standard three axioms.
