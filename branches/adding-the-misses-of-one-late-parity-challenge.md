# Adding the misses of one late parity challenge

The linear charge in the [late cubic parity test](one-late-parity-of-the-cube-with-only-local-answers.md) at `f3d5947a4` survives joint selection and histories missed at many cuts at once. There is a sharper error allowance at small bias. Write $`M=p\beta`$ for retention times positive bias and $`d=\Delta+B`$ for the sum of the input squared Schmidt tails plus any true losses at projected quantum messages before the challenge. For the information deficit $L$ below, with the same thresholds as in that test,

```math
 ML\le \left(\sqrt d+\sqrt{(m-1)\zeta}\right)^2.
 \qquad (1)
```

In particular $`\zeta=M/m^2`$ gives $`d/p\ge\beta(L-2)`$. This uses no independence assumption on the misses. A single retained history can contribute at every cut. The proof charges both moments of the averaged test on those histories.

## Measurement and timing

There are $`m\ge2`$ ordered sites. Include all prior entanglement in the initial pure state. At each interior cut $j$ use the parent's truncation to rank $R$ and its prechallenge continuation at a fixed classical crossing record $u$. The cut-specific approximation $`g_{j\omega}`$ and the true remaining work vector $`v_\omega`$ are unnormalized on the same prechallenge records $`\omega`$. We grant the [physical projection comparison](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md#true-incoming-marginals), in particular

```math
 \sum_{\omega}\|g_{j\omega}\|^2\le1,\qquad
 \sum_{j,\omega}\|v_\omega-g_{j\omega}\|^2\le d.
```

The rank at record $u$ is at most $`r_{ju}=R\,2^{q_j(u)}`$ when $`q_j(u)`$ is the sum of log dimensions or eligible log ranks of the quantum sends. Crossing records include routing. All analysis truncations across different cuts start afresh from the same input.

An arbitrary diagonal acceptance probability $`f_\omega`$ on the classical data gives $`p=\sum_\omega f_\omega\|v_\omega\|^2`$. The verifier computes a field element $x$ of width $b$ from the flags by the specified affine map after the optional triangular permissions. It does not supply the entire flag string to the sites. Only after this test is a uniform independent binary linear functional $`\lambda`$ broadcast. Replies are local, with **no communication after the challenge**. Let $`O_{\lambda,\omega}`$ be their tensor product of signed Hermitian contractions and

```math
 C_\omega=\mathbb E_\lambda(-1)^{\lambda(x^3)}O_{\lambda,\omega},\qquad
 M=\sum_\omega f_\omega\langle v_\omega,C_\omega v_\omega\rangle.
```

The same bound holds for the sum with absolute values around the inner products. In either case let $`\nu`$ normalize those absolute weights. Its denominator is at least $M$. Since each observable is contractive, a retained input of conditional min-entropy $h$ has $`H_\nu(x)\ge h+\log_2\beta`$.

## Checking the moment assumptions

At fixed $`j,u`$ write the approximant including both sides' records in Schmidt form with coefficients $`\sigma_i`$, left vectors $`l_i`$ and right vectors $`r_i`$. Set $`S=\sum_i\sigma_i`$. Its two classical weights $`\alpha,\gamma`$ are the normalized mixtures of the left and right measurement distributions with coefficients $`\sigma_i/S`$. Empty approximants contribute zero. For $`D_j`$ possible permission vectors use

```math
 \epsilon_{ju}=\frac{\zeta^4}{3(D_j r_{ju})^4},\qquad 0\lt\zeta\lt1.
```

List prefix totals exceeding $`\epsilon_{ju}`$ in $`\alpha`$ for the actual permission and suffix totals exceeding $`\epsilon_{ju}`$ in $`\gamma`$ regardless of permission. A miss is outside both lists, with the same left measure used for each permission. The inequality in the list test is strict.

For completeness, fix one such permission and a mask-independent signed filter $F$ supported on misses with entries of absolute value at most one. Multiply each entry by $`\sqrt{\alpha_s\gamma_t}`$ and the required parity sign on the partial sum $`x=a_s+b_t`$ to obtain $`T_\lambda`$. At every mask the absolute filtered expectation on the approximant is at most $`S^2\|T_\lambda\|_{\rm op}`$. Indeed the left matrix of work coefficients has entries $`\sqrt{\sigma_i\sigma_k}\langle l_i(s),A_s l_k(s)\rangle`$ for a local contraction $`A_s`$, so its Frobenius norm is at most $`S\alpha_s`$ by Cauchy–Schwarz. Use the corresponding right matrix and conjugate one array in the pairing. The two stacked arrays divided by $`\sqrt{\alpha_s}`$ and $`\sqrt{\gamma_t}`$ respectively, omitting zero rows, each have norm at most $S$. This is the extra weighting needed beyond the common-state vector comparison in [Cleve and coauthors, version 2, Theorem 4](https://arxiv.org/pdf/quant-ph/0404076v2#page=15).

The mask average of the fourth trace moment retains only rectangles with left and right differences $`u',v'`$ satisfying $`u'v'(u'+v')=0`$, by expanding the four cubes in characteristic two. Equal left totals cost at most $`\epsilon_{ju}`$ and otherwise the fourth total has two choices costing at most $`2\epsilon_{ju}`$. Thus $`\mathbb E\|T_\lambda\|_{\rm op}\le(3\epsilon_{ju})^{1/4}`$. This comparison applies unchanged to the ordered pair $`O_{\lambda,\omega}^*O_{\mu,\omega}`$ at the parity sign of $`\lambda+\mu`$. Conditional on the sum the operators can depend on both masks. The matrix bound after taking norms depends only on the sum, which is uniform. No two measurements on one copy or commutation of the replies is assumed. A sequential measurement bound such as [Khabbazi Oskouei, Mancini and Wilde, Theorem 2](https://arxiv.org/pdf/1804.08144#page=4) addresses a different product of projections.

For the first moment take signs of the **already averaged** approximant expectations, multiplied by the original retention probabilities. For the second take only retention probabilities. Summing first over permissions and then records, $`S^2\le r_{ju}\sum_{\omega:u}\|g_{j\omega}\|^2`$ gives the following two inequalities on the misses at each cut. Write $`g,v,C,f`$ for the quantities at one record and cut.

```math
 \sum_{\rm miss} f|\langle g,Cg\rangle|\le\zeta,\qquad
 \sum_{\rm miss} f\|Cg\|^2\le\zeta.
```

## One sum over cut and history

For each history let $J$ be the first positive cut listing the suffix and $I$ the last earlier one listing the prefix. The outer empty totals are listed by convention at threshold one. The $`J-I-1`$ intermediate cuts are misses. Use $P$ for the pair of cut indices, their two classical crossing records and the later permission vector. Put

```math
 L=H_\nu(x)-I_\nu(x;P)-1-
 \mathbb E_\nu\log_2\frac{1}{\epsilon_I\epsilon_J}.
```

At fixed $P$ and one listed suffix total, give each possible $x$ a realizing history. Its earlier prefix total is represented by rows of mass at least $`\epsilon_I`$ under the common earlier measure. At a fixed such row the intervening $`J-I`$ bits and the later permission recover the earlier permission and prefix evaluation. Thus that row can represent at most $`2^{J-I}`$ inputs. Summing row mass and allowing at most $`1/\epsilon_J`$ later totals bounds support by $`2^{J-I}/(\epsilon_I\epsilon_J)`$. This grants the [common prefix calculation](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action). Conditional entropy now gives $`L\le\mathbb E_\nu(J-I-1)\le m`$. In particular the sum of true absolute correlation over the missed pairs of cut and history is at least $`ML`$, also when $L$ is negative.

On each missed pair set $`e=v-g`$. Expanding once around $v$ gives

```math
 f|\langle v,Cv\rangle|
 \le f\|e\|^2+2f\|v\|\|Cg\|+f|\langle g,Cg\rangle|.
```

By Cauchy–Schwarz at each cut this pays $`d+(m-1)(2\sqrt{p\zeta}+\zeta)`$ in total as claimed in the parent. Now expand around $g$ instead. The same inequality holds replacing $`\|v\|`$ in the middle term by $`\|e\|`$. Sum over all missed pairs **before** Cauchy–Schwarz. The middle term costs at most $`2\sqrt{d(m-1)\zeta}`$. This proves (1). More precisely the final allowance is $`d+2\sqrt{d U_2}+U_1`$ when $`U_1,U_2`$ are the actual sums of the first and second moments across misses. The estimates on these sums need no pointwise ordering. This is the distinction from a direct [pointwise sum of squares](../lean/CubicCutGap.lean).

With $`\zeta=M/m^2`$ the allowance in (1) uses $`(m-1)\zeta\le M/m`$. For $`L\gt2`$, taking roots gives $`d\ge M(\sqrt L-1/\sqrt m)^2\ge M(L-2)`$ using $`L\le m`$. For smaller $L$ the latter bound is automatic.

For the earlier comparison with $`m=4099`$, $`h=b=4097`$, $`p=1/36`$, open flags, rank one and no sends, change the bias to $`2^{-256}`$. There are at most $`2^{24}`$ endpoint pairs. Each list threshold is at least $`2^{-1146}`$, even if both endpoints are charged. Thus $`L\ge4097-256-24-1-2292=1524`$ and $`\Delta/p\ge1522\beta`$. The parent's coherent tagged alternative costs $`4098\beta`$. Using the earlier *uniform* estimate with two paid endpoints cannot give a positive floor here. For $`\zeta\le\beta^2`$ those two fees already total at least 4096 bits, and for larger $`\zeta`$ the additive error exceeds $`b\beta`$. Using the actual endpoint distribution can be stronger in either comparison.

## A common coherent miss with a nonzero mixed term

Use four open flags in increasing bit order, with one work qubit at each end. Let their word $x$ represent a field element modulo $`T^4+T+1`$. For integer $`N\ge8`$ take the following two unnormalized components. Divide their sum by $`2\sqrt{1+N^2}`$.

- At every $x$ the work state $`|00\rangle`$ has amplitude $`(N-1)^{1-d_x/2}`$, where $`d_x`$ counts the two endpoint ones.
- When both endpoints are one the work state $`|11\rangle`$ has amplitude $`\mathrm i`$ at $`x=9`$ and $`-\mathrm i`$ at $`x=11,13,15`$.

The first term is a product state with squared norm $`4N^2`$. The other has squared norm four and is orthogonal on both sides of every cut by its endpoint work. Thus the exact top term at all cuts is the first component and every squared tail is $`t=1/(1+N^2)`$. Retain the three records $`9,11,15`$, a correlated filter. Their conditional law is uniform and $`p=3t/2`$. The endpoint ones have individual probabilities $`1/N`$ in the first component. Each side of each cut therefore has atom at most $`1/N`$ at the actual partial total, since that total determines its bits. With $`\epsilon=1/N`$, $`\zeta^4=3/N`$, all three cuts miss on every retained history.

Use Pauli matrices $`X,Y,Z`$. The endpoint product is $`X\otimes Y`$ when $`\lambda(3)=1`$, $`Z\otimes I`$ at the zero mask and $`Z\otimes Z`$ otherwise. Include the known sign $`(-1)^{\lambda(15)}`$ at one endpoint. These tests include an anticommuting pair. The retained cubes are $`15,12,12`$. On $`|00\rangle,|11\rangle`$ the averaged signed operator is

```math
 C_x=\begin{pmatrix}1/2&-\mathrm i s_x/2\\[0pt]\mathrm i s_x/2&3/8\end{pmatrix},
 \qquad s_9=1,\quad s_{11}=s_{15}=-1.
```

In the unscaled vectors the two diagonal contributions are $`1/2`$ and $`3/8`$, and the mixed contribution is one. Hence $`\beta=15/16`$. At each cut the true missed signal is $`45t/32`$. The full tail plus either actual truncated moment is only $`t+3t/8=44t/32`$. Thus a correction for interference is required even paying the entire tail at every cut when using those measured moments. This does not claim the worst-case envelope $`\zeta`$ is tight. Flipping just the phase at $`x=15`$ changes the signed bias to $`29/48`$ and the absolute version to $`31/48`$.

## A cut chosen too late

Use two independent uniform nine-bit totals with a spare fair guess between them. Let the field input be their sum, and the answer be the guess. Both central cuts miss on every input at $`\epsilon=1/512`$, with a product state. The absolute signal after mask averaging is $`1/512`$, from $`x=0`$ alone. Assign a record to the first of these cuts when the guess matches the requested bit and to the second otherwise. This assignment **depends on the mask**. Its positive part alone contributes $`1/2`$ at the first cut, above $`(3/512)^{1/4}\lt0.277`$. Equivalently, keeping only that part after the broadcast gives perfect answers at half retention with the public input and mask still independent uniform. A correct proof must choose the cuts and filter before seeing this challenge. The true endpoint rule does.

Run `python3 -B experiments/adding_the_misses_of_one_late_parity_challenge.py`. The [independent replay](../experiments/adding_the_misses_of_one_late_parity_challenge.py) at `e398e656f` checks the full tensors at $`N=8,257,1048577`$ under both signs, with all 256 ordered mask pairs for each work square. The retained matrix entries use exactly representable small dyadic values, and the moment totals and weak-bias parameter tests use rational arithmetic. The SVD and operator norms are floating-point diagnostic checks. A clean signed archive agreed.

[Lean checks](../lean/ManyLateParityMisses.lean) at `e7f8e414b` prove the two-moment aggregation and the rare-bias consequence given the scalar premises. Run `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ManyLateParityMisses.lean` with Lean 4.19. Both use `propext`, `Classical.choice` and `Quot.sound`. The quantum and entropy estimates are mathematical proofs. The comparison grants the original local challenge, instrument and list assumptions. It supplies no lower bound for a solver without this output requirement.
