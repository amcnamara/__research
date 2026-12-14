# Signed pair interactions from the order of native rows

On the unsigned 24-copy physical XOR path, two independently chosen parities can acquire a signed pair reward solely by permuting existing gate-control and selector-equality rows. The strength is positive in **both** canonical selector phases. After using complementary parity pairs, the assignment-dependent first-order term is a constant times the number of satisfied signed cut edges. The error per physical path site can be made an arbitrarily small fraction of that constant at fixed original-admissible strengths. All path parents, private gates, selectors and colors are summed.

## Two distinct controls

Write $c,f$ for the Boolean truth values of two native work controls. Surround them by actual equality rows, true in both homogeneous phases. Place four existing labeled repetitions in the order $c,f,1,1$ instead of $c,1,f,1$. Both strings begin and end with the same controls. The unique demanded spacer is elsewhere. With $h(c,f)$ the isolated-spacer coefficient between ordinary controls, right-color summation gives
```math
 h(0,f)=1/3,\qquad h(1,1)=9/25,\qquad
 h(1,0)=\frac{9\cdot341+1}{5(5\cdot341+1)}.
```
The change in the sum of singleton coefficients is exactly
```math
       h(c,f)+h(1,1)-h(c,1)-h(1,f)
        =d\,{\bf1}[c=0]\,{\bf1}[f=0],\qquad d=2/21325.
```
All four cases are needed here because the two controls have separate work variables. Underlying every crossed string is an ordinary buffered order. Its homogeneous singleton sum depends only on a constant and the total count of false work letters, since every work letter has true buffers on both sides. Surplus equality letters isolate the probe. [Single-control switch and buffer inventory](planar-joins-on-the-physical-xor-path.md#a-change-of-physical-order-that-prices-a-failed-control)

For a physical parity site $e$, let $`V_e`$ count the false controls among its $`24\cdot21=504`$ distinct native copy controls, before repetition. Write $`v_b(z)=\mathbb E_b[V_e\mid z_e=z,\text{parents}]`$ in the homogeneous closed reference. This **absolute** mean is independent of all parents. Indeed a complete single-copy work partition, after removing its common true-letter scale, is $`C_1(\lambda)=(1+\lambda)^5`$ in the active phase and $`C_0(\lambda)=(1+\lambda)^4(1+\lambda^2)`$ in the passive phase. Here $`\lambda=(2559/2560)^a`$. The parity-conditioned partition on the site is $`C_b(\lambda)^{24}G_b(z)`$ with
```math
 G_b(z)=\tfrac12[1+(-1)^z(1-2p_b)^{24}],\quad
 p_0=\lambda/(1+\lambda),\quad p_1=2\lambda/(1+\lambda)^2 .
```
Logarithmic differentiation with $`\lambda\partial_\lambda`$ gives $`v_b(z)`$. In particular $`\gamma_b=v_b(1)-v_b(0)>1/2`$ at $`\lambda\le2^{-96}`$. These facts allow adjacent physical path sites with a common parent. Conditional on all parents and syndromes, the two sites' work variables are independent. Their conditional means are the same for every parent assignment, so $`\mathbb E_b[V_eV_f]=v_b(z_e)v_b(z_f)`$ for distinct sites. [Native copy sums](sampling-the-printed-xor-expander-at-original-strengths.md#recovering-the-two-homogeneous-input-laws) · [Parity derivative and bound](planar-joins-on-the-physical-xor-path.md#a-change-of-physical-order-that-prices-a-failed-control)

For one selected site pair $e,f$ perform the four-letter switch on every one of the $504^2$ ordered pairs of their distinct controls. Each control uses 504 existing repeats, available at original admissible $`a\ge504`$. Use only disjoint site pairs in this construction. At any other selected unary site, grouping two repeats of the same control on each of its 504 controls gives $`dV_e`$. All unused work repeats retain their true buffers. Let $P$ denote the site pairs and $U$ the unary sites. The additional singleton spacer term at a complete syndrome is
```math
 d\theta\left(\sum_{(e,f)\in P}v_b(z_e)v_b(z_f)+\sum_{e\in U}v_b(z_e)\right),
 \qquad \theta=\frac{3}{1024^{k_s+1}-1}.
```

## A bound uniform over every word of a common weight

Use equality multiplicity $J$, a multiple of five, spacer length $`k_s`$, and the original 24 unsigned outputs per site. The fixed-syndrome gas has selector and spacer site rates at most $`\xi=\lambda^{2J/5-5}`$ and $`\theta`$ in the local insertion estimate. Its closed-neighborhood rate is at most
```math
       \zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta.
```
For any induced host, removing site $i$ changes the log partition by its singleton activity up to $`6r_i\zeta`$, when $`\zeta\le1/16`$. Apply this to every site. There are $`N\le144K`$ selectors on a path of $K$ parities, and at most $`M\le(7+8J)aN+1`$ private work, equality and probe letters. The difference of all singleton selector contributions between two syndromes is at most $`N\xi`$. The absolute error in the difference of the two nonsingleton remainders is at most $`12\zeta(N\xi+M\theta)`$. The proper canonical-majority restrictions add at most $`4\,2^{-N}`$ to the difference of log masses. This uses positivity and the fixed-word half-component cap for each complete syndrome, even at exponentially small events. [Site insertion and majority error](planar-joins-on-the-physical-xor-path.md#uniform-error-after-the-other-parities-are-fixed) · [Native inventory](sat-from-equal-weight-words-in-three-binary-matchings.md#the-physical-comparison-at-a-common-weight)

On any fixed Hamming-weight slice, the homogeneous empty mass and the mean total ungrouped false count are constant. Indeed all conditioned site losses sum to $`Kv_b(0)+|z|\gamma_b`$, and the reference parents and other groups have unchanged laws. The baseline buffered coefficients therefore cancel in a comparison. For the log canonical mass the oscillation of the error after subtracting the displayed additional singleton term is at most
```math
                 K\,e+4\,2^{-N},\qquad
 e=144\xi+12\zeta[144\xi+(144(7+8J)a+1)\theta].
```
At fixed admissible $a$, take $`J=k_s`$ along multiples of five. Then $`e/\theta\to0`$ because $`\lambda\le2^{-96}`$, $`\xi/\theta\to0`$, and $`(1+J)\zeta\to0`$. This also meets the original spacer conditions at all sufficiently large fixed choices. The estimate applies to the actual order even if the number of crossed blocks grows linearly with the path.

## Signed cut and unary rewards

Represent each occurrence of a logical bit by two sites whose parities are complementary. To reward $`x\oplus y=t`$, pair the site of parity $x$ with the one of parity $`y\oplus t`$, and pair their two mates. All four physical sites are distinct, including when the logical bits agree by a separate observation. The first-order sum in units of $`d\theta`$ is
```math
 v_b(x)v_b(y\oplus t)+v_b(1-x)v_b(1-y\oplus t)
       = 2v_b(0)v_b(1)+\gamma_b^2{\bf1}[x\oplus y=t].
```
To reward $x=t$, group the repeats on the one site that is odd for this event, keeping its mate ordinary. This contributes $`v_b(0)+\gamma_b{\bf1}[x=t]`$. With $S$ satisfied pair terms and $H$ satisfied unary terms, the log canonical mass at any feasible constant-weight word has the form
```math
            A_b+d\theta(\gamma_b^2 S+\gamma_b H)+E_b,\qquad
                   \mathop{\mathrm{osc}}\nolimits E_b\le Ke+4\,2^{-N}.
```
The phase constant $`A_b`$ may depend on the layout and counts of terms. It cancels between assignments in that phase. A lower odds inequality holding in both phases also holds after their positive masses are summed.

## Row permutation and microscopic checks

The indexer numbers each original repeated control, equality letter and probe separately. On the pair of sites $e,f$, native control $i$ on $e$ uses its $j$-th repeat opposite control $j$ on $f$, whose $i$-th repeat it uses. For a unary term it groups the first two repeats. The implementation provides both directions of the row permutation and the literal signed clause at any position. An original-format instance with 154,334,000,001 rows checks all 254,016 pairs of distinct controls for its first coupled site pair. The smaller 6,599-row instance is decoded from its actual clause list. The native checker sums all five Boolean work bits of a copy, prices 24-copy conditional control means at each parent setting and checks both signs of the pair reward.

A separate four-site transfer includes every free path parent, two free selectors, work gates, rewards and three-state colors. It crosses the output-pin controls of two-copy sites using both ordinary selector implications as buffers. On the four words $(x,1-x,y,1-y)$, form the cross odds $`W_{00}W_{11}/(W_{01}W_{10})`$ in the crossed and corresponding uncrossed layouts. The crossed-to-uncrossed ratio minus one is approximately $`+4.2260\cdot10^{-17}`$ for equal-rail placement and $`-4.2260\cdot10^{-17}`$ for opposite-rail placement. The signs were compared by exact integer transfer. This miniature checks the contribution of selected distinct controls under the full law. The uniform signed-cut theorem uses all 504 controls per site and the original fixed strengths. [Indexed original rows](../experiments/crossed_control_rows_on_the_xor_path.py) · [Literal and rational checks](../experiments/check_crossed_control_rows.py)

    python3 -Bu experiments/check_crossed_control_rows.py
