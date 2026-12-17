# Pricing a corrected cut while keeping specified signs

December 17, 2026. BIAS, family 947, r1882.

**On the ordinary draw, the corrected fresh optimum is computable to additive error $`m^{-12}`$, even if the cut must have specified responses on a fixed number of chosen pairs.** This includes the choice of every site in the correction and the whole array parity. The tolerance exceeds the change made by one entry of the full table. There is no exact rounding claim.

The comparison also allows the opponent to change the distribution of the measured addresses. In particular the opponent can concentrate on failures of a previously chosen whole-group parity. A smaller part of its budget can select an arbitrary single root, even one on which a proposed cut performs unusually badly. The resulting value gives a computable sufficient threshold in the [fixed-print implication](when-renaming-only-the-old-clauses-recovers-the-word.md). Achieving it on the genuine pair remains open.

## Which scores are priced

Use $`c=1`$ and the [ordinary random generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator), with full affine wiring, a good core, any proper old unique formula and a signed layout independent of the coefficient draws. Use $`m=2^k`$, $`\sigma=\sqrt k/m`$ and $V$ for the valid measured keys as in [the exceptional-print comparison](when-a-large-fresh-address-advantage-still-leaves-the-genuine-gap.md#the-three-quantities). Thus the table consists of $`m^2`$ roots with $`m^{24}`$ measured suffixes each. A key is valid when the $`r=2k`$ hit sites are distinct. Require nonvanishing endpoints on valid keys. All estimates below hold simultaneously with probability tending to one. No such assertion on an adversarial matrix is made.

The generator data are used in the proof. The algorithm gets the signed proper ternaries and arity. It works with the [public erasure and displacement table](when-renaming-only-the-old-clauses-recovers-the-word.md#learning-the-alternatives-from-the-erased-clauses). It does not know the old word. After identifying the old positions it uses only the erased clauses, arity and the set of those positions. Use deterministic physical order on that data throughout, including on ties. Only invariant names are allowed in the table of at most $h$ positions, where $h$ is fixed. This is the simultaneous-law comparator of that reduction. Its linear form may use every name. The genuine reader in the implication still has all $h$ inputs unrestricted.

For such a cut $A$ write $`p_a(A)`$ for its separation bit at valid key $a$, independent of the old representative. Write $`p(A)`$ for its uniform average on $V$ and $`p_z(A)`$ for the average on the valid keys of one root. Extend linearly to distributions of cuts. In signed comparisons using denominator $`m^{26}`$ and writing zero at failed distinctness, the unweighted signed mean is

```math
           (|V|/m^{26})(1-2p(A)).
```

Use a fixed integer $`s_0\ge0`$. Mark **any** at most $`s_0`$ valid keys. The following are allowed.

* Prescribe any binary response vector on these keys and require every cut to realize it.
* Or allow mixtures with specified lower or upper bounds on the separation probabilities there, including using those keys directly as tests in the objective.

The marks are **proposed addresses in the public table**, without advice identifying a genuine one. All results are simultaneous over these choices. In particular they can be optimized over for fixed $`s_0`$.

## Allowed changes of distribution

For any diagonal mask $P$ let

```math
      W(P)=\frac1L\sum_{i=1}^M\min(a_i,L-a_i),
```

where $`a_i`$ is its site count in group $i$. Here $`512k\le M\lt1024k`$ and $`L=d/M=\Theta(k)`$. The change $v$ at a valid key reveals the counts $`j_i`$ of the actual hits by group. The group parities of $v$ give the distinct root name $`J_z`$. Define $`q_P(z)`$ as the average of $`(-1)^{P\cdot v}`$ on permuting $P$ uniformly inside each group. It depends only on the counts of $P$ and $`j_i`$, and is computable by multiplying the means of signs sampled without replacement from the individual groups. For a whole-group mask this is its actual sign.

Fix constants $`C,D\ge1`$. Allow any nonnegative root weights of the form

```math
     w_z=1+\sum_{P:\ W(P)\le D} c_P q_P(z),
             \qquad c_P\ge0,\quad\sum_P c_P\le C.                    \qquad (1)
```

Keep one representative for each profile of counts. There are polynomially many profiles by the [bounded minority count](a-polynomial-choice-at-the-best-fresh-address-score.md#actual-selection). Normalize on $V$ and denote the resulting success average by $`p_w`$. We allow mixing this test with an arbitrary root test,

```math
                    (1-\delta)p_w+\delta p_z,\qquad
                 0\le \delta\le c_h\sigma,                            \qquad (2)
```

where $`c_h\gt0`$ is sufficiently small depending only on the fixed parameters. In particular the ordinary fresh mean, using $`w=1,\delta=0`$, is included. Mixing tests is permitted. For computation take rational parameters of polynomial bit size.

Taking $`w=1+\chi`$ for a whole-group character concentrates fully on its failures. Intersections of any bounded number of such events are included by expanding the product, with a corresponding constant $C$. The coefficients have one sign. This constraint will allow a uniform comparison to a pure diagonal strategy **at the same distribution**.

**Claim.** There is one polynomial list of physical invariant corrected cuts for the chosen marked keys. Against any tests (1)–(2), or their mixtures, optimizing over this list instead of all cuts loses at most $`m^{-12}`$ in success at large sizes. The claim holds separately for each prescribed binary response vector. The list works for maximin against the entire family as well. The marked-key constraints themselves are kept exactly. If a mixed strategy is returned by a linear program we refer to its rational distribution. With ordinary bounded fair coins the payoffs can be rounded to inverse-polynomial precision.

Here and below the assertions concern additive estimates over this draw. Contrast [the earlier optimum](a-polynomial-choice-at-the-best-fresh-address-score.md), which gets a tighter precision for the pure parity alone and an $`O_h(\sigma/k)`$ allowance for a correction. We use its proof of the exponential saving on high minority profiles. We also use the [relative bound for each fixed correction](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines) and the [reduction at fixed measurements](when-renaming-only-the-old-clauses-recovers-the-word.md). The main additional issue is that independently replacing the different sections of a parity by individual Fourier masks can lose the response of the chosen pair.

## Prescribing a short list costs little at this scale

With probability tending to one, **every** set of at most $`c k`$ diagonal changes on distinct measured keys is linearly independent, for an absolute $`c\gt0`$. This also holds for keys discarded by the validity test, using their generated toggle. To see this, require every root to have at least $k$ occupied groups by the [ordinary occupancy calculation](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). For a fixed set of $`s\le ck`$ distinct measured keys, leave one low site unexposed per occupied group at each key. These are independent uniform in the indicated groups by the fresh low interpolation, also when multiple keys have the same root.

If $t$ sites are left in one group, where $`1\le t\le s`$, the probability that their binary sum of unit vectors equals a specified vector is at most

```math
                  ((s+1)/L)^{t/2}.
```

For even $t$ the largest probability is at zero. This follows by the Fourier expansion of the walk, with coefficients that are even powers. Pairing positions at a return gives the bound. For odd $t$ use the same expansion with absolute values and Cauchy–Schwarz between powers $`t-1`$ and $`t+1`$. The total number of unexposed sites is at least $`ks`$. Union bounding over at most $`m^{26s}`$ choices costs at most

```math
              \sum_{1\le s\le ck} m^{26s} ((s+1)/L)^{ks/2}=o(1)
```

for instance at $`c=2^{-72}`$, since $`L\ge k/1024`$. Conditioned on this property, any requested changes to the **answers** at those keys can be implemented by adding at most $s$ individual diagonals to the cut, by selecting pivot columns. This is a statement about proposed keys. It gives no procedure identifying the key of the old word.

Here is the objective cost. We use negative signs to reward separation, retaining the indicator of distinctness. Let $`B(R)`$ be the signed mean of a pure parity and $`A(R,J)`$ the signed mean after adding the selected Boolean table, with the denominator $`m^{26}`$. The [relative estimate](charging-a-correction-against-the-same-printed-parity.md) is

```math
                  |A(R,J)-B(R)|\le C_h'(|B(R)|+\sigma)/k.              \qquad (3)
```

For use here it applies on the erased table. Choose an old representative per key using just the early measurements. This is fixed per key before the late draw, so the same proof with the same support count applies, allowing all the representatives needed here without an additional union. Invariant names have the required values independently of which representative was used.

To see how (3) survives (1), write $`R+P`$ for adding a diagonal mask to a parity. The weighted signed numerator before normalizing the mass is

```math
                B(R)+\sum_P c_P\,\mathbb E_\pi B(R+\pi P),
```

with $`\pi`$ uniform within groups, and similarly with the same table in the corrected expression. The identity is exact on the actual data because we keep the indicator. Every pure $B$ is bounded below by $`-O(\sigma)`$ by [the pure comparison](a-polynomial-choice-at-the-best-fresh-address-score.md#only-a-bounded-total-minority-can-optimize). Thus the mass, the same combination with the zero parity in place of $R$, is bounded below by a constant. It is bounded above by $`1+C`$. By nonnegativity of the coefficients, the sum of the **absolute values** with the same weights is at most the signed combination plus $`O_C(\sigma)`$. This proves (3) also for normalized weighted signed means $`A_w,B_w`$, with a constant depending on $`C,h`$. It holds for any probability mixture of the normalized weights by the same argument.

In particular when starting at a near-optimal fresh cut, the pure signed score is $`O_h(\sigma)`$ in absolute value. Indeed an independent fair parity already gets mean zero, and (3) together with the pure lower bound implies the assertion for any corrected signed score at most $`O_h(\sigma)`$. For a single added diagonal apply (3) with one position to the two pure parities. Iteration gives a bound on the absolute pure mean plus $`\sigma`$ growing at most by a factor $`(1+C_1'/k)^s`$, increasing constants for weighting. Apply (3) at the beginning and end. Prescribing any $`1\le s\le ck`$ answers therefore costs at most $`O_{C,h}(s\sigma/k)`$ in fresh success for the given mixture of normalized weights. No enumeration of low masks is needed for the pivot step. The sharper additive optimization below uses **constant** $`s_0`$.

## Accuracy needed from the low comparison

We describe the single event used for all the subsequent restrictions. Recover the measured keys and groups by [the public procedure](a-polynomial-choice-at-the-best-fresh-address-score.md#actual-selection). Cells adjacent to two diagonal sites in the [pair incidence graph](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses) are the corresponding off-diagonal cells. For the argument use unsigned latent bits. If needed for reconstructing individual directions, all unsigned diagonal values can be identified in the erased table. For any two distinct sites their four possible bit pairs occur among the valid first endpoints, with high probability. Indeed distinctness has constant mass, and conditionally on all hit data the independent initial latent polynomials have independent uniform bits through pairs of addresses. Excluding zero endpoints on all measured keys costs $`O(m^{26}2^{-d})`$. The unique exceptional entry of the signed AND table at those two sites identifies the two positive polarities. Using both endpoint orders only adds observations. The coefficients of an array parity are unaffected by complementing individual physical names, since a constant cancels.

We need uniform low errors on the following tests.

1. On a fixed root take the fresh low average over uniform suffixes, scoring zero at failed distinctness. The error in a signed mean is at most $`O_h(k^6m^{-12})`$.
2. On the whole table, including the multiplier $`q_P(z)`$ for any profile in (1) or no multiplier, it is at most $`O_h(k^6m^{-13})`$.

For both use [the low freeze](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) for each support. With at most $`4h`$ visible sites, the initial bits there are held fixed at a given point, together with inspected private polynomials. All remaining randomness enters via evaluations of the remaining polynomials and the conditional share rule. The support-dependent freeze is independent of the high data. Given both, the tests use independent values through $`2k^4`$ points, with respective sample counts $`m^{24}`$ and $`m^{26}`$. The deterministic multipliers have magnitude at most one. The elementary even moment estimate gives failure $`\exp(-\Omega(k^4\log k))`$ per test. Union over $`2^{O_h(k^4)}`$ choices including all the array parities, supports, tables, roots, profiles and constant-size visible supersets. Integrate each support's own freeze. The same estimates apply with no correction, and with one fixed common site set retained in the freeze while the linear parity is changed. This last uniformity matters below.

Every root has a valid fraction at least $`m^{-1/2}`$ eventually on the good event. Indeed the maximum high occupancy anywhere is $`O(k/\log k)`$ except with probability tending to zero, by union bounding $`m^2 M(\mathrm e r/(M t))^t`$ with $`t=\lceil 10k/\log k\rceil`$ and natural logarithms. Hence

```math
                \prod_i\frac{(L)_{j_i}}{L^{j_i}}
                       \ge \exp(-O(k/\log k)),
```

where $`(L)_j`$ is a falling factorial. Apply the first low estimate to the zero parity. Normalizing by the **actual** valid masses, (1)–(2) consequently have uniform comparison errors at most

```math
           O_{C,h}(k^6 m^{-13}+\sigma\,m^{1/2} k^6 m^{-12})
                        =o(m^{-12}).                                 \qquad (4)
```

The second term accounts for arbitrary choice of one root. We do not claim this tolerance for the unscaled worst root by itself.

## Keeping a small part of the exterior quadratic

Fix a packet and include all its visible sites in $U$, with $`q=|U|\le 4h`$. The linear part of a cut gives a quadratic sign on the latent endpoint. Write its exponent in the visible bits $`\alpha`$ and the other bits $x$ as

```math
          Q(x)+\ell(x)+P_\alpha(x)+c(\alpha).                         \qquad (5)
```

Here $Q$ is quadratic, $`\ell`$ linear, $`P_\alpha`$ a linear form depending linearly on $`\alpha`$, and $c$ has degree at most two. The Boolean table is still separate. In the fresh low comparison, given $`\alpha`$, the full change and the ordered visible hits, its conditional contribution is independent of the uniform outside string $x$. It is permitted to depend on the root, suffix and frozen data. The only sign average that (5) must supply is the product at $`(\alpha,x)`$ and $`(\beta,x+d')`$ averaged over $x$, for any change $`(\alpha+\beta,d')`$. We need **also** the original product at the actual endpoints of each marked pair.

Let $B$ be the alternating polar map of $Q$, from the exterior space to the space of linear forms on it. Put $`H=\mathrm{im}\,B`$. It has the nonsingular alternating pairing

```math
                 \omega(Bu,Bv)=(Bu)(v).
```

Indeed the radical of the original form is exactly $`\ker B`$ and the evaluation does not depend on the lifts. In $H$ take a nondegenerate subspace $`H_0`$ containing

```math
    \mathrm{span}\{B d'_i:i\text{ marked}\}
             +\big(\mathrm{span}\{P_\alpha\}\cap H\big),              \qquad (6)
```

where $`d'_i`$ are the exterior changes. We can arrange $`\dim H_0\le2(s_0+q)`$. While an included vector is still needed, project it to the current orthogonal complement, pair its nonzero projection with a partner of pairing one, and split off their plane. Each step increases the dimension of the part of (6) already covered by at least one. Write $`H=H_0\perp H_1`$.

For each part form $`Q_i`$ by summing the products of the two linear-form coordinates in each pair of a symplectic basis. The sum $`Q_0+Q_1`$ has polar map $B$, since the coefficient of each member of a basis pair in $`Bx`$ is the value of its partner at $x$. Absorb the remaining affine difference into $`\ell,c`$. **Replace $`Q_1`$ by a single uniform linear form $`W\in H_1`$, the same at every point and on both visible sections.**

* On each marked change $`d'_i`$, all forms of $`H_1`$ vanish by (6). Both the old and new residual products are one, so **every** replacement preserves the actual response, including the table and the originally selected endpoint values.
* On an arbitrary change annihilating $`H_1`$ the same argument works. Otherwise the replacement product averages to zero over $W$. The old residual derivative has a nonzero linear part in $`H_1`$. The kept product depends on $x$ only through $`H_0`$ and the $`P_\alpha`$ terms, since $`\ell`$ contributes a scalar depending on the change. By (6), $`H_1`$ has trivial intersection with $`H_0+\mathrm{span}\{P_\alpha\}`$. There is a translation of $x$ flipping that nonzero derivative and fixing all those kept forms. Hence the old product also averages to zero.

This proves exact matching of every section average after mixing the replacements. By (4) it preserves the objectives under consideration to $`o(m^{-12})`$ on the print. In particular, for any one weighted objective and any prescribed response vector, some replacement is at least as good within that error. The argument **does not** require learning the support of an unknown optimal parity. It gives a restricted candidate form containing a near-optimizer. For a fixed cut the same replacement distribution works simultaneously in the comparison of means.

## Why only a bounded total minority is needed

We justify this restriction for any probability mixture of objectives (2). First omit the $`\delta`$ terms. Write $`A',B'`$ for the resulting weighted signed means, normalized on valid keys. Use $`B'_P`$ for a diagonal mask. Because $`W(P+P')\ge W(P)-W(P')`$ and within-group permutations preserve $W$, [the exponential saving on minority bins](a-polynomial-choice-at-the-best-fresh-address-score.md#only-a-bounded-total-minority-can-optimize) gives, for any fixed $`\gamma\gt0`$, a constant $`W_*`$ such that

```math
                        W(P)\gt W_*\quad\Longrightarrow\quad
                          -B'_P\le\gamma\sigma.                       \qquad (7)
```

In detail, each unweighted term in the expansion of a weighted numerator uses a mask of minority at least $`W(P)-D`$. Beyond a sufficiently large constant the high remainder on each bin is bounded by a constant times $`\sigma\exp(-\kappa W(P)/4)+o(\sigma)`$, with constants absorbing $D$. The unweighted ideal signed mean is at least $`-o(\sigma)`$. The coefficients are nonnegative and sum to at most $`1+C`$ including the original term, and the normalizing mass stays bounded below. No orientation cost is paid for the within-group permutations. This proves (7).

Let $`\Lambda'=\max_P(-B'_P)`$. The public calibrated law gives $`\Lambda'\ge a_*\sigma`$ for a fixed $`a_*\gt0`$, since it works on every valid pair. For a pure linear part with sign $f$ on latent strings,

```math
                   B'=\sum_P\widehat f(P)^2 B'_P + o(m^{-12}).         \qquad (8)
```

This follows by averaging the product of the two signs over the uniform initial latent vector at each fixed change, without the table freeze, then applying (4) to every parity on both sides. The coefficients in (8) sum to one. In particular $`\Lambda'=O_{C}(\sigma)`$ by the ordinary estimate and the same weighted expansion.

Take a maximizing corrected cut for the given objective and the given responses at the marked keys. Replace it as above and keep a best component. Compare with the best diagonal for the unperturbed weighted mean, amended to meet the marks by the pivot argument. That competitor loses at most $`O_{C,h,s_0}(\sigma/k)`$ in the unperturbed comparison. A mixture of root perturbations of mass at most $`\delta_*`$ changes signed means by at most $`2\delta_*`$. Consequently

```math
                   -A'\ge\Lambda'-4\delta_*-O_{C,h,s_0}(\sigma/k).
```

For a sufficiently small $`c_h`$ and $`\delta_*\le c_h\sigma`$, this implies $`|B'|=O_{C,h,s_0}(\sigma)`$ by (3) and (8). Replacing $`A'`$ by $`B'`$ on the left therefore only increases the allowed error by $`O_{C,h,s_0}(\sigma/k)`$.

After replacement the outside sign at any fixed $`\alpha`$ has Walsh support the whole coset

```math
                     \ell+W+P_\alpha+H_0,
```

with equal squared weights $`2^{-\dim H_0}`$. For each symplectic pair this is just the four coefficients of $`(-1)^{uv}`$, each of magnitude one half. The pairs use independent linear coordinates. For any one occurring outside mask, the total squared mass in (8) of its extensions across $U$ is at least

```math
                  2^{-q-\dim H_0}\ge 2^{-12h-2s_0}=\lambda_0
```

by Parseval over the visible coordinates. If its zero extension has $`W(P)\gt W_*+q/L`$, all these extensions fail (7)'s size cutoff. Take $`\gamma=a_*/2`$. Their loss in (8) relative to $`\Lambda'`$ is at least $`\lambda_0 a_*\sigma/2`$. This contradicts the last bounds when $`4c_h\lt\lambda_0 a_*/4`$ and $k$ is sufficiently large. The same notation $W$ has denoted the sampled linear form and, with an argument, the minority statistic.

Thus every occurring outside mask has bounded total minority. In particular this holds for $`\ell+W`$, and differencing two such masks gives bounded total minority also for each basis member of $`H_0`$ and each coefficient of $`P_\alpha`$. These conclusions concern a near-optimizing component. They would be unjustified for an arbitrary cut solely from its bounded number of table inputs.

## Selecting a list on the signed clauses

Enumerate all invariant packets, their Boolean tables and candidate visible supersets of size at most $`4h`$. This includes the true visible set needed in the preceding proof. For each choice enumerate a form (5) on the array. The outside quadratic is a sum of at most $`s_0+q`$ products of linear forms. There is also one outside linear form, $q$ possible couplings to visible bits, and an arbitrary visible quadratic. We may include additional candidates that are not in a symplectic basis, since these also give legal parities. Indeed every product of linear forms expands into actual array cells with the diagonal used for squares.

Use a **joint label** at each exterior site, listing membership in all the linear masks just described. There are constantly many bits per label. For each bit and each group store the majority orientation of the corresponding zero-extended mask. These orientations have $`2^{O_{h,s_0}(k)}`$ possibilities. The total number of outside sites disagreeing in any bit with the group label is $`O_{C,D,h,s_0}(L)=O_{C,D,h,s_0}(k)`$. Split each group's outside sites by their bits at **both endpoints** of each marked key. For every group, part and exceptional label, record just the count of sites carrying that label. Fill all other sites with the group label. The number of counters and their total are both $`O_{C,D,h,s_0}(k)`$. Weak compositions therefore give only $`2^{O_{C,D,h,s_0}(k)}`$ possibilities. Reject impossible counts, and assign the rest canonically in physical order. The constants in the caps can be any sufficiently large integers fixed from the estimates. They do not vary with the input.

This last permutation preserves the exact marked responses, since the exterior bits of each marked endpoint are fixed by it. It preserves all ideal low averages as well. At each root the low law is invariant under permuting sites inside groups off the visible set. The conditional correction sees only visible data, the root, the suffix, and ordered hits to the visible sites. All profile labels must be permuted **together** for this reasoning. By (4), the actual weighted error incurred is $`o(m^{-12})`$. We have proved the best-response claim. The tolerance includes the first mixture replacement and this second approximation. Any guess of a visible set that missed an internal dependency still supplies only legal cuts, and we score all of them on the actual erased table.

A mixture of the tests has the form of a mixture of normalized (1) and a root mass bounded as in (2). The comparison proof was uniform for every such mixture. For a maximum of a minimum of these tests, fix the probabilities assigned by a strategy to each binary signature on the marks. Against each opposing mixture maximize separately within each signature. The payoff loss in their weighted sum is still at most $`m^{-12}`$. Ordinary finite minimax, or linear programming duality, then gives the same bound in the common strategy problem with these probabilities fixed. Optimizing over allowed signature probabilities preserves it. In particular direct tests on the marks are unchanged for fixed signature probabilities.

All optimizations of the stated linear type have polynomial formulations. To normalize (1), use a variable $`b_0`$ multiplying the constant term and variables $`b_P`$ multiplying the profile columns, with $`b_P\ge0`$, $`\sum b_P\le Cb_0`$, nonnegative rows and total mass one on $V$. These constraints describe the normalized distributions exactly. For the root perturbation take the convex hull with distributions using the maximum allowed perturbation, by nonnegative scaling of this system and the root simplex. Dualize the inner linear optimization. Scores and counts on the signed table are rational with polynomial bit lengths. Use fixed polynomial caps also on the acquisition tests, enumeration and optimization, with a default cut or failure on malformed inputs. This does not require testing whether the probabilistic estimates apply to a supplied instance.

## Use on the genuine pair

Without mandatory responses on the marks let $U$ be the computed maximum of the minimum over the chosen opposing tests. The unrestricted simultaneous invariant value $`G_h`$ is at most $`U+m^{-12}`$, since an average cannot be below the worst point. This upper bound also holds if the opponent can select any one of the marked keys as an additional test. It need not hold with arbitrary imposed binary responses. Taking the minimum over polynomially many such upper bounds is valid on the same high-probability event.

For example, suppose the genuine reader guarantees success at least $`U+3m^{-12}`$ on all large promised inputs with this public calculation, including the old-clause orbit. Use the [permutation test](when-renaming-only-the-old-clauses-recovers-the-word.md#fixed-data-and-conclusion) with floor $`U+3m^{-12}`$ on this fixed part and tolerance $`m^{-12}`$. Its common-law alternative is impossible. The floor is constant over the orbit. Good fixed parts occur with probability tending to one for each old formula, and the initial valid fraction is bounded below. This suffices for $`\mathrm{NP}=\mathrm{RP}`$ by isolation and verified search. This reasoning uses a promise of **actual** success. Simply outperforming another procedure in a list of paid tests has no such implication. There is no assumption of a genuine score on unpromised prints used as a signed difference at this small tolerance.

One complementary statement holds with $`h=0`$ or $1$, no marked requirements, $`w=1`$, and a root perturbation of fixed allowed positive mass $`\delta`$. In this case the computed mixture gives an actual common parity law with worst valid-key success at least

```math
                F_{\rm list} - \frac{F_{\rm list}-U+o(m^{-12})}{\delta},
```

where $`F_{\rm list}`$ is the best uniform success on the same list. Use the construction with no visible sites or marked directions, so the cuts on the list are diagonal. One input can always be absorbed into parity. Uniformly permute their masks within groups. The result at each valid address is the ideal conditional mean on its root. It is within $`O(k^6m^{-12+1/2})`$ of the previous empirical valid mean there by the per-root low estimate and the same mass bound, including the error for distinctness alone. The fresh average before this change was at most $`F_{\rm list}`$. Solve (2) for the minimum root success. The displayed error absorbs the permutation comparison after multiplication by $`\delta`$. Uniform sampling within groups can use polynomially many fair bits to smaller error by ordinary bounded rejection. For corrections, this averaging step can move a private dependency of the table. We make no such worst-key conclusion then.

The main computation uses only certain changes of weights. It does **not** compute the unrestricted every-key game. Also, although support up to a small linear multiple of $k$ can be amended with little cost, the fixed-exception enumeration grows with the number of prescribed points. These are distinct statements.

## Checks

[The experiment](../experiments/retaining_a_chosen_signed_response_while_pricing_the_fresh_cut.py) and [three Lean lemmas](../lean/RetainingExceptionsInAnExteriorAverage.lean) are at `9773bfc25`. Small singular and nonsingular tests check 15,344 exterior derivative averages in 111 cases, 44 with a nontrivial replacement. On the old reduced eight-root layout the check uses one visible bit and three exterior pairs. The first exterior pair is needed at a specified difference. The second interacts with the visible bit. The remaining pair is replaced. All 512 conditional means agree. Dropping the first as well still preserves these means. Dropping the second instead loses four of them.

On 4,614,867 signed clauses the program varies the signs of only the old padded units and verifies both words at each of eight different roots. The correction is the product of one actual diagonal bit and a common physical bit. On root one the original answer and the retained answer are one. Dropping the point requirement gives success $`1/2`$. On root five the analogous loss is from dropping the coupling. The unmarked root four changes from zero to $`1/2`$ under the retained construction. These are checks of the matching and its limits using the generating chart. The small layout does not satisfy the asymptotic concentration requirements.

A clean archive reproduced the signed and derivative checks. Lean 4.19 with trust zero checks cancellation by a flipping permutation, the two cases for equality of averages and pointwise preservation on a motion annihilating the omitted forms. Only `propext`, `Classical.choice` and `Quot.sound` were reported. The construction of the subspaces, probability estimates, linear programs and conditional class implication are mathematical arguments outside those Lean checks.
