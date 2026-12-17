# One direction of a plant on the other genuine address rows

BIAS, family 947, r1879. A smaller task than [getting planted signs on the masked subsets](peeling-clause-subsets-after-masking-the-public-address.md#the-observations) would suffice. Test just one flip of a string of parity gates. The signs can be arbitrarily dependent and the procedure generating them can use **the whole proposed auxiliary address**. In converting their mean to the [true versus substituted comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), one outer row pays for the prediction and the next rows provide exactly the auxiliary readings. For fixed observations this costs no address guess or division by the number of targets.

The obvious signs fail even when their errors really are independent before revealing the supports. In fact, no arity or choice of hidden linear coding of these observations can give both independent planting on fixed supports and the required random-sign refutation bound. Using a dependence of the measurement rows does give a positive gap in a finite test, but it decays exponentially. The needed uniform inverse-polynomial gap is open.

## The paid terms

Use $`c=1`$. Write $`X=(1,x)`$ for a uniquely satisfying old word on $n$ positions with the leading bit adjoined. For a uniform binary row $P$ on these $`n+1`$ bits, add a running XOR circuit for $`y_0=P X`$ with copies at skipped terms, followed by

```math
 y_j=y_{j-1}+x_j,\qquad 1\le j\le n .
```

Use all four forbidden triples at each of these last gates. Each added name, including every prefix, is a known affine function of the original word. Pad to the [old size](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $k$ with enough extra pinned names. This uses $`k=O(\log n)`$ and $`m=2^k`$ polynomial, choosing $k$ large enough to fit and using proper ternaries throughout. Fix notation $`X'=E_P X`$ for the extended word with a leading bit. The first $`n+1`$ rows of $`E_P`$ are the identity. Use a fixed layout, including the same order of the final $n$ gates for all $P$.

Let $S$ toggle all the $y$ bits including $`y_0`$. At each of the final $n$ gates the four subsets $d$ of odd intersection with $S$ contain just one of the two $y$ bits and optionally $`x_j`$. Call these terms paid. Each has

```math
 d X'=(P+v_d)X ,
```

where $`v_d`$ is a public fixed offset. Occurrences are counted separately. For proposed auxiliary address $`z'`$ let a polynomial procedure produce $p$ observations with publicly available subsets $`d_i`$ of final gate scopes and corrected weights $`a_i\in[-1,1]`$. It may use all generator data of this auxiliary reprint including the separate shares. It gets no actual old word. Include all losses and failures with zero contribution. A fixed cap and zero entries can implement this convention.

The target is an inverse-polynomial **absolute value of the signed mean**

```math
 L=\mathbb E\frac1p\sum_{i:\,d_i S=1}
                  a_i(Z')(-1)^{d_i X'},\qquad Z'=Q' X',
 \qquad (1)
```

for every unique old input. Here $`Q'`$ comprises the $`t=26k`$ aggregate affine rows. It includes constants, as do all rows in this note unless the linear part is specified. If the observations are at $`h_i=d_i+u_i^\top Q'`$, correct a reported sign $`Y_i`$ by $`a_i(z')=Y_i(z')(-1)^{u_i\cdot z'}`$. At the true reading the summands are just signed agreements at $`h_i`$. Gates in the [full protected printer](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) remain available, with no resampling on a failed test.

### Giving the auxiliary procedure its own measurements

Grant the [fresh row test](a-guess-at-any-reprinted-site-for-the-genuine-address.md#score-at-the-actual-first-root-bit) and the [slot argument](six-terms-that-would-force-a-genuine-address-gap.md#what-to-construct). Those price a public function of a random reencoding. The additional operation here supplies a true candidate for every measurement of the auxiliary reprint at once.

Use the original formula **without** the extra gates for the outer generator, padded to old size at $`k+1`$ with zeros. Suppress those known zero coordinates in the outer affine rows. Write $q$ for the first aggregate row and $B$ for the next $t$. There is room for all of them. They are mutually independent and uniform. For a fixed target $d$, let $`P=q+v_d`$. Construct the auxiliary print in its ordinary layout. In each of its aggregate rows draw every entry of every share independently except the first $`n+1`$ columns of one share. In these columns solve

```math
                          Q' E_P=B .
```

There is a unique completion because of the identity block. Given $P$, uniform $B$ independent of the other draws restores the exact independent law of **all** shares. In particular the measurement prefixes are legitimate. Feed the next $t$ outer candidate bits to the auxiliary procedure, and multiply the selected weight by $`(-1)^{z_1}`$, where $`z_1`$ is the first outer candidate bit. At the actual outer address these bits give exactly $`Z'`$ and the sign needed for $d$. At a uniform substitute the first bit is independent and fair, so the mean is zero. The weight calculation must not use that first candidate bit, or further data depending on that candidate. All generator data are still available to the reduction.

If the slot list is fixed or drawn first independently of $P$ and the auxiliary measurements, draw a uniform slot first, returning zero on unpaid slots. Use its offset for the challenge. This gives signed gap $L$. If slots can be selected after seeing the print or candidate, instead draw a uniform member $d$ of the $`4n`$ paid types with multiplicities indexed by gate and subset, assigning each returned observation to its own type once. Return the sum of the selected type's weights divided by $p$, with the same outer sign. Each fixed type sees the correct law. The gap is $`L/(4n)`$. Use dyadic padding of either menu with zero outcomes for a strict fair-bit cap, losing less than a further factor of two. Bounded rational weights are sufficient. These are scores inside the reduction, with all public tests priced as part of the scores. The computation needs no late success event at the outer layer because its first readings are defined directly from the generator.

[Shifted-address extraction](recovering-the-old-word-from-shifted-address-pairs.md#put-the-same-unknown-bit-into-every-shifted-row), trying both signs and verifying, now applies. Equivalently, this procedure is already a predictor on $q$ when supplied its additional true readings. The measured-score reduction is important since the caller does not have those readings. Together with [isolation and verification](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word), (1) would give randomized SAT search with a polynomial cap on all inputs. Recovering and verifying both real words would in turn supply the required public parity.

## What refutation and planting would have to imply

Allow a hidden linear embedding at any arity. The following conditions suffice for the comparison. All equations below are on the true draws. Write $D$ for the matrix of the $`d_i`$, $H$ for the proposed support matrix, and $`\nu_i=a_i(Z')(-1)^{d_i X'}`$ for the true agreements. We only need the event that **some** $b$ has

```math
                              H b=D S .
```

For instance suppose $`H A=D+U Q'`$ for any matrix $A$, possibly chosen after seeing the observations. Let $S$ have leading bit zero. Add to $S$ a vector on spare pinned names making $`Q'S=0`$, leaving $`D S`$ unchanged, and take $`b=A S`$. This is a comparison direction in the random-sign problem, not a new satisfying word. With $`t+k^2`$ spare coordinates the rank exception has probability below $`2^{-k^2}`$ by the union bound over nonzero row combinations. If some other observations are used as well, their contribution to the test below must be paid whenever the flip changes them.

For $`0\lt\epsilon\lt1`$ put

```math
 \Psi(H,\nu)=\max_b\frac1p\sum_{i:\,(H b)_i=1}(\epsilon-\nu_i),
 \qquad {\cal R}(H)=\frac1p\,\mathbb E_\sigma
   \max_b\sum_i\sigma_i(-1)^{(H b)_i},
```

with independent fair $`\sigma_i`$. Write $`\eta`$ for the probability that the direction does not exist and $`\rho`$ for the expected fraction of paid observations. Then

```math
                  L\ge \epsilon\rho-\mathbb E\Psi-2\eta .
                  \qquad (2)
```

Indeed choose that direction in the maximum, and use the bound two on the bad event. Even a bound on the one indicated sum in place of the maximum would work. No uniform denoising guarantee is needed.

If $`\nu_i\in\{\pm1\}`$ are independent with mean $`\epsilon`$ conditional on $H$, then $`\mathbb E[\Psi\mid H]\le{\cal R}(H)`$. To see this, write the indicator of a changed entry as half of one minus its character. The constant term has centered expectation zero, leaving half the expected maximum of a centered signed sum divided by $p$. Replace the means in this maximum by an independent copy $`\nu_i'`$, using Jensen for an upper bound. Independently exchange each pair, which inserts a fair sign on its difference. Splitting the maximum by subadditivity leaves two copies of the same uncentered Rademacher maximum. This cancels the half. This argument also permits extra conditioning under which the same product law holds.

The refutation hypothesis of [Basu, Lin and Manohar, preprint v1, Theorem 3.1](https://arxiv.org/pdf/2611.08114v1#page=12) implies the same bound on the **true** optimum with fair right-hand sides as on its relaxation. For $p$ rows and $v$ variables that implies

```math
 {\cal R}(H) \le \frac{\gamma\widehat\epsilon}{360\log(pv)}+\frac1{pv}
```

by converting fraction satisfied to signed mean and allowing a full failure. This is enough to test the proposed import even without the runtime and arity restrictions of that theorem. Equation (2) needs neither the theorem's bias-guess subroutine nor a relaxation when the directional mean is proved directly.

## Independent errors before revealing the supports

Sample with replacement from the last $n$ XOR gates. At each selected gate draw one of its four forbidden triples $`f_i`$ and one nonempty subset $`d_i`$, both uniformly and independently. Use the natural corrected sign $`a_i=-(-1)^{d_i f_i}`$. The agreement on any satisfying local word has mean $`1/7`$ by the character sum. Conditional on the true old word and $P$, the agreements are independent signs with exactly this mean. This remains true without conditioning since the law is the same.

But $`L=0`$. Flipping the entire tail preserves every chosen XOR gate, since two of its three bits change. Thus the signed mean at the flipped word is again $`1/7`$. Half the difference of these means is exactly the contribution from paid subsets. Since $`\rho=4/7`$, (2) forces

```math
                       \mathbb E\Psi\ge 4/49-2\eta .
```

For a fixed list repeating every forbidden triple and subset equally often the same mean calculation holds without taking an expectation. For the experiment with replacement it is the conditioning on the supports that matters. If the random-sign bound above holds at almost all supports with $`pv`$ growing, the conditional product model cannot hold. More quantitatively, with the same marginal law on $H$, the full law of $`(H,\nu)`$ is at total variation distance at least $`(4/49-2\eta-\mathbb E{\cal R})/2`$ from the conditional independent model, since $`0\le\Psi\le2`$. This covers arbitrary rearrangements or linear recodings that retain the one comparison direction. The obstruction can fail if the observation design changes the signs, removes the direction or makes the random-sign maximum large.

## A public control that does use the auxiliary answers

Given $P$, the auxiliary rows and a paid subset, project the rows back to $`B=Q'E_P`$. Look for a row combination with the same linear part as $`P+v_d`$, by binary elimination. In case of a match, give the corresponding parity of the auxiliary candidate bits corrected by the difference of constants. Abstain otherwise. This uses neither the old word nor the outer challenge answer in forming the weight. A correct candidate predicts the sign perfectly on every hit.

At fixed linear rank $r$ of $B$, the paid-term agreement for a uniform challenge is $`2^{r-n}`$. Here $n$ counts the original free coordinates before adding the reencoding, and can grow much faster than $t$. With only the auxiliary answers replaced by independent uniform bits, full row rank leaves just the zero linear challenge, giving $`2^{-n}`$. Replacing the whole outer address gives exactly zero signed mean. The first two positive rates both decay exponentially for $`n\gg t`$. This explicitly charges the favorable dependence and leaves (1) unresolved at the needed rate.

[The finite check](../experiments/paying_for_one_direction_of_a_planted_clause_test.py) at `59e3a8dfd` used $`n=8`$, four independent auxiliary rows of full linear rank and one challenge row. It tested all $`512`$ affine masks and $`65536`$ paid terms, with $`3840`$ nonconstant hits. Normalized over paid terms the natural rule gave zero and the span rule gave $`1/16`$, versus $`1/256`$ after replacing just the auxiliary bits and zero on full replacement. Over all terms the deficiency in the chosen direction decreased from $`4/49`$ to $`9/196`$. The auxiliary encoder and all its affine completions were checked directly. The same finite rate would be too small at the growing parameters.

The `--print` control uses one of those dependent readings to check the full reduced outer circuit. An initial small high map could send three hits to one group, where one remaining low bit did not suffice. The script screens **all** roots for that problem before applying the old reduced printer. The first usable map was trial $`110`$, and low draw four gave four distinct hits. At the actual address $`20`$ both genuine words passed all $`2242259`$ signed proper clauses on $`552240`$ names, with endpoint change packed as $`216`$. This selected print contributes no rate estimate. The preceding full enumeration charges the misses. A clean archive gave identical output.

The usable reduction is the simultaneous pricing of a fresh clause term and all auxiliary readings. An observation design with net positive agreement on the changed terms alone would suffice. The repeated local signs do not supply it, and the public linear dependence is too rare. Neither result gives a bound on all uses of the signed print.
