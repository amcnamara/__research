# The price of improving a prescribed public advantage

December 16, 2026. BIAS, family 947, r1871.

Fix a positive rational $c$. Use exactly the [signed odd-power family](a-prescribed-public-advantage-without-a-known-word-or-address.md) and its promises, including full distance. A reader sees all the coefficients through the actual clauses and chooses
```math
                       R(X)=a\cdot X+\phi(X_J),\qquad |J|\le h .
```
Here $X$ denotes a **whole physical word**. The support $J$ can include any printed names. The algorithm can choose the dense parity, the support and the whole table together. Its own coins determine its answer, and its clock must be polynomial on all inputs. The number $h$ is any fixed constant, including zero. The [bounded evaluator version](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice) works by the same conversion on dummy words.

**Claim.** Write $`m=2^k`$, $`C=2^{3\lceil c\rceil+6}`$ and $`A=\lceil256 C(1+c)\rceil+10`$. Suppose such a uniform reader achieves success at least
```math
                       \frac12+k^{A+1}m^{-c}                         \qquad (1)
```
on the two actual satisfying assignments of **every** sufficiently large member. Then $`\mathrm{NP}=\mathrm{RP}`$. The earlier reader already achieves $`1/2+m^{-c}/8`$ without any hypothesis. Thus improving the exponent by any positive constant, uniformly on that class, would suffice for the search implication. The comparison leaves a power of the logarithm open. The large exponent $A$ is for a direct union bound.

The hypothesis does not require scoring well on any false exterior assignments. We compare against them **in the proof**. An arbitrary computation on the supplied gates which distinguishes the real setting is included. After deriving a consequence for unique search we recover the original signed reader, as explained below. No complexity class equality is concluded unconditionally.

## The two scores

Use the [source, sizes and affine chains](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with a fixed old unique word $x$ and any good core. Denote the odd-power chart here by $`B(z)`$ to keep it distinct from the physical word. There are $`b=\lfloor 2ck\rfloor`$ bits in $z$ and $`l=\lceil 8(c+2)k\rceil`$ masked suffix bits. Every measurement on $`(1,x)`$ in their separate chains is independent uniform. Keep the address change and basis, lengths, all occurrences and the signing fixed before choosing the late coefficients. For the reduction even one such choice is sufficient. The full layout is independent of the late coefficient values, including when some coefficients vanish. Use the [specified late law](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). Write $H$ for the high index function of $z$. It consists of $`r=2k`$ labels in an alphabet of size $`M\in[Ck,2Ck)`$. The low alphabet size is $`L=d/M`$ where $`k^2\le d\lt2k^2`$.

Use the score
```math
           S={\bf1}_E(-1)^{R(X)+R(Y)}
```
where $E$ requires all $r$ full index labels to be distinct, and $`X,Y`$ are obtained by evaluating the two readings of the array. Use the same convention on illegal pairs and arbitrary off-promise calls. A malformed output can be replaced by a fixed parity. In particular dormant and shorter calls take time and receive zero score. Write $`p_*=(d)_r/d^r=\Omega(1)`$. The actual score satisfies
```math
          \mathbb E S_{\rm act}\le -2p_* k^{A+1}m^{-c}+O_c(m^{-c-3}+2^{1-d}).            \qquad (2)
```
Indeed $`\Pr(E)=p_*`$. Losing one of the first two family premises has the stated unconditional cost, and a zero endpoint at a distinct list costs at most $`2^{1-d}`$. On all other draws with $E$ apply (1) pointwise. There is no rejection sampling on the premises.

For every possible $J$ reserve one of the $`s+2`$ private measurement chains in each of the $`b+l`$ bits. Avoid every chain with an internal name, its answer or a copy among $J$. This is possible for sufficiently large $k$. Use a predetermined reservation depending on $J$ and the wiring alone. For the synthetic score replace each reserved answer by a fresh fair bit, **only in the evaluation**, and recompute all downstream sums, odd powers, constraint auxiliaries, addresses and late readings. Keep the input to the reader and its chosen cut unchanged. Inconsistent replaced chains need not satisfy their clauses.

For fixed $J$ and early data these evaluations run uniformly over $`2^{b+l}`$ points $`(z,y)`$, with $y$ the first $l$ suffix bits and the remaining suffix zero. At a given point all selected early positions are fixed independently of the late choices. We will prove, even with the adaptive choice of the entire output,
```math
             \mathbb E S_{\rm syn}\ge -O_{c,h}(k^A m^{-c}).         \qquad (3)
```

## First average the low labels

Here is the elementary moment estimate used twice. For $N$ centered real variables, independent through an even number $t$ and bounded in absolute value by two, the probability that their average exceeds $`\epsilon`$ in absolute value is at most
```math
                  \left(\frac{2t}{\epsilon\sqrt N}\right)^t .       \qquad (4)
```
Expand the moment. Terms with a singleton vanish. At most $`t^t N^{t/2}`$ tuples remain by grouping equal indices. The variables need not have identical distributions. This is a bounded independence calculation. For comparison [Alrabiah, Goodman, Mosheiff and Ribeiro, version 2, Theorem 1 proof, p. 17](https://arxiv.org/pdf/2405.10297#page=17) use the moment of the bias of a random low-degree polynomial, reducing to parity dependencies on sampled points. Our high labels use the usual BCH independence directly. The issue is how many **functions of a vector of labels** must be controlled after exposing intermediate gates.

Fix a proposed $J$. Mark the latent sites touched by those positions as in [the protected gate comparison](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#information-available-in-an-actual-printed-gate). Enlarge the set to $U$ of size $`q=4h`$. There are no passive blocks. Write $`\alpha`$ for the initial bits in $U$ and $`\xi`$ for the remaining bits. A comparison of two array cells can use four vertices. A change, equality result or its final share summation uses one. Include any initial sites used by inspected latent gates. This accounts for copies as well.

Freeze the initial polynomials at $U$, and whole polynomials with inspected field intermediates, including pads. For each step mark all rows attached to inspected internal protected computations. At most two per inspection are needed. With $`2s+3`$ shares we can choose an unmarked row as the dependent row for each **high** share sum. This preserves the joint law since it was uniform under the sum constraint. The freeze is independent of $H$. Do not freeze low sums. The selector can be fixed throughout.

For fixed $J$, freeze and $H$, at a single address we have the following facts.

* The vector $`\alpha`$ is fixed. The vector $`\xi`$ is fresh uniform, independent of the low labels and of the table's other data. The low labels of all steps are independent uniform, since each bit has an unfrozen row.
* Given the full list, the conditional mean of the sign from the correction table is a number $`\eta`$ in $`[-1,1]`$ independent of $`\xi`$. It can depend on $`(z,y)`$, the freeze, all the specified early values and the **ordered hits to $U$**, including which steps hit which sites. It has no other dependence on the full list or $H$. If no site of $U$ changes, the sign is one.

For the second fact use [the share bijection with one unmarked row](how-to-hide-one-walk-step-on-the-actual-public-positions.md#one-unseen-row) and [the frozen observation calculation](a-perfect-public-cut-when-all-affine-address-tests-leave-every-input.md#a-small-side-channel-for-each-hit-pattern). Conditional on the aggregates at this address, the unmarked shares can impose them. Change the final share contribution in an unmarked row, compensating the other product rows by fresh incident pads. All inspected internal products and inspected prefixes of the final sums are preserved when the decoded results at inspected vertices are unchanged. This works also on the low bits after conditioning on their labels. The whole high polynomial constraint affects this operation at the point only through its prescribed value. No intermediate of its dependent share was inspected. The proof compares conditional distributions for a fixed support. It would fail if one leaked even a low bit directly from the aggregate.

The mean just described also controls the **realized** average over $y$ for each fixed $z$. Indeed the addresses are all distinct by the inclusion of $y$ and the invertible address change. Once $H$ and the freeze are fixed, each remaining score uses independent field polynomials only through their final letters at the point. All common terms of the ordinary parity cancel. The values are independent through $`K=2k^5`$ distinct addresses by interpolation, including when the high indices repeat. Apply (4) with
```math
               t=2k^4,\qquad N=2^l,\qquad \tau=k^6 2^{-l/2}.
```
The union over $`2^{O_h(k^4)}`$ choices costs failure $`\exp(-\Omega(k^4\log k))`$. These choices include $z$, supports, all tables and all ordinary masks on the $`d(d+1)/2`$ array cells. Integrate the bounds for the support-dependent freezes. Also apply (4) before freezing to each indicator of a particular visible initial string $`\alpha`$ at fixed $z$. The realized frequency over $y$ differs from $`2^{-q}`$ by at most $`\tau`$ simultaneously, with the same failure order. This last comparison uses the original independent initial polynomials.

## Then average the high labels without paying for every parity

Fix $J$, its freeze and the correction table. Write $`V(v)`$ for the upper triangle of $`vv^{\mathsf T}`$ and $`f_\alpha(\xi)`$ for the sign of the ordinary parity restricted to $`V(\alpha,\xi)`$, putting the positions back in their proper order. Any fixed polarity offsets cancel. Let
```math
      g_\alpha(P)=\mathbb E_\xi f_\alpha(\xi)(-1)^{P\cdot\xi}, \qquad \sum_P g_\alpha(P)^2=1.
```
Write $`(u,v)`$ for the current change inside and outside $U$. Uniform averaging over $`\xi`$ gives
```math
 \mathbb E_\xi f_\alpha(\xi) f_{\alpha+u}(\xi+v) =\sum_P g_\alpha(P)g_{\alpha+u}(P)(-1)^{P\cdot v}.
```
There is no restriction on the Fourier degrees of these signs.

For a possible high list $I$ define the coefficient
```math
 F_{z,\alpha,u,P}(I)= \mathbb E_{y,\,\mathrm{low}}\left[ {\bf1}_E {\bf1}_{\alpha(z,y)=\alpha}{\bf1}_{\mathrm{change\ on\ } U\,=\,u} \eta\,(-1)^{P\cdot v}\right].                               \qquad (5)
```
In (5), use fresh uniform low labels with $I$ and the previously identified conditional mean $`\eta`$. Thus each coefficient lies in $`[-1,1]`$. Its function of $I$ is fixed before drawing the high matrix. Accounting for the first concentration error, we need
```math
    \sum_{\alpha,u,P}g_\alpha(P)g_{\alpha+u}(P) \mathbb E_z F_{z,\alpha,u,P}(H(z)).
```
The expectation in (5) includes the point's hit pattern. No conditioning on a rare pattern appears in the subsequent error bounds.

For fixed $z$, the coefficient depends on $P$ only through the number of selected sites **in each high group**, among the sites outside $U$. Indeed any permutation of low labels within each group fixing all sites of $U$ preserves the fresh low distribution, the distinctness event, every ordered visible hit and hence the conditional correction mean. It sends the outside change to its permuted vector. Any two such $P$ with the same counts are related by these permutations. There are therefore at most $`(L+1)^M`$ coefficient profiles for all outside characters, using the same indexing for every $z$. This saving is needed because only order $k$ independence is available at the high step.

Take a fresh uniform list $I$ of high labels. The actual vectors $`H(z)`$ are independent through $T$ points. Thus (4) applies to
```math
           F_{z,\alpha,u,P}(H(z))-\mathbb E_I F_{z,\alpha,u,P}(I)
```
with $`t=T`$, $`N=2^b`$. Use
```math
                      \delta=k^A 2^{-b/2}.
```
The per-test failure is at most $`(2T/k^A)^T`$. The number of tests is at most
```math
       (L+1)^M 2^{O_h(k)}\le 2^{8Ck\log_2 k}
```
for large $k$. This includes all supports, tables, $`\alpha`$ and $u$. Indeed $`M\lt2Ck`$, $`L\le 2k`$ and the full arity is $`m\,\mathrm{poly}(k)`$. Since $`k/(16(1+c))\le T\le k`$, the union costs $`2^{-\Omega_c(k\log k)}`$. The support-specific conditioning is legitimate here too since the freeze is independent of the **whole** high matrix.

For every $`\alpha,u`$, bringing the errors back under the sum over $P$ costs at most
```math
           \delta\sum_P |g_\alpha(P)g_{\alpha+u}(P)| \le\delta
```
by Cauchy–Schwarz. The total cost is at most $`2^{2q}\delta`$. There is **no** union over ordinary parities in this second use of (4). The proof handles an arbitrary parity chosen after reading all coefficients. [PublicCutProfile.simultaneous](../lean/OneOrbitBoundForAllPublicCuts.lean) checks the finite perturbation bound for the small profile set, given the norm-one rows and the coefficient estimates. It works in either direction by exchanging the empirical and ideal coefficients.

### The resulting sign

The ideal comparison has fresh uniform high and low labels. On $E$, the outside hit subset is uniform of size $`r-|u|`$ even given the entire ordered visible pattern. For fixed $`(z,y)`$ we can now apply [the common energy calculation](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#charging-all-hits-to-one-energy). For clarity the no-hit terms have table sign one. In all other terms replace each product $`g_\alpha(P)g_{\alpha+u}(P)`$ times its signed coefficient by the lower bound from absolute coefficient times minus half the sum of the two squares. This removes every dependence on the point except the initial string $`\alpha`$. With event mass included, the lower bound at that string lies in $`[-1,1]`$ since the two rows have norm one and the coefficients are bounded by the corresponding hit probabilities.

Now replace the empirical distribution of $`\alpha`$ by uniform, losing at most $`2^q\tau`$. The cited calculation yields the lower bound $`-p_*\mu_q`$, where $`\mu_q`$ is defined there for $`N=d`$ and $`r=2k`$. For fixed $q$ this is $`2^{-\Omega(k\log k)}`$ in magnitude by the [sparse estimate](where-the-best-two-position-cut-leaves-the-first-negative-interval.md#size-of-the-sparse-advantage). We can add the first error $`\tau`$, the second error $`2^{2q}\delta`$ and twice the failure probabilities. This proves (3) because $`2^{-b/2}\le\sqrt2\,m^{-c}`$. Every estimate holds for arbitrary old measurement rows before averaging over them. At no point was the reader given a fixed support or denied the high matrix.

## Recovering the old word

Subtract (2) from (3). For all sufficiently large $k$ the expected difference is at least $`m^{-c}`$. Use the [one-row reduction](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#the-cost-on-an-actual-two-word-input). There are two matters specific to this family. The measured bits produce many nonlinear gates before reaching the address, and there are many unmeasured free suffix directions on the formal side.

Partition both scores by the support returned, counting a mismatch as zero **without conditioning**. For each support use its own reservations and telescope in the $`b+l`$ substituted answers. Some support and some step have gap in absolute value at least
```math
        \gamma=\frac{m^{-\lceil c\rceil}}{(b+l)\sum_{j=0}^h\binom nj}.
```
Freeze all public randomness except the challenged measurement row $P$ and the reader's coins. Freeze the earlier substitute answers too. Use both orientations of the test. The difference is bounded by two, so at least a $`\gamma/4`$ fraction of these freezes have absolute gap at least $`\gamma/2`$. Every row including its constant is uniform on $`m_0+1`$ bits. The corresponding marker at the true source is zero.

Use all guesses of the following bits at each freeze.

1. The $`b+l`$ aggregate bits with the challenge answer deleted and the earlier substitute answers incorporated.
2. At most $h$ selected early readings prior to the nonlinear construction, with the challenge answer deleted where it enters a partial XOR. These include positions in the old instance or other relevant chains, if inspected. Pins and known marker values need no guess.

There are at most $`2^{b+l+h}=m^{O_{c,h}(1)}`$ possibilities. The correct guesses are fixed for all $P$. In fact no prefix of the challenged measurement or its alias is inspected. Its only downstream uses before the root or suffix bit are through its final answer. All remaining suffix bits at the true source and on this path are zero. Once either challenge answer is tried, the odd powers, all redundant quadratic checks and their prefix computations are determined. The raw address chains on all $m$ positions have coefficients only on the powers and suffix. This is essential. Arbitrary second uses of unknown measurement prefixes in those chains would invalidate the simulation. Every later reading is now computable, with the supplied signs. A selected old position outside this computation is already covered by the guesses. All common terms of the dense parity cancel.

Recompile on every call to $P$ and run the actual reader. For the returned rule compute scores $`S_0,S_1`$ with that same rule and the two proposed answers, including the two possibly different distinctness events and the support mismatch convention. For $`a=P\cdot(1,x)`$ one has
```math
      (-1)^a (S_0-S_1)/2=S_a-(S_0+S_1)/2 .
```
Thus a sign with mean $`(S_0-S_1)/2`$ has the required correlation, up to orientation. Only one fair coin is needed for this conversion since scores are in $`\{-1,0,1\}`$. The expectation on the right is the one-step gap from true to fair substitution. The challenge distribution does not depend on a supplied answer.

Apply [Goldreich and Levin, Lemmas 1 and 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4). Use between $`64(m_0+1)/\gamma^2`$ and twice that many plus one nonempty subset sums of independent random shifts. Guess the unknown signs on the generating shifts. They number only logarithmically many bits. At each unit vector add each subset sum, query with fresh coins and remove the guessed sign. With correct guesses on a good freeze the votes are pairwise independent, with correlation at least $`\gamma/2`$ in the right orientation. Variance and a union bound recover the whole word with probability at least three quarters. Try every support, step and guess and repeat the freezes $`O(1/\gamma)`$ times with a sufficiently large constant. Verify every proposal on the old instance.

The contradictory core can be drawn **once** before the search, by the [bounded sampling of the good core](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#the-cost-on-an-actual-two-word-input). The argument holds for every good draw, so a probability tending to one suffices. Arbitrary behavior on other draws or other unpromised inputs never certifies an invalid word. Use [Valiant and Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4) with proper gates of unique extension. Pad to the first available $`m_0=\lfloor 2^k/k^3\rfloor`$ with fresh pins. This costs polynomial growth and only finitely many small lengths require separate exhaustive treatment. The clock charges all compilations and all unsuccessful calls. This gives verified randomized polynomial-time SAT search under (1).

In particular the original [signed BIAS task](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice) would then be handled by testing both activated trials with bounded repetition and checking the recovered assignments. On a forced history the correct arm succeeds with high constant probability and the wrong arm can never be certified. A fair response is allowed after a failed search. Conversely, under $`\mathrm{NP}=\mathrm{RP}`$, finding both genuine words by bounded search with verification and selecting a coordinate of disagreement would exceed (1) for all sufficiently large members. The present reader reaches the smaller guarantee. The argument supplies neither (1) nor BIAS on all inputs. Even the implication to $`\mathrm P=\mathrm{NP}`$ via randomized search uses the external premise $`\mathrm P=\mathrm{BQP}`$ or a separate derandomization.

## Adverse tests

[Low-label comparison](../experiments/averaging_the_low_labels_before_choosing_a_public_parity.py), `df84e8bb9`, uses the actual high chart on the reduced [signed print](a-prescribed-public-advantage-without-a-known-word-or-address.md#checks-and-scope). Here the low labels are averaged afresh at each address as in the mathematical law. The test does not treat four suffixes as an accurate estimate of that mean.

* For vector-valued affine choices of the first high label, the scaled fourth moment of a centered test was 411,648 over all 16,384 maps, exactly the independent result. Erasing the cubic half gave 448,512.
* There were 48 distinct-index events among 128 list settings. For two visible sites, 64 outside masks occupied 36 count profiles. The coefficient check covered 8,192 combinations of address, initial visible string, visible change and mask. All agreed within profiles. Giving the table a direct view of just the first low bit on visible changes caused 32 mismatches. Forty ordinary masks on the whole upper triangle agreed between direct summation and Fourier contraction.
* Separate size checks at $`k=128,256,512,1024`$ use the smaller finite high alphabet $`16k`$ and the exact number of pairings. At $`k=128,b=256`$ the collision union cost is below $`2^{-312}`$ and the small-occupancy bound below $`2^{-82}`$. These are arithmetic controls. The asymptotic constant in (1) is chosen conservatively.

The script and the [energy transfer](../lean/OneOrbitBoundForAllPublicCuts.lean), `1a02a569c`, passed clean signed archive replays. Lean 4.19 checked both declarations at trust zero with only standard axioms. The high independence, channel comparison and search implication are mathematical arguments. An unrestricted reader or an oracle meeting (1) was not supplied in these tests.

```sh
python3 -B experiments/averaging_the_low_labels_before_choosing_a_public_parity.py
```
