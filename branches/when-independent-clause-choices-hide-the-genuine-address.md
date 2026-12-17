# When independent clause choices hide the genuine address

December 17 UTC · BIAS · r1877 · family 947.

The [paired reprint test](two-address-reprints-can-test-a-whole-list-of-coefficient-changes.md) still needs a score aligned with the unknown witness. Try multiplying one proposed factor at each old variable and each old clause. Public weights can move the entire dependence of a variable into the clauses, or distribute it among them. All factors can use full preprocessing of the signed input and the measurement.

Two versions fail when enough local choices remain independent. For a polynomial with one root per selected bit, the chance of even code-rate agreement is smaller than every inverse polynomial. This holds with the **same** local randomness shared across points, even after adaptively choosing a positive fraction of variables to leave uncertain. For one fresh prime-order measurement an inverse-polynomial signed residual would suffice directly. On that test a critical fraction of independent choices forces exponential decay. Neither obstruction applies to an unrestricted solver. In particular, paying for direct search can give perfect agreement.

## Exact old formula and balanced changes

Take any proper ternary CNF with $n$ variables, maximum occurrence count $d$, and unique word $x$. It suffices to use bounded $d$. After isolation, replace multiple uses by separate bits on a directed implication cycle, omitting the cycle for a singleton. Pad every binary implication by both signs of a private bit pinned by seven proper clauses on three fresh bits. Both the aliases and pins have unique extensions, with maximum occurrence count at most nine. Keep any unused original bit. We need no planted distribution.

Make a list of sites and options. A variable has its two bits as options. A clause has seven options, the satisfying triples of its **literal truth bits**. One row per site enforces one chosen option. For every occurrence add two more rows indexed by zero and one. The variable option hits the row of its own value. A clause option hits the row opposite the raw value implied by its literal truth bit, accounting for the sign. A selection hits every row exactly once if and only if it encodes an actual satisfying word. This is a public chart. These are not extra questions answered by the witness.

Attach an element of an abelian group to each row, called its potential. At a site multiply each option's proposed value by the inverse product of its incident potentials. Also multiply the final answer by the product of **all** potentials. Every genuine answer is preserved. We will use both multiplicative field elements and additive residues with the corresponding sum convention.

For each variable $i$ make the following balanced change of options. Switch its variable site from zero to one. In every incident clause switch just that raw bit in a pair of options where both the other literals are true. All occurrence rows and site rows keep their counts. Thus the ratio between the two products on these sites, before or after introducing potentials, is always the same. The two sides of the change need not extend to global solutions.

This use of repeated columns was suggested by [Petrović and Stasi, version three, Theorem 2.8](https://arxiv.org/pdf/1206.1904v3#page=4) on balanced multisets in uniform hypergraphs. These columns can have different sizes. Here there is a short direct description of the full integer kernel. Subtract integer multiples of the $n$ changes to kill all variable entries. Within a clause the remaining coefficients must have zero sum and zero marginal at each position. Use the three square relations on faces with one literal fixed true. Each eliminates its own option with exactly one true literal. The remaining four triples $`011,101,110,111`$ are affinely independent over the integers since their differences from the last form a signed basis. This proves generation without any claim about staying nonnegative. For example the forbidden triple has the signed local representative

```math
              [000]=[011]+[101]+[110]-2[111]
```

in site and marginal counts. This does not make it a legal answer.

**Why pointwise product identities can lose all the information.** Give each option a nonzero polynomial over a field. If the option values at a point factor through the incidence rows, the two products of each balanced change agree there. Whenever the common good points for a change outnumber the larger side degree, polynomial identity forces equality everywhere. The good sets can differ across changes. If this happens for every displayed generator, even all integer vectors with the same incidence counts have the same product in the rational function field. In particular a dummy raw word with signed completions of all its forbidden triples already gives the true product. All irreducible-factor multiplicity vectors are in the rational row space of the incidence matrix. This rules out recovering new independent linear equations by factoring that product. The following random test even allows residuals on every option.

## One polynomial per word

Use distinct field elements $`\alpha_{i,b}`$ for both bits of every variable. Use $N$ distinct evaluation points avoiding all of them, with $N$ polynomial in $n$ and $`N\gt n`$. Take a prime field of polynomial size large enough. Encode

```math
                    G_x(T)=\prod_{i=1}^n (T-\alpha_{i,x_i}).
```

This replaces the packed polynomial in the [prime-field reprints](two-address-reprints-can-test-a-whole-list-of-coefficient-changes.md#a-fixed-low-rate-over-a-prime-field). Use $`D=n+1`$ there, enlarging the prime to leave room for the roots. The old properly compiled evaluation and binary Hadamard tags still have unique extensions. They are polynomial in size by repeated multiplication. A listed polynomial now gives its candidate bits by evaluating at the two roots for each variable, followed by checking the entire polynomial and the signed formula. The extraction argument depended only on the degree, accessible shift coefficients and verification. Its Vandermonde estimate for the fake word no longer applies. A new bound for that word follows below.

At point $a$ give variable option $b$ value $`a-\alpha_{i,b}`$, and give all seven clause options value one. Use arbitrary nonzero multiplicative row potentials. Sample local options and multiply the adjusted values with the public final multiplier. This is one possible orientation for the measured score. For instance, freeze a sampled proposed table, take the binary character of its Hadamard tags at the reprint shift and use the [one-root mask](two-address-reprints-can-test-a-whole-list-of-coefficient-changes.md#what-can-currently-produce-this-score). Its squared row agreements are precisely indicators of matching the proposed symbols. The $i$-th balanced change gives the ratio

```math
               R_i(a)=\frac{a-\alpha_{i,1}}{a-\alpha_{i,0}}.
```

Here is a sufficient condition for the obstruction. Fix any constant $l$ and take $l$ independent uniform evaluation points **with replacement**. Consider the joint proposal on this tuple. It may be a mixture, even with mixing weights and potentials depending on the tuple. Within each component, draw option vectors independently **between sites**. At each individual site the $l$ choices can be dependent. In particular one frozen option can be used at every point. Require the following for at least $`\delta n`$ variables for some constant $`\delta\gt0`$.

* At the variable site both constant bit vectors have probability at least $`\tau`$.
* At each incident clause there is a pair of option vectors of probability at least $`\tau`$ each, implementing the legal switch at every point. The other two literal readings can differ between points but are held fixed between the two vectors.

The exposed set can depend on the tuple and mixture component. Use $`n\tau/\log n\to\infty`$ for each fixed $l$. Uniform options satisfy this condition, as do arbitrary full-support local distributions bounded away from zero, shared across all points. No condition is imposed on how accurately the remaining sites have been determined.

**Claim.** The expected maximum atom of the joint answer is $`O_l(N^{-l})`$ for every fixed $l$. Constants can depend on the density, occurrence bound and polynomial length exponent. The proof must allow unlucky tuples, in particular repeated points.

## How a move charges a character

For fixed points and a component, let $`\chi`$ be any character of the $l$-fold product of the nonzero field group. Write $`z_i`$ for $`\chi`$ evaluated on the tuple of ratios $`R_i`$. If two choices at a site each have probability at least $`\tau`$ and their character ratio is $w$, then the modulus of its mean is at most

```math
     1-2\tau+\tau|1+w|
     \ \le\ \exp\big(-\tau(1-\Re w)/2\big).
```

This follows by removing equal masses at the two choices and using $`2-|1+w|\ge(1-\Re w)/2`$. For a selected variable the product of the site ratios on its change is $`z_i`$. By the triangle inequality for distances on the unit circle followed by Cauchy–Schwarz,

```math
     1-\Re z_i\ \le\ (d+1)
         \sum_{\text{sites of change }i}(1-\Re w).
```

A site can be charged by at most three variables. Even if they use different pairs, each corresponding exponent individually bounds the site modulus, so we may use their sum divided by three. Independence gives, for the exposed set $I$ and joint product $Z$,

```math
         |\mathbb E\chi(Z)|\le
          \exp\left(-\frac{\tau}{6(d+1)}
                       \sum_{i\in I}(1-\Re z_i)\right).                \qquad (1)
```

This estimate is uniform over the choice of potentials and over arbitrary deterministic offsets.

## The exposed variables may be selected after seeing the points

Use an integer $`K\ge4/\delta`$ fixed independently of $n$. If the sum in (1) is at least $`\delta n/(4K^2)`$, the bound is smaller than every inverse polynomial for large $n$. Otherwise, for

```math
                   B(z)=\left|\frac1K\sum_{j=0}^{K-1}z^j\right|^2
```

the mean of $`B(z_i)`$ over **all** variables is at least $`3\delta/4`$. Indeed $`1-B(z)\le K^2(1-\Re z)`$ by averaging the squared chord bound over two powers. The constant coefficient of $B$ is $`1/K`$, and the remaining cosine coefficients are nonnegative with sum below one. Consequently for some $`1\le j\lt K`$,

```math
             \left|\frac1n\sum_i z_i^j\right|\ge\delta/2.            \qquad (2)
```

This removes the adaptive choice of $I$ before using orthogonality. Even choosing the exposed set separately for every character would give the same bound.

Take a uniform character and average also over the tuple of points. For a fixed positive integer $s$,

```math
        \mathbb E \left|\frac1n\sum_i z_i^j\right|^{2s}
         \ \le\ \frac{s!}{n^s}+\left(\frac{2js}{N}\right)^l .      \qquad (3)
```

To see this, choose two independent sequences of $s$ variable indices. Character orthogonality asks for equality of their products of $`R_i^j`$ at **each** sampled point. Equal multisets cost at most $`s!/n^s`$. Otherwise the rational functions are distinct by their disjoint roots and poles. Clearing denominators gives a nonzero polynomial of degree at most $`2js`$. All $l$ points must be among its roots. This explains both the power in (3) and the need for a common index choice across the tuple.

Choose $s$ large enough that $`n^{-s}\le N^{-l}`$ eventually. Markov's inequality and the finite union over $j$ show that (2) costs $`O_l(N^{-l})`$. Fourier inversion bounds every atom by the mean character modulus. Combining with (1) proves the claim, also for mixtures. This is a finite-group concentration argument by counting short relations. The commonly used [Halász estimate in Tao and Vu, Lemma 7.15](https://math.bme.hu/~gabor/oktatas/SztoM/TaoVu.AddComb.pdf#page=306) concerns cyclic groups of odd prime order. Here the product group has composite order. We used no prime-order concentration premise.

## Consequences for the actual and substituted moments

For an arbitrary fixed word, take the expected $l$-th power of the fraction of proposed symbols matching its polynomial. Equivalently sample $l$ independent positions on this same proposed table. The claim gives $`O_l(N^{-l})`$. Markov's inequality bounds the probability of fraction at least $`n/N`$ by $`O_l(n^{-l})`$ for **every fixed** $l$. This is smaller than every inverse polynomial. It survives rejection of entire tables with acceptance probability at least inverse polynomial, by charging the reciprocal. It also holds for a spectral law if the independent conditional draws from its squared row weights have the stated mixture representation on each tuple. Redirect any invalid symbol or zero to one in that upper bound, since the true values are nonzero. In this formulation the moment is exactly the power of the conditional mean agreement averaged over spectral indices. Consequently these attempts cannot supply the mass required by the paired criterion. A small mean alone would not have excluded an inverse-polynomial atom of very high agreement.

For the matched comparison, fix **any** proposed symbols independently of a fresh uniform raw word. Its polynomial has precisely the same ratio formula, using just the $n$ independent fair bits, reused across all points. The simpler variable-only proof of (1) has every variable exposed and no clause sites. Thus the matched $l$-th power is $`O_l(N^{-l})`$ even for arbitrary proposed symbols, not just these product proposals. This supplies the promised replacement for the Vandermonde estimate. A refresh of each proposed coordinate independently would lose real correlations.

## One fresh measurement with no rate threshold

The preceding test pays a code-rate threshold. Can a much smaller residual suffice? Replace the variable factors at a **single** measurement by $`u_i b`$ with independent uniform $`u_i`$ in the additive group of prime order $p$, now a fixed prime. Replace the clause values and final product convention by zeros and sums. The genuine symbol is $`u\cdot x`$. Allow a public program seeing the raw signed clauses and $u$ to return $`Z(u)`$ by any polynomial computation. Keep a polynomial clock on every input, replacing failure by an independent uniform symbol. Define

```math
 \Delta=\Pr[Z(u)=u\cdot x]-\Pr[Z(u)=u\cdot x'],
```

with a single fresh uniform binary $`x'`$ independent of the program. An absolute inverse-polynomial $`\Delta`$ on every sufficiently large unique input would suffice for $`\mathrm{NP}=\mathrm{RP}`$.

**Physical use.** Having drawn $u$ and the program reply, append the circuit for $`[u\cdot x=Z(u)]`$ to the old clause list with full proper ternary gates and unique extension. An accumulator modulo fixed $p$ costs linear size. Put just that predicate in one measured root bit by copying it in one affine row and using zero coefficients elsewhere. Set the other measured bits to zero. These are allowed measurements. This is a new generated input for each reply, without any label from the solver of the old instance. Apply the public-generator root guess of the [paired test](two-address-reprints-can-test-a-whole-list-of-coefficient-changes.md#what-can-currently-produce-this-score), with fixed orientation. Averaging independently over the late draws gives expected signed scores $`a_0,-a_1`$ at the two trial bits with both $`a_i=\Theta(2^{-2k})`$, independent of the program reply and of $u$. In particular the actual score minus the score at the predicate computed with $`x'`$ is $`-(a_0+a_1)\Delta`$ in expectation. Use a fixed old arity and circuit layout at the size, padding before applying the generator. This comparison has generator access. It does not claim recovery of the layout from signed clauses.

**Paired extraction.** For the matched term, the conditional distribution of $`u\cdot x'`$ has each nontrivial character of order $p$ equal in expectation over $`x'`$ to a product of the factors $`(1+\chi(u_i))/2`$. Each factor has mean squared modulus $`1/2`$ over the coefficients. Even against the program's answer after seeing $u$, the matched probability therefore differs from $`1/p`$ by at most $`2^{-n/2}`$. Expanding the genuine equality in characters, a residual of magnitude $`\xi`$ exceeding twice this error gives, at some nontrivial $`\chi`$,

```math
  \left|\mathbb E_u f(u)\overline{\chi(u\cdot x)}\right|\ge\xi/2,
             \qquad f(u)=\mathbb E\chi(Z(u)).
```

For a binary prefix $b$ the squared coefficient mass on **all field strings** beginning with $b$ is

```math
    \mathbb E_{v,w,t}
      f(v,t)\overline{f(w,t)}\overline{\chi((v-w)\cdot b)} ,
```

where $`v,w`$ are independent uniform field prefixes and $t$ a common uniform suffix. This follows by expanding the squared moduli and summing over the suffix frequencies. It needs two public calls with independent tapes. The true binary string is among the field strings, even if most remaining coefficients are elsewhere. Test only binary children. With additive error $`\xi^2/16`$ retain those estimated at least $`\xi^2/8`$. The true path survives and at most $`16/\xi^2`$ nodes can survive at any level by Parseval. Cap the list and all draws also off promise. Estimate real parts by bounded sampling with fresh randomness after selecting each prefix, and use a union bound over the capped count. Fixed roots of unity need only polynomially many bits at this accuracy. Try every nontrivial character, verify on the raw formula and apply the [one-sided isolation argument](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word).

**Why the exposed product still fails.** Suppose that after $u$ is seen, conditionally within every mixture component, at least $`(1/p+\delta)n`$ variables retain the switch alternatives of (1), at constant minimum probability. Except with probability exponentially small, at most $`(1/p+\delta/2)n`$ coefficients are zero. Every nonzero coefficient then costs at least $`1-\cos(2\pi/p)`$ on a selected variable under **each** nontrivial character, by primality. Bound (1) gives exponential decay for all those characters. Fourier inversion gives an exponentially small residual. The exposed fraction cannot be reduced to an arbitrary smaller constant. A direct search on an easy source can fix all options to their true readings except at zero coefficients, set all potentials to zero, randomize those variables, and also randomize every clause. This exposes a fraction approaching $`1/p`$ while always returning the true symbol. The procedure has already paid to find the word.

A second control covers arbitrary correlations among the chosen options when their joint distribution is independent of $u$ and the potentials are linear in $u$. Conditional on the choices, the answer is $`u\cdot B`$ for a field vector $B$ extracted by evaluation at the coordinate rows. Hence

```math
 \Delta=(1-1/p)\left(\Pr[B=x]-2^{-n}\Pr[B\in\{0,1\}^n]\right).
```

An inverse-polynomial residual in this specialization already gives a direct sampler, including rejection of nonbinary outputs. With adaptive weights this last identity need not hold. With highly correlated choices (1) need not hold either. Their intersection is one remaining way to seek a signal.

## What was measured

The [product checker](../experiments/multiplying_separate_clause_guesses_on_the_same_address_reprints.py) at 4c58ada15 used a five-bit signed formula with ten clauses and unique word 21. Its 80 option columns have five variable changes and 30 square relations. All 32 signed completions have the same incidence counts, and the indicated moves reduce each difference from the zero completion to zero. At nine points over the field of order 19, uniform independent choices with trivial potentials gave joint true agreement $`53/1296`$, common fake $`775/20736`$ and separately redrawn fake $`19/3456`$. With the second set of potentials the actual and common fake were $`136003697/15253663446`$ and $`34817752667/3904937842176`$. The discrete character check tested all 26,244 point and character tuples for two positions with adaptive selection of three variables. Of 700 cases below the initial angular charge, 184 missed the threshold on the **real part** of the first harmonic. All passed the higher-harmonic test. The Fourier magnitudes there used floating point, with the moment checked against exact integer counts of common roots. No numerical inequality is used in the proof.

The [trit checker](../experiments/fresh_prime_labels_on_the_joint_address_reprints.py) at 2549c3715 used all 243 coefficient rows, with exact atom counts and all binary prefix energies checked against direct sums. Uniform variable choices gave $`17/48`$ on both inputs. Moving each coefficient to its first clause gave residual $`169/16464`$. Letting the next trit choose the destination clause gave $`2615/1037232`$. At the finite squared-weight threshold $`1/4096`$ these last two attempts still left 28 and 31 of the 32 words. The first has a direct extraction from its frozen local choices. The adaptive one is covered by (1) as the number of variables grows at bounded occurrence count. The test exercises the old signed choices and both measured arithmetic laws. It does not generate another complete power walk.

```sh
python3 -B experiments/multiplying_separate_clause_guesses_on_the_same_address_reprints.py
python3 -B experiments/fresh_prime_labels_on_the_joint_address_reprints.py
```

These obstructions concern the specified preparation of answers. They neither certify an upper bound for arbitrary signed readers nor produce a uniform excess.
