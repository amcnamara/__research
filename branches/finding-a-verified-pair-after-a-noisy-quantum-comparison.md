# Finding a verified pair after a noisy quantum comparison

For the [fixed corrected readout](pricing-errors-when-both-arguments-of-a-quantum-comparison-are-reported.md#fixed-corrections-in-all-dimensions), the relevant classical list can consist of **endpoints**. If polynomially many rows and columns have a noticeable fraction of accepting partners, a classical algorithm can recover and verify a pair whenever the quantum readout succeeds with inverse-polynomial probability. It needs only ordinary chosen sign queries and a verifier. A successful output pair can itself have exponentially small probability.

More generally the search guarantee reduces in both directions to checking the result of one ordinary Fourier sample. One direction uses a four-address extension and needs just the positive comparison with both named signs positive. For arbitrary oracles an affine set of permitted frequencies defeats efficient classical search. The lower bound is on access by queries. Public descriptions may reveal all the needed linear data.

## A uniform partner is enough

Use $h=2k$ with $`k\ge1`$, $`N=2^h`$ and $`s=\sqrt N`$. Set $`T=(J_4/2-I_4)^{\otimes k}`$, with $J$ all ones. The signs $f,g$ are arbitrary. Write $x=Tg$, $`y=T^\top f`$, $`u=\bar f`$, $`v=\bar g`$. The two Fourier endpoint distributions are

```math
     D_g(i)=x_i^2/N,\qquad D_f(j)=y_j^2/N.
```

The conjugate label swaps successive pairs of bits. More precisely the sign entry of $sT$ is the Walsh sign at that swapped frequency times fixed row and column phases, by the [two-bit identity](pricing-errors-when-both-arguments-of-a-quantum-comparison-are-reported.md#the-readout). Thus both distributions are ordinary squared Walsh spectra up to computable changes of sign at the input and a fixed label permutation.

Let $R$ be any efficiently tested relation on the labels. For a relation involving a specified control, let $R$ contain the pair whenever some control passes. A classical attempt may test both signs. Include the actual candidate construction, lifting, named sign tests and full original verification as required. The task is to find a passing pair. It need not reproduce the quantum distribution. Let $p$ be the probability of actual measured passage, including any required control outcome.

For $`T_{ij}\gt0`$, the probability of the pair ignoring the control is

```math
 \frac{(f_i+y_j-\delta u)^2+(g_j+x_i-\delta v)^2}{2N(N+2s)},
 \qquad \delta=2\left(1-\sqrt{\frac{N+2s}{2(N+s)}}\right).
```

It is zero elsewhere. Since $`0\le\delta\le3/5`$, the squares of the two shifted local signs are each at most three. Twice the sum of squares bounds the square of a sum, so for every pair this probability is bounded by

```math
              \frac{6}{N^2}+\frac{D_g(i)}{N}+\frac{D_f(j)}{N}.
```

Let $`\rho_i,\sigma_j`$ be the fractions accepted in row $i$ and column $j$, and $d$ the overall accepted fraction. Summing gives

```math
              p\le 6d+\sum_i D_g(i)\rho_i+\sum_j D_f(j)\sigma_j. \qquad (1)
```

The mixture of uniform pairs, a Fourier row with a uniform column and a Fourier column with a uniform row in weights $6:1:1$ therefore succeeds with probability at least $p/8$. It requires one final verification per proposed pair, or two if both controls are tested. It never asks for a count or a conditional partner. In particular, a matching of any size gives at most $8/N$. Dephasing the comparison control before its last Hadamard changes no pair marginal for the common measurement. Even with prescribed control, dephasing loses at most a factor two in successful mass since either single-control atom is bounded by its pair marginal.

### Classical algorithm and bounds

Suppose $`p\ge\epsilon\gt0`$. On each side assume at most $H$ lines contain at least an $`\epsilon/8`$ fraction of acceptable partners. An upper bound $`H\ge1`$ suffices. To fail with probability at most $`\eta`$, first try

```math
              \left\lceil(24/\epsilon)\log(4/\eta)\right\rceil
```

uniform pairs. This suffices for $`d\ge\epsilon/24`$. Otherwise the uniform contribution in (1) is below $`\epsilon/4`$ and the two sets of lines below threshold contribute at most $`\epsilon/4`$ together. Among the remaining at most $2H$ lines, one has Fourier probability at least $`\epsilon/(4H)`$ and a partner fraction at least $`\epsilon/8`$.

Use the [chosen-query Walsh list](../experiments/listing_two_phase_words_with_conditional_walsh_queries.py) on each sign with its input phase, then undo the frequency permutation. Test uniform partners for every listed endpoint, with

```math
              \left\lceil(8/\epsilon)\log(4/\eta)\right\rceil
```

independent attempts per endpoint. It suffices for the one guaranteed endpoint to work. Fix its identity before the random coins. The list failure allowance is $`\eta/2`$ across both sides and all scales, and the probability of missing its partners given inclusion is at most $`\eta/4`$. Every return is actually verified.

The [implementation](../experiments/finding_a_verified_pair_after_one_walsh_comparison.py) tries coefficient thresholds $`1,1/2,\ldots,2^{-L}`$, stopping at the first squared threshold $`4^{-L}\le\epsilon/(4H)`$. Write $`B=4^L\lt16H/\epsilon`$. The [prefix estimator](../experiments/estimating_fourier_agreement_from_paired_signed_star_queries.py) caps each list at twice the reciprocal squared threshold. At level $r$, estimating the masses of all retained children reuses $`O(16^r\log(h B(L+1)/\eta))`$ independently sampled ordinary query pairs per bit. The total number of sign calls is $`O(h B^2\log(h B(L+1)/\eta))`$. A direct transform replaces sampling only when its whole input fits that scale's budget. Adding and comparing all children costs a further factor polynomial in $h,B$ and the precision of the parameters. There are $`O((B/\epsilon)\log(4/\eta))`$ verifier calls. The same clocks and caps apply on unsatisfiable inputs. Dyadic rounding down the declared success and using conservative integer trial bounds preserve these polynomial costs.

The older [conditional listing](listing-witnesses-after-two-formula-derived-sat-phase-tables.md) and [column recovery](finding-unnamed-fourier-columns-in-two-projected-sat-phase-tables.md) address different two-table circuits and individual heavy labels. Here an accepted relation of size at most $`CN`$ suffices, with $`H=\max(1,\lceil8C/\epsilon\rceil)`$ by incidence counting, without any conditional Fourier sparsity assumption. A polynomial number of large lines is sufficient even with many more accepted pairs on short lines.

## Matching and star on identical signs

Let $d_0$ repeat the two-bit string 01, $r$ be a chosen center and $`c=r\oplus d_0`$. Use $`f_i=sT_{ic}`$ and $`g_j=sT_{rj}`$, so $`x=s e_r`$ and $`y=s e_c`$. Every pair of the translation matching $`j=i\oplus d_0`$ lies on the positive mask and has equal local signs. Its entire mass has positive control. The star instead accepts all pairs in row $r$. Both relations have exactly $N$ edges. With $`l=(N+s)/2`$ the positive-control masses are

```math
 \begin{aligned}
 p_{\rm match}
 &=\frac{(s+1-\delta/s)^2+(l-1)(1-\delta/s)^2+(N-l)(1+\delta/s)^2}
 {N(N+2s)}
 =\frac{2}{N+s},\\[0pt]
 p_{\rm star}
 &=\frac{(2s+2-2\delta/s)^2+(l-1)(s+2-2\delta/s)^2}{4N(N+2s)}
 \ \longrightarrow\ 1/8.
 \end{aligned}
```

The simplification uses $`\delta^2-4\delta=-2s/(s+1)`$. Direct summation at $N=64$ gives $0.02777778$ and $0.18217161$ respectively. At $N=256$ the largest positive star atom is below $0.004$. No individual atom in this family has inverse-polynomial mass in $h$ asymptotically.

For the actual search use $`N=2^{40}`$, a pseudorandom center and a verifier additionally requiring the low two bits of the label difference to be 01 and both local signs positive. This leaves $`N/8+s/4`$ choices in the distinguished row. Each contributes at least $`1/(4(N+2s))`$ by the displayed star terms. Neither the center nor the list of choices is provided. At $`\epsilon=1/32`$, $H=1$ and $`\eta=1/20`$ the seeded runs give

| Relation | Endpoint pair returned | Ordinary sign calls outside verification | Verifier calls |
|---|---|---:|---:|
| Star | (381885597763, 294040770822) | 30160 | 3377 |
| Transpose | (209342910934, 381885597763) | 60320 | 4496 |

Each verifier call needs at most two additional sign values. These are chosen-query tests. The reader does not inspect the code of the supplied functions. In this particularly simple example a promise of a single exact character after the phase change also permits reading its frequency directly at zero and the unit vectors.

## What survives with arbitrary relations

Consider a sign $h_0$ and a Boolean test $V$. The primitive of interest is to output **any** $i$ passing $V$ given that $`D_{h_0}`$ gives its accepted set probability at least $`\rho`$. The ordinary Walsh version is equivalent by the fixed phases and swaps. One dummy coordinate suffices to make an odd width even. The [SquaredForrelation comparison of Bassirian and coauthors, Section 1.5.2](https://arxiv.org/pdf/2111.14846#page=9) likewise measures a Fourier label and checks it classically. We ask for a single valid witness under a total-mass promise. A distinguishing advantage between two distributions alone would be insufficient.

Equation (1) gives a reduction to this primitive for arbitrary $R$. The extra uniform label can be an independent Fourier sample of a known product of pairwise bent signs, each with a flat spectrum. A product sign on the two registers gives the required joint distribution. Try each of the three components with threshold $`\epsilon/8`$ and bounded running time, checking every return. One component meets its promise.

### A reverse reduction retaining the positive sign test

Append one four-address factor to each side. Write $`c=(1,1,-1,-1)`$ for a balanced sign here. Use exactly the signs

```math
   f_{i,a}=2V(i)-1,\qquad
   g_{j,t}=h_0(j)c_t .
```

Require positive control and both named signs positive. Any such answer immediately gives $V(i)=1$. The transformed left sign is independent of $t$. The transformed right sign has entry $`-c_a X_i`$ with $`X=T h_0`$, since the extra four-dimensional matrix negates $c$. The mean of $g$ is zero.

For each allowed $i$ keep just the $l$ indices $j$ where $`T_{ij}\gt0`$. For each such $j$ there are two values of $t$ giving a positive right sign. For fixed $i,j,t$ the three values $`a\ne t`$ are on the positive mask, and at least two have opposite $`c_a`$. The positive-control amplitude numerators for these two are $`z+X_i,z-X_i`$ with the same $z$, including the correction on the constant direction. Their squared sum is at least $`2X_i^2`$. Multiplying by two choices of $t$ and using the lifted dimension $4N$ gives

```math
 p_{\rm positive,\ both}
 \ \ge\ \frac{4l\sum_{i:V(i)=1} X_i^2}{4(4N)(4N+4s)}
 \ =\ \frac1{32}\Pr_{i\sim D_{h_0}}[V(i)=1].
```

This uses a single corrected comparison with the two declared signs. Their coherent evaluation, including $V$, must be paid for. In the forward direction a quantum sampler can instead make the Fourier draw and test the relation classically. If a sign or verifier has a polynomial-size public evaluator, reversible evaluation and workspace erasure preserve polynomial time. Use accuracy smaller than a fixed fraction of the promised probability in TV and charge $`O(\log(1/\eta)/\epsilon)`$ trials for the forward sampler. For the lifted task replace the per-trial lower bound by $`\rho/32`$. These comparisons preserve success up to constants, with no requirement on the output distribution within the accepted set.

### A limit for chosen sign queries

Here is a separate oracle experiment. Let $`K=2^r`$ with $`0\lt r\lt h`$. Choose a uniform subspace $S$ of dimension $r$, a uniform independent $t$ in the full space, and a surjective linear map $`A:\mathbb F_2^h\to\mathbb F_2^r`$ with row space $S$. Give access to a membership test and a sign

```math
        V(i)=[i\in t+S],\qquad
        H(z)=(-1)^{t\cdot z} F(Az),
```

where $F$ has independent uniform signs. The ordinary Walsh spectrum of $H$ is supported on $t+S$ by translation in the kernel of $A$. Transform its input by the known phases and swaps to get $h_0$ with $`D_{h_0}`$ supported there. Hence one padded trial has success at least $1/32$. All acceptance is checkable with the two individual signs. There are exactly $`(4K)(2N)=8KN`$ label pairs with both signs positive. No promise about their weights inside the allowed set is needed.

A classical finder making $q$ oracle reads, including any verification reads, can return even just a single allowed first endpoint with probability at most

```math
      \binom q2/K+(q+1)K/N. \qquad (2)
```

To prove it, fix the algorithm's coins and expose a dummy transcript with independent fair replies at distinct sign inputs and all membership answers negative. The queried sites and the final guess are then independent of $S,t$. Until a membership hit or two distinct queried sign inputs give the same value under $A$, real answers can be coupled identically by choosing the fresh sign of $F$ on demand. For any nonzero query difference, the probability of lying in the kernel is $`(N/K-1)/(N-1)\le1/K`$. Each membership query and the final guess hits the affine set with probability $K/N$. A union bound proves (2), including adaptive order and repeated queries. The padded signs need at most one original read apiece. This collision calculation shares the deferred-exposure step of [the period verification control](verifying-simons-hidden-period-on-every-compressing-table.md). There is a separate membership oracle here and the success requirement concerns this promise family.

Taking $`K\asymp N^{2/3}`$ forces $`\Omega(N^{1/3})`$ classical reads. More generally let $`N'=4N`$ be the comparison dimension. For any size allowance $`C(h)N'`$ with $C$ growing faster than every polynomial in $h$, choose the largest power of two at most $`\min(C(h)/2,N^{2/3})`$. Both $`\sqrt K`$ and $N/K$ are superpolynomial in $h$. This gives a boundary for guarantees based only on the number of accepted pairs with individual black-box calls. It places no lower bound on reading the public descriptions of circuits. For example, a displayed affine test may make an accepted endpoint immediate. The full random table $F$ is granted as an oracle, with no efficient circuit for it assumed.

The [checker](../experiments/finding_a_verified_pair_after_one_walsh_comparison.py) enumerates the 256 four-address sign and test pairs for the reverse bound, including 184 with positive Fourier mass. The minimum nonzero-case ratio is about 0.14613. In dimension 16 the 140 affine planes with 16 sign assignments per plane give 2240 distinct worlds. They are equiprobable since changing a representative or basis only permutes the fair sign tables. The check verifies the support identity on all of them and the full padded measurement on 48 deterministic examples. The exact best success for guessing a projected endpoint after zero through three reads is respectively $1/4$, $9/20$, $17/28$ and $51/70$. The recurrence splits the surviving worlds on the next chosen sign or membership bit. With no reads left it chooses the endpoint belonging to most surviving planes.

## Original verification and the remaining implication

On the three [six-site sources](pricing-errors-when-both-arguments-of-a-quantum-comparison-are-reported.md#verifying-both-reported-halves), the relations are full verification on the proposed halves. The seeded positive trials found $(11,4)$ and $(4,3)$ by ordinary uniform sampling in 158 and 139 checks, respectively. These labels also have positive mask and both local signs positive. The negative exhausted its cap with 149231 checks and 112 sign reads per side. For this finite comparison the script memoizes the full physical loss of all 64 words per instance, using the actual numbered 577080 clauses. The general algorithm may instead charge each check separately. No verifier table is supplied to the algorithm.

For a conditional complexity application suppose a **uniform construction for all isolated satisfiable formulas**, using polynomial-time classical sign and verifier evaluations, had an inverse-polynomial success guarantee and a polynomial dense-line cap as above. Require the same bounded clocks on every input and sound actual candidate verification everywhere. Rebuild the construction after each fresh [Valiant–Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf), with deterministic auxiliary gates uniquely extended. An inverse-polynomial fraction of the reductions of a satisfiable input are uniquely satisfiable. Repetition and the classical search would give $`\mathrm{SAT}\in\mathrm{RP}`$. This would give $`\mathrm P=\mathrm{NP}`$ under the external premise $`\mathrm P=\mathrm{BQP}`$. In particular a single witness with at most polynomially many times $N$ preimages under the pair decoder would meet the incidence condition in that case. No such successful construction has been established. The many-preimage case and unrestricted public evaluator access remain open.

Run the Python replay from this repository and the Lean command from sibling `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

```sh
python3 -B experiments/finding_a_verified_pair_after_one_walsh_comparison.py --physical
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoPositiveLabelsForOneFourierSample.lean
```

[Lean 4.19](../lean/TwoPositiveLabelsForOneFourierSample.lean) checks the scalar domination, opposite-sign square bound and the factor of 32, all with `propext`, `Classical.choice` and `Quot.sound`. [Captured goal](../metrics/lean-search-benchmark/captures/two-positive-labels-for-one-fourier-sample.json). The reductions, oracle argument and complexity implications are mathematical arguments outside these three lemmas.
