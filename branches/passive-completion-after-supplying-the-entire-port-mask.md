# Exact port data followed by a passive residual misses the free-copy word

Consider the fixed-strength endpoint augmentation on the proper doubled SAT image. Supply a proposal with the **exact joint law of all first-copy occurrence ports and new expander padding bits**, even on YES. Suppose it completes the second-copy centers using the physical law conditioned on the original selectors having passive majority at the supplied values. On a specified complete reduction with old variable occurrence at most eight, its probability of passing the old clause test is at most $`2^{1-125m}`$. The conclusion also holds for any other distribution of the supplied port and padding values. Here $m$ counts old proper ternary clauses before the two incidence copies. The true second-center marginal passes on YES with probability at least $`1-8\,2^{-3N/64}`$. [Free-copy extraction](checking-the-free-copy-of-the-augmented-endpoint-ring.md) · [Endpoint construction](a-fixed-strength-port-readout-from-the-two-window-endpoints.md)

The degree bound is available on a complete SAT image. First replace each old literal occurrence by its own variable and add directed implication cycles enforcing consistency of copies. With the initial bounded-occurrence source this preserves a constant NO gap and gives degree at most three. Each copy appears in one original clause and at most two added binary clauses. Make the clauses proper ternaries by replacing a short nonempty row by the family of all sign choices on fresh padding variables. Its raw failure count at any old assignment stays the same. A copy then appears at most four times from its old row and four times from the two implications; fresh padding sites have occurrence at most four. Apply the usual zero gauge and use the resulting gap to choose the original compiler constants. [Occurrence splitting](half-conditionals-at-original-packet-strengths.md) · [Proper ternary conversion](a-short-window-of-native-port-queries.md#choosing-the-masks-from-clauses)

## A bound uniform over all supplied masks

Let $x$ be any completely pinned first-copy port mask and $`w=|x|`$. Write $z$ for the second-copy center word. The zero-gauged old formula has at least $m/8$ false clauses at zero. Changing $j$ central bits can repair at most $dj$ clauses at maximum old degree $`d\le8`$. Each incidence copy has $s=7m$ tests and published NO gap $`g\le1/224`$. Consequently
```math
 \mathop{\mathrm{loss}}\nolimits(z)\lt gs\quad\Longrightarrow\quad
 |z|\ge \frac{m/8-gs}{d}\ge\frac{3m}{32d}.
```
The loss on the left is computed on the original clauses using only $z$. The threshold rejects every word on NO because copying the centers to all their ports preserves the old loss.

Let $`B=b_-^M`$ be the compiler's lower bridge factor after removing common constants. Conditional on $x$, the old passive-majority mass is at least $`B\lambda^w`$, using an all-zero completion of the unpinned bits. With homogeneous passive selectors, every nonzero raw, private gate or reward bit pays its own pin or gate violation. There are at most $2N$ free bits of these types. On passing words reserve half the penalty of just the nonzero second-copy centers, and bound each remaining free-bit sum by $`1+\sqrt\lambda`$. The old passive passing mass at $x$ is at most
```math
 B\lambda^w
 \left[\rho^{D_0}(1+\zeta)(1+\sqrt{\lambda})^2\right]^N
 \lambda^{3m/(64d)} .
```
The original bridge comparison costs at most $`\rho^{D_0N}`$. The minority-selector comparison at each fixed raw and private word costs at most $`(1+\zeta)^N`$ when summed. Neither changes the raw pass test. In particular this is a relative bound even at an exponentially improbable $x$.

At the original strengths the bracket is less than $`2^{1/32}`$, by $`\rho^{D_0}\le1.01,\ \zeta\le1/6400,\ \kappa=\log_2(1/\lambda)\ge21504`$. The actual square allocation obeys $`N\le28m`$ for all sufficiently large proper inputs. The exponent contributed by the reserved penalties is at most $-126m$, since $`3\kappa/(64d)\ge126`$. Dividing by the passive mass at $x$ bounds the passing probability by $`2^{-125m}`$.

In the detached augmentation, conditioning on $x$ and the padding leaves this old residual exactly. In the single-ring realization, the pointwise interface comparison remains valid when restricted to the pass event and to the old passive majority. It multiplies any such conditional probability by at most $`\rho^3<2`$. Taking an arbitrary mixture over the supplied raw masks proves the asserted $`2^{1-125m}`$ bound. The statement concerns a passive conditional at the supplied bits; it imposes no restriction on computations made with the formula when selecting those bits.

## Observable consequences

If the proposal is supplied the target marginal on the first-copy port and padding array, it reproduces every observable of that array, including its SAT-reporting majority and designated port. For the second-center marginal $`Q_2`$, write $`p_N=1-8\,2^{-3N/64}`$. On all large YES instances the true marginal $`\pi_2`$ has
```math
 \|\pi_2-Q_2\|_{\rm TV}\ge p_N-2^{1-125m},\qquad
 \sum_z \pi_2(z)^2/Q_2(z)\ \ge\ p_N^2\,2^{125m-1}.
```
The second inequality is Cauchy–Schwarz on passing words with the usual infinite value at a missing support point. Even polynomially many attempts with an explicit verification step succeed with exponentially small probability under this proposal. This prices the error specifically in completing the free copy, after granting correct endpoint information. The result supplies no lower bound on an algorithm that constructs a different residual or decides SAT directly from the supplied endpoint observable. [Finite controls](../experiments/passive_residual_from_supplied_masks.py)

## Certifying the center marginal of the implemented sampler

There is a single executable sampler on the packet-ordered complete image that runs in expected polynomial time at either promise. It draws the two original selector sectors with their exact conditionals and gives the active sector probability $`\min\{\pi(A),2^{-4N}\}`$ for sufficiently large inputs. Write $`R_2`$ for its output on the second-copy centers. On NO the cap is inactive, so $`R_2=\pi_2`$ exactly. On YES even if every draw from its rare active branch passes, its passing probability is at most $`2^{-4N}+2^{1-125m}`$. Therefore
```math
 \|\pi_2-R_2\|_{\rm TV}
 \ \ge\ 1-8\,2^{-3N/64}-2^{-4N}-2^{1-125m}
 \qquad(\mathrm{YES}).
```
This tends to one after discarding every selector and all the new endpoint bits. [Exact NO sampler and clipped branch](passive-and-no-sampling-on-the-augmented-port-window.md#a-single-clipped-algorithm-with-an-exact-guarantee-on-no)

As a consequence, it is coNP-hard to distinguish **exact** from distance at least $3/4$ for the center marginal of this fixed sampler on the reduction image, when given the printed instance and the sampler description. Indeed an unsatisfiable input maps to exactness and a satisfiable input maps to the far case. The finitely many exceptional sizes can be decided separately. A deterministic polynomial-time accuracy test would imply P = NP. Even a polynomial-time verifier with polynomial-size certificates of accuracy on every exact input and sound rejection of every certificate on far inputs would place UNSAT in NP, hence imply NP = coNP. The reduction concerns certification from descriptions; granting samples from the target would allow its passing event to be tested directly.
