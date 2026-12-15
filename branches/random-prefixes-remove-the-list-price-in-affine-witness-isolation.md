# Random prefixes remove the list price in affine witness isolation

December 15, 2026. Family 947. Working argument for `charging-isolation-on-hidden-affine-witnesses-with-an-unrestricted-list-of-filters`.

## Implications

An input is a Boolean circuit $H$ of description length $L$ on $n$ ordered witness bits. A randomized nonuniform transformation of size polynomial in $L$ reads the entire circuit and returns a filter. Count the original satisfying words that pass, without counting filter certificates. On each input the expectation is over the transformation's coins. The input promise below concerns the set of satisfying words. The circuit need not display a basis or even one of the words. Use base two logarithms.

**Explicit lists.** Suppose the returned filter is a union of explicitly listed systems of binary affine equations on the original word. There is **no component bound beyond the polynomial total output length**. Suppose on every sufficiently large input with a nonempty affine satisfying set the probability of exactly one retained word is at least $`\Omega(n^{-\delta})`$ for a fixed $0\le\delta\lt1$. Then $\mathrm{NP}\subseteq\mathrm{P/poly}$.

**Forcing a bit.** The same implication holds if the success requirement is the probability that there is at least one retained word and a fresh uniform binary parity of an injective encoding of the word agrees across all retained words. Include the random mask in this probability. Use a polynomial-time encoding of polynomial output length, or one with polynomial-size circuits supplied for the test. The filter is fixed **before** drawing the mask. In particular this covers the [binary odd-power tags](one-witness-from-the-average-over-forced-histories.md#one-activated-input). There is no assumption about an algorithm predicting the forced bit.

**Arbitrary pruning.** Let the output instead be an arbitrary polynomial-size circuit testing retention of a word. For every fixed $c\gt0$, singleton probability at least $c/\log L$ on the promised inputs also implies $\mathrm{NP}\subseteq\mathrm{P/poly}$. It suffices to require this on inputs with at most $`L^\alpha`$ satisfying words for any fixed $\alpha\gt 2/c$. For the fresh parity criterion use $\alpha\gt3/c$. The same statements hold with $c/\log n$ and a bound of $`n^\alpha`$ words.

Here are the first two differences from the literature. [Ben Daniel, October 8, 2026, v1, Section 12](https://arxiv.org/pdf/2610.11432v1#page=20) gives the explicit union implication when the number of components grows at most as $`n^\beta`$ and $\beta+\delta\lt1$. An arbitrary list of points can meet every cell of that proof's fixed flag once. [Ben Daniel, September 2026, v1, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) gives an arbitrary pruning implication at $10/\log L$ on inputs with at most $`L^{1/3}`$ words. We grant both preprint comparisons and the earlier unique satisfiability transfer. The change here is to use one pair of source circuits per tag bit and let **several** source positions be negative at once. This gives exponentially many testable regions without writing a list of them. Only the specified test needs to be efficient on a given region. A finite minimax argument handles the simultaneous change. We give the proof independently below.

These are nonuniform conditional upper bounds. They neither construct a better isolator nor prove it impossible. In particular the [ordinary ternary law](choosing-a-hash-that-preserves-three-way-affine-choices.md) has force probability of order $1/n$ even without the affine promise. A premise of $P=\mathrm{BQP}$ alone does not give the improved probabilities.

## Two sharp prefix tests

Fix an arbitrary subset $T$ of the binary strings of length $d$. At depth $j$ prescribe a uniform $j$-bit prefix $a$. Let $m$ count members of $T$ with that prefix. Write $`s(m)={\bf1}_{m=1}`$ and $f(m)=1/m$ for positive $m$, with $f(0)=0$. The following expectations include the random depth.

1. Give every depth from zero to $d$ weight one and the last depth one extra. After normalizing, $\mathbb E s(m)\le 2/(d+2)$.
2. Give both the last and the first depth one extra. Then $\mathbb E f(m)\le 3/(d+3)$.

To see this, draw one fair path down the binary tree of strings, counting the members beneath each visited node. Let $`C_g`$ be the expected sum of a function $g$ of these counts, counting the leaf twice. For an empty tree of accepted leaves both charges vanish. For a single leaf the bounds $`C_s\le2`$ and $`f(|T|)+C_f\le3`$ hold. At an internal node the charge is the root contribution plus the mean of the two child charges. For $s$, if the root contributes one, one child is empty, giving at most two in total. Otherwise the children suffice. For $f$, if just one child is occupied with $u$ members the bound is

```math
 2/u+(3-1/u)/2\le3.
```

With both children occupied, of counts $u,v$, use

```math
 \frac{2}{u+v}+\frac12\left(3-\frac1u+3-\frac1v\right)\le3.
```

This proves the claims by induction. For an injective encoding the number of independent binary differences of $m$ distinct words is at least $\log m$. A uniform linear functional is constant on them with probability at most $1/m$. The second bound thus applies even to an arbitrary retained subset and nonlinear encoding.

**Optimality within these prefix experiments.** Use as a test set all strings with their last $d-r$ bits zero. Under depth $j$ the singleton score is zero for $j\lt r$ and $`2^{r-j}`$ otherwise. The reciprocal score is $`2^{-|j-r|}`$. The latter equals the actual forced probability on an affine graph with identity encoding. Averaging the first scores over $r$ with weight two at zero, one elsewhere, gives $2/(d+2)$ at every $j$. Averaging the second with weight two at both endpoints and one elsewhere gives $3/(d+3)$ at every $j$. These dual mixtures rule out a better worst case by any choice of depth law with uniform prefixes. Randomly translating each test set gives the same lower bounds even for biased prefix values. No optimality over general isolation procedures is asserted.

## One graph for all prefixes

Use source descriptions of a fixed length $\ell$ for the promise problem of distinguishing one satisfying input from none. Call the two classes $Y$ and $N$. Use $q=\ell$ input bits per circuit, requiring zero on padding positions. A fixed-layout evaluator can read shorter arities and pad this way without changing the number of solutions. The choices at different slots below are independent samples with replacement. They need not be distinct.

Use $2d$ source slots $`E_{i,0},E_{i,1}`$, $1\le i\le d$. Write one circuit on $n=d(q+1)$ bits,

```math
 H(t,x_1,\ldots,x_d)=\bigwedge_{i=1}^{d} E_{i,t_i}(x_i),
 \qquad t\in\mathbb F_2^d,\qquad x_i\in\mathbb F_2^q .
```

Keep the source order, both choices and every gate slot, with no simplifications. A standard padded gate list has a common length $L$ polynomial in $d,\ell$ and at least $n$. When $d=O(\log\ell)$ we can and do use $`L=O(d\ell\,\mathrm{polylog}\,\ell)`$ by copying each supplied gate list, adding input padding checks and a multiplexer, and padding unused gate slots. Concretely use at most $\ell$ gates and $\ell$ padding-bit checks per slot with $O(\log(d\ell))$-bit addresses, including dummy gates to fill a fixed template. Parsing and stitching have polynomial circuit size. The generated bytes do not identify a prefix.

If every slot is in $Y$ with unique word $`w_{i,b}`$, the satisfying set is the graph

```math
 x_i=w_{i,0}+t_i(w_{i,0}+w_{i,1}).
```

It is affine of dimension $d$ because the tags themselves are retained. For a prescribed prefix $a$ of length $j$, designate precisely the $j$ slots $`(i,1-a_i)`$ for $i\le j$. As long as all **undesignated** slots are in $Y$, the portion $R$ of the graph at that prefix is known from just their witnesses. Set $`t_i=a_i`$ and $`x_i=w_{i,a_i}`$ for $i\le j$. For $i\gt j$ keep the two-choice formula. This region is unchanged by any replacement in the designated slots. If **all** designated slots are in $N$, the entire satisfying set is exactly $R$. In particular it is nonempty and affine, including at $j=d$. The transformation never receives $R$, the designations or the witnesses.

For each output filter evaluate a statistic on the retained words in $R$, using either singleton success or the force probability. We need a polynomial-size evaluation given $R$, up to a specified inverse-polynomial additive error.

* For a union of explicit affine systems, substitute the affine equations of $R$ into each system. Gaussian elimination detects an empty intersection, a single point with its coordinates, or at least two points. Two points anywhere disprove isolation. Compare single points for equality across the systems. This costs polynomial time even with arbitrary overlap or repeated systems.
* To compute force up to error $\xi$, enumerate distinct retained words up to $B=\lceil1/\xi\rceil$. Enumeration from each affine system using its free variables can stop at $B$ points in that system, since that alone gives $B$ distinct words. Merge duplicates. With at least $B$ distinct points report zero, losing at most $1/B$. Otherwise compute the rank $r$ of encoded differences from the first point and report $`2^{-r}`$, or zero when empty. The estimate uses the specified encoding at the current description. For the all-positive prefix bound it must be fixed independently of the random test prefix, as is the filter.
* For arbitrary retention circuits we use $`2^d`$ polynomial in $\ell$ and simply enumerate the graph on that prefix. This works even when evaluation of the filter calls the old circuit. A pruning transformation whose output is a new predicate on the original inputs retaining only solutions fits here as well.

The general argument below only needs such a bounded regional test on the displayed graphs. It does not take an oracle for testing an exponentially large arbitrary subset.

## Changing several source circuits

Let $`b_d`$ denote $2/(d+2)$ or $3/(d+3)$ for the chosen score. Suppose the guaranteed expected score on the required inputs of this size is at least $`b_d+\gamma`$, with $\gamma\gt0$ inverse polynomial in $\ell$, $d$ polynomial in $\ell$ and $d\ge1$. Take regional evaluation error at most $\gamma/8$.

Take **any** two probability distributions $\mu$ on $Y$ and $\nu$ on $N$. First sample all the slots independently from $\mu$. Independently draw the prefix with the corresponding depth law. For a given tuple of source circuits and fixed transformation coins, the retained tags form just one set $T$. The expected true regional score is at most $`b_d`$ by the tree calculation. In the second experiment replace every designated slot by an independent draw from $\nu$. The true regional score is now the score on the whole input, so its expectation is at least $`b_d+\gamma`$. The expectations of the evaluated scores differ by at least $3\gamma/4$.

For $h=0,\ldots,d$ replace the first $\min(h,j)$ designated slots in order. The same known region is used all along. By telescoping there is a step with expected gain at least $3\gamma/(4d)$. Fix the prefix, all other slots, the transformation coins and any randomness of a bounded score test by averaging over them. One may turn a dyadic score into a bit of that expectation using uniform comparison bits. A null step, with $j$ too short, gives zero. At a positive step the remaining input is a single designated slot. The two distributions of the fixed data are identical and independent of the circuit in that slot. Witnesses needed to specify $R$ belong solely to unmodified, undesignated slots and can be fixed with them as advice. A slot with the same bytes elsewhere by coincidence causes no conditioning. The tester just plugs the given circuit into its fixed slot, runs the proposed transformation and evaluates on $R$.

Consequently some **deterministic** circuit $C$ of polynomial size has

```math
 \mathbb E_{\nu} C-\mathbb E_{\mu} C \ge \gamma/(2d).
 \qquad (1)
```

The smaller bound allows rounding if needed. The size bound is independent of the distributions. The ideal depth weights pose no sampling requirement because one prefix is fixed in this existence argument. We need no directional correctness on a mixed intermediate tuple.

## From a gap for distributions to a decider

Take the finite game with rows all circuits of the allowed tester size and columns pairs $(y,z)\in Y\times N$, with payoff $C(z)-C(y)$. For every mixed column strategy the expected payoff of any row depends only on its two marginals. Apply (1) to those marginals, using independent slots in its proof even if the mixed column strategy couples $y,z$. Finite minimax gives a mixture of rows with payoff at least $g=\gamma/(2d)$ on every pair.

Take $`O((\ell+1)/g^2)`$ independent rows from the mixture. By the bounded variable tail inequality and a union bound over at most $`2^\ell`$ inputs, there exists a list whose empirical acceptance frequency on every promised input differs from its mixture mean by less than $g/3$. Fix it as advice. The largest YES frequency is strictly below the smallest NO frequency. A single integer threshold, also advice, decides the promise, reversing the sign of acceptance. When one side is empty a constant suffices. This is the standard minimax and finite sampling step. No efficient sampler for either hard distribution is assumed.

Finally use [Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) or ordinary pairwise affine isolation with a random width. Repeat independently enough times that a union bound gives a fixed polynomial list hitting a unique pruning on every satisfiable circuit of a given length. An unsatisfiable input gives only unsatisfiable prunings. OR the promise answers, after padding descriptions and witnesses as above. A positive unpromised answer on a satisfiable instance cannot hurt. This gives $\mathrm{NP}\subseteq\mathrm{P/poly}$ when (1) holds with the stated polynomial resources for every sufficiently large $\ell$.

## Parameters and verification

For the explicit lists take $`d=\ell^k`$ with an integer $k$ so large that $\delta(k+1)\lt k$. Then $`n=\ell^k(\ell+1)`$. The assumed score dominates $3/d$ by a growing polynomial factor, so we may use $\gamma=1/d$ for large $\ell$. This also works for explicit parity decision trees with any polynomial number of displayed leaves by listing the accepting paths, and more generally for filters permitting the requisite polynomial regional evaluation. A circuit describing an exponentially long list without that ability is outside the argument.

For unrestricted pruning circuits take $d=\lfloor a\log\ell\rfloor$ with $2/c\lt a\lt\alpha$ in the singleton case or $3/c\lt a\lt\alpha$ for forcing. If no cardinality promise is imposed, omit the upper constraint on $a$. Then $\log L,\log n=(1+o(1))\log\ell$ in the stated layout, $`2^d`$ is polynomial and is at most both $`L^\alpha`$ and $`n^\alpha`$ when needed. The gap is at least a positive constant times $1/\log\ell$. In both applications only circuits of the displayed product form are needed. These conclusions do not address inverse powers of $n$ for **arbitrary** polynomial-size pruning circuits without an efficient regional test.

**Checks.** [The exact program](../experiments/random_prefixes_in_hidden_affine_witness_graphs.py) exhausts 65,814 subsets through depth four and checks the dual laws directly through ten. At depth ten the zero tag and ten unit vectors occupy all eleven old first-one cells singly. They attain $1/6$ under the random singleton prefix test. In 4,640 intersections of explicit, possibly repeated systems with known hidden graph slices, the test using only unmodified slots agrees with enumeration, including 1,466 singleton hits. A toy filter on truth tables reacts only after two negative slots appear. Over 378 prefix and replacement combinations its six weighted scores are $2/7,2/7,1/2,9/14,11/14,13/14$. The first replacement alone shows no gain. This tests the need to let the distinguishing step vary. The toy filter does not meet the theorem hypothesis on all inputs.

[Lean 4.19](../lean/SingletonPrefixCharge.lean) proves the two recursive bounds on arbitrary trees of accepted and rejected leaves, and the scalar telescoping lemma, at trust zero with standard axioms. The size, coupling, minimax and complexity arguments are mathematical proofs. The filters in the prefix experiment are independent of that experiment's prefix in the all-YES case. The argument does not require the transformation to ignore the circuit description.

Compared the two Ben Daniel preprints above, the [earlier circuit isolation problem](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=4), and searches for prefix isolation, pruning with polynomially many affine components and minimax over indistinguishable YES and NO distributions. The single-system exponent is already covered by the October preprint. The proof here removes the list-size exponent for displayed unions, handles the fresh mask statistic and obtains every positive inverse-logarithmic constant for arbitrary pruning under the stated cardinality range. Priority is open. The nonuniform conclusion does not decide the uniform P versus NP question, including under an external equality $P=\mathrm{BQP}$.
