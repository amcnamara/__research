# Global moves chosen from the unsigned graph can miss the physical active region

Use the connected degree-nine bipartite expander on $n=2s^2$ raw bits, $`4\mid s`$, from the signed equality construction. Choose a balanced gauge $h$ and prescribe the edge sign $`h_u\oplus h_v`$. Each edge is encoded by its two padded implications. The resulting $m=9n$-clause formula has satisfying words $`h,\bar h`$. Let $`f_h(x)`$ count failed clauses, $`\pi_X`$ be the exact fixed-strength physical raw marginal, and $G$ denote passing the original test $`f_h(x)<\xi m/2`$. Here $`\xi\le1/2`$ is the NO gap. On this YES, $`\pi_X(G)\ge1-0.55^N`$ for $`N=\lceil\sqrt{10n}\rceil^2\le11n`$ selectors. The estimates hold for every legal layout of the remaining factors. [Expander and compiler constants](passive-escape-on-a-signed-expander.md) · [Physical raw-word guarantee](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

**Fixed flip masks.** For every sufficiently large $n$ in this family and every menu of at most $`2^{n/9}`$ masks chosen from the unsigned graph, there is a balanced signing such that every sequence of raw kernels preserving $`\pi_X`$, started at zero and using moves $`x\mapsto x\oplus a`$ from the menu, satisfies

```math
 \Pr_0(\text{visit }G\text{ by time }T)\le T2^{-n},
 \qquad C(\pi,Q_T)\ge 2^{n-2}/T .
```

The masks can have arbitrary sizes. The actual transition probabilities may use every sign, every physical weight and the current word, and the kernels may be nonreversible and time-inhomogeneous. The second bound permits returning any visited word by time $T$ with any conditional physical completion. When the fixed menu is explicitly listed, a deterministic algorithm polynomial in the graph and list lengths constructs a hard signing.

**Moves depending on the current word.** More generally specify any signing-independent directed graph of allowed transitions on raw words. If its maximum outdegree is polynomial, some balanced signing gives hit probability at most $`T2^{-2n/3}`$. At outdegree at most $`2^{n/32}`$ the corresponding bound is $`T2^{-n/5}`$. The actual invariant transition weights may still depend on the signing. In particular unsigned neighborhoods can use the present raw state to choose large, unrelated moves. These second claims give existence even when the transition graph is specified succinctly.

## A balanced signing for a list of candidate words

Let the bipartition have $`N_0=n/2`$ vertices in each layer. A degree-nine regular bipartite multigraph is a union of nine perfect matchings: Hall's condition follows by counting incident edges, and deleting a perfect matching leaves a regular graph. On the explicit double, the four defining shear permutations, their inverses and the identity also give the nine matchings directly, counting multiplicities.

Start with zero on the first layer and one on the second, then flip each bit independently with probability $1/4$ to obtain $h$. The two layer flip counts are independent copies of $`\mathop{\mathrm{Bin}}\nolimits(N_0,1/4)`$. By Cauchy–Schwarz the probability that they agree is at least $`1/(N_0+1)`$. Agreement is exactly the event that $h$ is balanced.

Fix any word $a$. The raw loss $`f_h(a)`$ counts edges where $a$ disagrees with the prescribed sign, equivalently the cut size of $`a\oplus h`$. On a single perfect matching these violations are independent and each probability is $3/8$ or $5/8$. If the count $Z$ on the matching is below $`N_0/9`$, the test $(1/4)^Z$ gives

```math
 \Pr(Z\lt N_0/9)\le \left[(23/32)4^{1/9}\right]^{N_0}<2^{-n/8}.
```

The strict inequality is $`23^{36}2^{17}<32^{36}`$. For $a=0$, every violation probability is $5/8$. Testing $(21/25)^Z$ gives

```math
 \Pr(Z<7N_0/12)\le\left[(9/10)(25/21)^{7/12}\right]^{N_0}<2^{-n/576}.
```

The last comparison follows by raising the bracket to power 288. For a list $`\mathcal Y`$ of candidate words, the probability of any of these failures on any of the nine matchings is at most $`9|\mathcal Y|2^{-n/8}+9\,2^{-n/576}`$. Whenever this is below $`1/(N_0+1)`$, a balanced $h$ exists with

```math
     f_h(0)\ge21n/8,\qquad f_h(y)\ge n/2\quad(y\in\mathcal Y).
 \qquad (1)
```

A list of $`2^{n/9}`$ words meets the condition for all large $n$. Complementing a word preserves its loss. Also $`f_h(y)\le9\min(d(y,h),d(y,\bar h))`$, so the clause bound simultaneously separates the candidates from both satisfying orientations.

For a listed $`\mathcal Y`$, fix the bits of $h$ one at a time, minimizing the conditional expected number of failed matching tests given exact balance. Its initial value is less than one by the same bound. To compute a conditional probability for one test, process the disjoint pairs of its matching. Accumulate their product weights in a table indexed by total ones in $h$ and the matching violation count. Each free left bit has integer weights $(3,1)$ for values $(0,1)$ and each free right bit has weights $(1,3)$. A fixed bit has a single allowed value. Read the row of weight $`N_0`$, divide its failing mass by its total, and sum over the tests. Among next values admitting balanced completions, some child has expected count no greater than the parent. At the final word the count is a nonnegative integer below one. Each table uses polynomially many entries with $O(n)$-bit integers. This constructs the signing at polynomial cost for polynomial menus.

## First exit from the passive ball

At the original constants the clamped two-chart inequality for the unnormalized physical word weights $W$ gives

```math
 W(0)\ge b_-^M,\qquad
 \frac{W(y)}{b_-^M}\le B^N\big[\lambda^{|y|}+2^N(2\lambda)^{f_h(y)}\big],
 \qquad B<2^{1/16},\quad \lambda\le2^{-96}.
 \qquad (2)
```

Its proof sums both selector phases and all defects. Signing changes the truth values in the two implications, retaining the same constants, numbers of clauses and degree. [Physical two-chart estimate](passive-start-raw-word-chains.md#two-bounds-after-fixing-a-raw-word)

Apply (1) to the fixed flip masks. Changing a bit can affect at most nine edge violations. Thus every word $x$ of weight below $n/32$ has loss greater than $`21n/8-9n/32=75n/32>\xi m/2`$. At the first exit from this ball, the new word is $`y=x\oplus a`$ with $`|y|\ge n/32`$ and $`f_h(y)\ge f_h(a)-9|x|\ge7n/32`$. The argument allows any number of earlier steps within the ball. Write $E$ for all words satisfying these last two inequalities. Summing (2) over at most $2^n$ words gives

```math
 \frac{\pi_X(E)}{\pi_X(0)}
    \le 2^{-21n/16}+2^{-259n/32}\le2^{-n}.
```

Initially $`\delta_0\le\pi_X/\pi_X(0)`$ pointwise. This domination persists under every kernel with invariant law $`\pi_X`$, so each time marginal puts probability at most $`2^{-n}`$ on $E$. A trajectory that ever passes must have entered $E$. A union bound proves the hit estimate. Cauchy–Schwarz on $G$ gives $`C(\pi,Q_T)\ge\pi_X(G)^2/Q_T(G)\ge2^{n-2}/T`$. At polynomial horizons the same event gives forward divergence from $`\pi_X`$ above the $0.57N$ sufficient tolerance: it is at least $`(1-Q_T(G))N\log(1/0.55)-\log2`$. Here invariance is required of the actual step kernel, including its probabilities of selecting moves.

## Counting all possible exits of a state-dependent move graph

Let the allowed outdegree be at most $`d_n`$, fix $`a<1/24`$, and take the inner ball $`|x|\lt an`$. The union $`\mathcal Y`$ of its possible next words has size at most $`d_n 2^{nH_2(a)}`$, where $`H_2`$ is binary entropy in bits. The ball bound follows by summing probabilities for independent Bernoulli($a$) coordinates. If this list satisfies the earlier union bound, choose the balanced signing from (1). Every inner word fails the passing test since $`21/8-9a>9/4`$. A first exit now has both $`|y|\ge an`$ and $`f_h(y)\ge n/2`$.

To price the passive contribution sharply use

```math
 \sum_{j\ge an}\binom nj\lambda^j
 \le \frac{2^{nH_2(a)}\lambda^{an}}{1-\lambda(1-a)/a}
```

when the denominator is positive. Indeed $`\binom nj a^j(1-a)^{n-j}\le1`$, and the ratio in the resulting geometric sum is $`\lambda(1-a)/a`$. This also covers nonintegral $an$. By (2) the guard-to-start ratio is bounded by a constant times $`2^{-n(96a-11/16-H_2(a))}+2^{-557n/16}`$. The active exponent uses at most $2^n$ words and $`f_h(y)\ge n/2`$.

For polynomial $`d_n`$ take $a=1/64$. The inequality $`64^{64}<2^8 63^{63}`$ gives $`H_2(a)<1/8`$. The list test succeeds and the passive exponent exceeds $2/3$. For $`d_n\le2^{n/32}`$ take $a=1/96$. Here $`96^{96}<2^9 95^{95}`$ gives $`H_2(a)<3/32`$, so $`H_2(a)+1/32<1/8`$ and the passive exponent exceeds $1/5$. The same first-exit argument proves both hit bounds and yields the corresponding exponential importance moments for physical completions.

## Ground-state gaps for a signing-independent transition graph

Take any of the fixed-menu or state-dependent support bounds above. Choose its hard signing and inner ball $A$, and let $`E\subset A^c`$ be the guard containing all allowed exits from $A$. Write $`\pi_X(E)/\pi_X(0)\le 2^{-\alpha n}`$. The proved exponents $`\alpha`$ are $1$ for the fixed menu of at most $`2^{n/9}`$ flips, $2/3$ for polynomial outdegree, and $1/5$ for outdegree at most $`2^{n/32}`$, for sufficiently large $n$. Every word in $A$ fails the passing test on this YES instance, so $`\pi_X(A)\le 0.55^N`$. [Physical passing mass](completing-raw-words-on-the-full-spin-reduction.md)

Let $H$ be a finite-dimensional Hermitian Hamiltonian with normalized ground state $`\Psi`$, ground energy $`E_0`$, and raw measurement law $Q$. Allow arbitrary ancillary registers. Assume that every nonzero matrix element changing the raw word follows the prescribed support graph, after taking the union over ancillary indices. The matrix entries may depend on the signing. If $`\pi_X/B\le Q\le B\pi_X`$ pointwise and $`B\,0.55^N<1`$, its first gap, counting multiplicity, satisfies
```math
 E_1-E_0\le \frac{\|H\|\,B\,2^{-\alpha n/2}}{1-B\,0.55^N}.
```
Indeed, write $`P_S`$ for projection onto raw event $S$, acting identically on the ancillas. The centered vector $`(P_A-Q(A)I)\Psi`$ has squared norm $Q(A)(1-Q(A))$ and is orthogonal to $`\Psi`$. Its energy numerator for $`H-E_0I`$ equals $`-\langle P_A\Psi,H P_E\Psi\rangle`$ by the ground-state equation and the exit support. Its magnitude is at most $`\|H\|\sqrt{Q(A)Q(E)}`$. Divide by the squared norm, use $`Q(A)\ge\pi_X(0)/B`$ because $`0\in A`$, and apply the guard ratio and the upper bound on $Q(A)$. Rayleigh's principle gives the displayed gap estimate. Thus even raw flips of arbitrary size face an exponentially small first gap for polynomial norm and distortion when their allowed support is signing-independent as specified. [Centered cut-vector calculation and its scope](passive-start-raw-word-chains.md#what-the-shell-implies-for-a-quantum-ground-state-readout)

## Preprocessing and a sign-derived move

If the signing supplies $b$ bits used to select one of $2^b$ precomputed libraries of at most $`m_0`$ masks, their union has size at most $`2^b m_0`$. The fixed-menu theorem applies whenever $`2^b m_0\le2^{n/9}`$. In particular polynomial-size libraries require linear signing information to escape on every instance in polynomial time under these invariant dynamics.

A random library independent of $h$ also admits a hard signing. Condition the gauge distribution on balance and the nine high-loss tests at zero. The conditioning event has probability at least $`1/[2(N_0+1)]`$ for large $n$. The probability of a low-loss test for any one fixed mask is now at most $`18(N_0+1)2^{-n/8}`$. Averaging over a random library of size at most $`m_0`$ produces one balanced signing on which its chance of having a bad mask is at most $`18(N_0+1)m_0 2^{-n/8}`$. If the realized library's step kernels preserve the target, the hitting bound is therefore $`T2^{-n}+18(N_0+1)m_0 2^{-n/8}`$.

Using the signs directly, a spanning tree recovers a satisfying gauge in linear time. At that word the active chart has $`W(h)\ge2^N b_-^M`$, whereas (1) and (2) give $`W(0)\le2B^N b_-^M`$. The exact heat bath on pairs $`\{x,x\oplus h\}`$ succeeds from zero with probability at least $`1-2^{1-15N/16}`$. At the common clamped-sampling strengths it has an expected-polynomial implementation. This is a search control on the planted equality family. Constructing a successful raw sampler on every YES of the original reduction remains open. [Exact pair heat bath](passive-escape-on-a-signed-expander.md#a-tree-gauge-gives-an-executable-half-size-update)

The checker compared 17,920 literal signed-formula losses with cut counts and verified 135 exact conditional matching tables independently by enumeration. The 18-site control left one failed matching test when its initial expected count exceeded one, although all aggregate word bounds held. The 32-site conditional-expectation construction passed every test. On 128 sites the checker visited all 42 reachable words inside the fixed-menu ball and all 183 distinct first-exit words, including exits after several composed flips. It also checked all 1,281 possible endpoints from the smaller ball on a state-dependent transition graph. [Reproducer](../experiments/unsigned_raw_move_menus.py)

    python3 -B experiments/unsigned_raw_move_menus.py
