# One heat-bath sweep underproduces defects on its first color

Consider the connected signed Margulis equality source on $n=s^2$ vertices. Recover the sign word $h$ from the printed edge parities. In coordinates $`X=x\oplus h`$, the homogeneous active target is $`P_t(X)\propto t^{|\partial X|}`$ for fixed $`0\lt t<1`$, counting parallel edges and omitting loops. Start at either constant word and perform one ordered greedy-color heat-bath sweep. For any fixed $t$, the relative importance second moment against the active target is exponential in $n$, including for a fair mixture of the two starts. The coloring and order can depend on the entire formula. A polynomial mixture may use different greedy colorings. [Signed clauses, exact odds and sweep probabilities](sampler-counterexamples.md#a-proposal-using-the-recovered-phases)

## An event seen on the first color

Write $I$ for the first class, $`m=|I|`$. It is maximal independent because every vertex assigned a higher color saw an earlier neighbor of the first color. Thus $`m\ge n/9`$. At a vertex of degree $`d_v`$ let
```math
 g_d(j)=\frac{t^{d-j}}{t^j+t^{d-j}},\qquad p_v=g_{d_v}(0),\qquad
 \eta=\frac{t^{14}(1-t^2)}8,\qquad c_t=\eta^2/18 .
```
Here $j$ counts incident edges to ones with multiplicity. In a sweep from zero, the final spins on $I$ are independent Bernoulli($`p_v`$). Starting from one gives their complements. The following colors never revisit these sites.

Under the target, fix arbitrary values at any other sites of $I$. At each remaining $`v\in I`$ **both spin values have conditional probability at least $`p_v+\eta`$**. Choose a neighbor $u$ of $v$. The conditioning leaves $u$ free, and its probability of either value is at least $`t^8/(1+t^8)\ge t^8/2`$ by averaging its full single-site conditional. When $`X_u=1`$ the full conditional at $v$ is at least $`g_{d_v}(1)`$, and otherwise at least $`p_v`$. For $`2\le d\le8`$,
```math
 g_d(1)-g_d(0)=
 \frac{t^{d-2}(1-t^2)}{(1+t^{d-2})(1+t^d)}
 \ \ge\ \frac{t^6(1-t^2)}4 .
```
For $d=1$ the difference is $(1-t)/(1+t)$ and obeys the same bound. Averaging proves the claim for one. Exchanging zeros and ones proves it for zero under the same pinned values. This argument requires only a neighbor outside the read set. Neighbors of different read sites may coincide.

Let $`S=\sum_{v\in I}X_v`$ and $`a=\sum_{v\in I}p_v`$. Use the event
```math
              a+m\eta/2\ \le S\le\ m-a-m\eta/2 .
```
Under $`P_t`$ sequentially reading $I$ couples its one count from below to a sum of independent Bernoulli variables with probabilities $`p_v+\eta`$ using fresh uniform numbers. The zero count has the same lower comparison. Hoeffding's inequality gives event probability at least $`1-2e^{-m\eta^2/2}`$. Under either starting orientation, the relevant one-sided tail of the independent first-color variables has probability at most $`e^{-m\eta^2/2}`$. This detects the bias inside a recovered phase even though the sweep passes the earlier phase-ball test.

For $R$ component-specific colorings intersect their events. The target mass is at least $`(1-2R e^{-c_t n})_+`$, and every proposal component assigns the intersection mass at most $`e^{-c_t n}`$. Cauchy–Schwarz on that event gives
```math
                   C(P_t,Q)\ \ge\ e^{c_t n}(1-2R e^{-c_t n})_+^2 .
```
This proof works on every loopless graph of maximum degree eight and minimum degree at least one with the stated equality law. The expander supplies the connected signed SAT family and the phase concentration used below.

## Transfer at sufficiently strong fixed compiler parameters

The active theorem holds at the specified active odds without further parameter choices. For a full physical counterexample including the passive proposal component, fix the source penalty $`\lambda`$ at the compiler value, $`t=2\lambda/(1+\lambda^2)\le2^{-95}`$. Choose balanced signs $`|h|=\lfloor n/2\rfloor`$. The selector equality multiplicity $J$ and the bridge length $K$ can then be fixed independently of $n$ to give exponential full physical second moment. The proposal may use any mixture weights on the active sweeps and the passive product of raw source bits of bias $`\lambda/(1+\lambda)`$, followed by arbitrary physical completions.

Let $`Z_0,Z_1`$ be the isolated Boolean partitions with homogeneous selectors. The physical bridge factor after common scales lies between $`b_-^M`$ and $`b_+^M`$, with $`\rho=b_+/b_-\to1`$ as $K$ grows. At fixed other bits, changing $j$ selectors from their majority assignment incurs at least $`(Jh_{\rm sel}-B)j`$ additional violations, where $`h_{\rm sel}>0`$ is the selector expansion and $B$ the work load. Consequently, for every source event $F$,
```math
 \pi_{\rm src}(F)\ge
 \rho^{-M}(1+\lambda^{Jh_{\rm sel}-B})^{-N}\frac{Z_1}{Z_0+Z_1}\,P_t(F).
```
The numerator retains homogeneous active selectors and the denominator sums both majorities. At the stated $`\lambda`$, $`Z_0\le(1+\lambda)^{2N}\le2^N\le Z_1`$. Here $`N\le16n`$ and $`M\le D_0 N`$ with $`D_0`$ fixed after $J$ and the edge repetition are chosen. First take $J$ so $`16\ln(1+\lambda^{Jh_{\rm sel}-B})\le c_t/8`$. Then take $K$ so $`16D_0\ln\rho\le c_t/8`$, also meeting the compiler's baseline requirements. This yields $`\pi_{\rm src}(F)\ge\frac12 e^{-c_t n/4}P_t(F)`$. [Minority-selector and bridge estimates](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Intersect the first-color events with the union of the radius-$`n/64`$ balls about the two solutions. Its active probability tends to one for polynomial $R$. Indeed a nearer-phase defect set of size $j$ has boundary at least $`\beta j`$, with $`\beta>9/20`$. The active mass outside the balls is at most $`2t^{\beta n/128}(1+t^{\beta/2})^n=o(1)`$. In the balls, the raw word has at least $`\lfloor n/2\rfloor-n/64`$ ones. A union bound gives the passive product probability at most $`2^n(\lambda/(1+\lambda))^{\lfloor n/2\rfloor-n/64}\lt e^{-n}`$ for large $n$. Thus the full proposal assigns the intersection at most $`2e^{-c_t n}`$, and the physical target assigns it at least $`\frac14 e^{-c_t n/4}`$ for large $n$. In particular $`C(\pi,q)\ge e^{c_t n/2}/32`$. This transfer uses the specified fixed $J,K$ inequalities. [Expansion, phase law and source size](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

## Finite checks

    python3 -B experiments/expander_color_sweep_active_moment.py

On a single edge the fair-phase sweep is exact. At the illustrative odds $t=1/2$, direct enumeration on side three gives full active second moment $1.199526167$ and first-color marginal moment $1.133558661$ to nine decimal places. On side four the checker sums all 65,536 words, tests 384 exact one-site conditional probabilities on the six first-color sites and obtains projected moment $1.109276578$. The least excess over the frozen-neighbor probability on that class is $0.002803977$. The code also checks all eight degree inequalities at the compiler-scale odds $`2^{-95}`$ and at $1/2,9/10$. [Exact enumerator](../experiments/expander_color_sweep_active_moment.py)
