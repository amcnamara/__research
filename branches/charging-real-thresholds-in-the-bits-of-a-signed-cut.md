# Charging real thresholds in the bits of a signed cut

December 17, 2026. BIAS, family 947, r1880.

**At $c=1$, a near-linear number of arbitrary real threshold tests per output bit can still be insufficient on the two genuine words.** Allow arbitrary symmetric gates in the same budget, hence also arbitrary mixtures of modular gates. Between tests allow fixed-depth AND, OR and NOT circuits. These bounds concern the dependence on input signs. They allow unlimited processing of the late data, coefficients, wiring and other information before considering those signs. There is no bound on threshold weights.

Here are two consequences, with $`m=2^k`$ the source arity in the [signed generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), any fixed correction size $h$, and $k$ sufficiently large.

* Fix the ordinary circuit depth, any constant bound on the degrees of the real polynomial threshold gates, and $`0\lt\epsilon\le1`$. No reader given $`m^{1-\epsilon}`$ special gates per output bit, even with $`2^{\gamma k^2}`$ ordinary size for a sufficiently small constant $`\gamma\gt0`$, can meet the [sufficient larger constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on all promised prints.
* At any fixed polynomial size one can replace that gate budget by $`m/2^{C\sqrt k}`$ for a sufficiently large constant $C$. The signed gap on the distribution below is at most $`2^{-m/2^{O(\sqrt k)}}`$ in magnitude, with the absolute value even allowed separately per old input **after** its expectation over measurements.

In both statements the special gates may depend adaptively on the answers to all preceding tests. They can occur anywhere, provided the depth bound holds on the ordinary parts after their output wires are cut. Each coordinate can have its own circuit. No shared transcript is assumed.

This concerns a restricted reader. On these instances $`m^{1-o(1)}`$ symmetric gates already give a perfect generating-side measurement prediction in the second regime. A direct polynomial solver bypasses the restriction. Neither outcome about RP follows.

## Inputs and costs

Fix positive integers $a$ and $d$ for threshold degree and ordinary depth. Use any integer $p$ in the range below. Define

```math
 \begin{aligned}
  \sqrt k &\le p\le k/(32ad), & R&=2^{16adp},\\[0pt]
  B &=\left\lfloor\frac{m}{8k^3pR}\right\rfloor, &
  S&=2^{p^2},\\[0pt]
  t&=\left\lfloor B/(4^p k^2)\right\rfloor, &
  T&=\left\lfloor B/(4^p k^{12})\right\rfloor .
 \end{aligned}
```

In particular $t$ and $T$ grow at least as fixed positive powers of $m$. For each of the $B$ columns compute

```math
 V_i(Y)=\prod_{j=1}^{p}\left(\bigoplus_{\ell=1}^{R}Y_{ij\ell}\right).
```

The inputs $Y$ are independent fair pins. In the old unique formula use a separate XOR chain for each parenthesis followed by a chain of ANDs per column. Use complete gates, pad short clauses on distinct other names by all sign choices and pin the remaining old positions. There are fewer than $`3BpR`$ positions needed before padding to $`\lfloor m/k^3\rfloor`$. Keep the outputs $`V_i`$ as distinct old sites. Only pin literals change with $Y$. Draw all the original measurements on **every** old site independently, including those reading partial computations. Use the same physical ordering and public sign changes across pin settings. No pin value is supplied except through the actual signed print.

Fix the remaining data, including any private coins. For each reported bit allow a binary adaptive procedure with $T$ tests. At a test one may use up to $S$ ordinary gates and wires to feed either an arbitrary symmetric function of at most $S$ bits or the sign of an arbitrary real polynomial of degree at most $a$ on at most $S$ bits. All ordinary computations have depth at most $d$ in unbounded AND and OR with free negations. Inputs can also be used directly. Allow an ordinary final answer at a leaf. Even different histories can use different circuits. Equivalently for the proof, after guessing one history we need only its list of ordinary circuits and specified tests, with no promise of an efficient way to obtain the list. This allowance concerns a lower bound. An actual positive sampler would still owe the uniform polynomial clock.

We will show a signed bound $`2^{-\Omega(t)}`$ for these parameters. For the first consequence take $`p=\lfloor\epsilon k/(32ad)\rfloor`$. For the second take $`p=\lceil C_0\sqrt k\rceil`$, with $`C_0`$ sufficiently large for the chosen polynomial. The denominators lost to $p$, powers of $k$ and $`4^p`$ all fit in the stated bounds by the formulas above.

## Exact test at one leaf

Partition the surviving inputs into $p$ rows. Call a product admissible if each factor is complex valued of modulus at most one and misses at least one row. Factors missing the same row can be combined. Measure the cost of a finite linear combination of such products by the sum of absolute coefficients in its displayed expansion. Costs multiply as upper bounds for products and add as upper bounds for sums.

Suppose each feed to a special gate can be computed by a decision tree of depth at most $`w=\lfloor(p-1)/a\rfloor`$. The gate's prescribed answer has indicator of cost $`S^{O_a(1)}`$. The same holds after further arbitrary restrictions.

For a real polynomial threshold first reduce to one threshold on the squarefree monomials in its feeds, constant included. There are $`D\le(S+1)^a`$ such features. One may use integers of $`O(D\log(2D))`$ bits each. Indeed shift to avoid ties on the finite Boolean domain and scale to unit margins. Among feasible weight vectors take the one of least Euclidean norm. It lies in the span of the tight signed rows, since a small step toward that span otherwise preserves all inequalities. Take a basis $A$ of tight rows. The vector is $`A^\top(AA^\top)^{-1}{\bf1}`$. Clearing by the positive determinant gives the bit bound by the determinant expansion, since the entries of the Gram matrix are bounded by $D$. A constant gate can be handled separately.

Expand each feature by the accepting paths of the at most $a$ trees multiplied together. Every resulting term touches at most $`aw\lt p`$ bits and thus misses some row. Assign the term to one such row. The desired test now says

```math
       \sum_{j=1}^p A_j\ge0,\qquad A_j\in\mathbb Z,\qquad |A_j|<2^L ,
```

where $`A_j`$ misses row $j$ and $`L=O(D\log(2D)+p+1)`$. The bit bound allows even all $`2^{aw}`$ path terms per feature. Reverse the signs and subtract one to test the opposite outcome.

The important point is an **exact** expansion of the test using only $`1+p(p+1)L`$ units of cost. Set

```math
                     b_i=\sum_{j=1}^p\lfloor A_j/2^i\rfloor .
```

We have $`b_L\le0`$ and $`2b_{i+1}\le b_i\le 2b_{i+1}+p`$. Therefore

```math
 {\bf1}_{b_0\ge0}
  ={\bf1}_{b_L=0}
   +\sum_{i=0}^{L-1}\sum_{x=0}^p\sum_{y=-p}^{-1}
                    {\bf1}_{b_i=x}{\bf1}_{b_{i+1}=y}.
```

This telescopes the nonnegativity tests, including negative local integers. For equality to $x$ take a modulus $q$ larger than every possible absolute difference and a primitive complex $q$-th root $`\zeta`$. Use

```math
    {\bf1}_{b_i=x}=
      \frac1q\sum_{v=0}^{q-1}\zeta^{-vx}
              \prod_{j=1}^p\zeta^{v\lfloor A_j/2^i\rfloor}.
```

The modulus may be huge. The coefficient mass is one. This is an analytical expansion, with no enumeration charged to the proposed reader. [Lean](../lean/ExpandingAPaidThreshold.lean) checks the telescoping identity and the equality expansion scaled by $q$ as `threshold` and `equalityCharacters`. In particular the cost does not involve an error parameter for a simulated comparison.

For a symmetric gate expand the sum of its feeds by their trees and distribute terms as before. Sum one equality per accepted weight to test either prescribed answer. This costs at most $`S+1`$. The argument also permits any Boolean function on a bounded number of feeds by its short tree.

## Making the feeds short

Here is the multi-switching calculation with the parameters used here. It uses the standard common partial decision tree of [Håstad as presented by Servedio and Tan, Theorem 3.4](https://toc.cs.uchicago.edu/articles/v018a004/v018a004.pdf#page=13). The coding detail matters because $w$ may be much smaller than the logarithm of the family size.

For a family of $F$ DNFs of width at most $w$, leave each variable free with probability $`\rho\le1/2`$ independently and otherwise fix it by a fair bit. Except with probability at most

```math
                   \sum_{u\ge t}(64\rho w F^{1/w})^u,                  \qquad (3)
```

there is a common decision tree of depth less than $t$ at whose leaves each formula has decision depth at most $w$. Complementing individual formulas permits CNFs too.

To see this, order everything. Run the canonical decision tree of a DNF by finding the first term not already falsified and asking every remaining variable in that term, even when an early answer would suffice. Stop if there is no such term or one has been satisfied. At a node of the common tree, if some formula has canonical depth greater than $w$, take a witnessing path for the first such formula and keep complete queried terms through the first time at least $w$ variables were queried. The common tree branches on **all** these variables in that order. It can take other answers than those on the witness. Continue at the resulting nodes. No variable is read twice along a common branch.

For a branch reaching $t$ queries, stop at the end of the first such group, choosing one bad branch deterministically. Let $u$ be its total number of queries. Encode the restriction by fixing those $u$ live variables to satisfy their literals in the terms which introduced them. Remove repetitions and contradictory terms inside a conjunction in advance. Record one formula index per group, at most $`u/w`$ indices. Per variable record its position in the current term, a term-end and group-end bit, the answer on the canonical witness path and the actual common branch answer.

At each step within a group, earlier rejected terms stay falsified by the old fixed bits, past actual groups and preceding witness values in this group. The current term is satisfied by the encoding since **all** its live variables were taken. It can therefore be found as the first satisfied term. Read the recorded positions to recover the new variables and change them to their witness values. At the end of the group switch its answers to the actual ones and proceed. The recovered sites were all originally live. This decodes the restriction. At fixed $u$, the term and group flags determine how many formula indices to read. The number of records is at most $`(16w)^u F^{u/w}`$. Each original restriction has probability at most $`(4\rho)^u`$ times that of the encoded restriction. This gives (3).

Consider a Boolean test of $`O_h(k^4)`$ reported bits with arbitrary final postprocessing. Fix one path in each of their adaptive computations, including a guess of each ordinary final answer. At most $`H=O_h(k^4)(T+1)`$ bits are guessed, so at most $`2^H`$ histories need checking. For each history the list of ordinary feeds and final gates now has size at most $`2^{2p^2}`$ for large $k$. Push negations through gates or keep complemented outputs. This changes the size by at most a constant factor, absorbed in this estimate since the original bound is $`O_h(k^4)(T+1)S`$.

Use $d$ successive independent restrictions, each of density $`\rho=2^{-8ap}`$ on the still free variables. Initially literals have depth one. At a leaf of the common tree for the layers processed so far, each next-layer gate is an OR of short trees or an AND of short trees. It is therefore a DNF or CNF of width at most $w$ by taking paths in the appropriate direction. In (3),

```math
         64\rho w F^{1/w}\le 64w\,2^{-8ap+4ap}\le 2^{-3ap}
```

eventually, using $`w\ge p/(2a)`$. Earlier common trees can simply be restricted and pruned. At each layer use (3) separately below all their leaves, at most $`2^{dt}`$ per history. Previously asked variables have fixed leaf values, so the fresh restriction on unused variables has the claimed distribution. Union bound over those leaves, all layers and histories. Since $`H=o(t)`$, except with probability $`2^{-\Omega(t)}`$ every history has a common tree of depth at most $`dt`$ with all its ordinary feeds and answer gates of depth at most $w$ at each leaf. Histories need not share a tree.

## Surviving columns pay for every history

Fix a binary mask $v$ on the columns with at least $`B/3`$ ones. We claim that for every Boolean test $G$ of the indicated number of separately computed bits,

```math
          \left|\mathbb E_Y (-1)^{v\cdot V(Y)}G(Y)\right|
                  \le 2^{-\Omega(t)}.                                  \qquad (4)
```

The same holds for a sign or a test with values in $`[-1,1]`$. The test may depend on the entire chosen $v$.

Call a selected column intact if all $p$ of its parities retain at least one live variable after the $d$ restrictions. Each column fails with probability at most $`p\exp(-R\rho^d)=o(1)`$, independently between columns. The probability of losing at least $`B/12`$ of the selected columns is $`2^{-\Omega(B)}`$ by a union bound over subsets of columns. We tolerate the loss of entire columns. This is why the number of copies $R$ need not be comparable to the desired exponent in (4).

Fix a restriction passing both tests. Sum over histories and common leaves with the probabilities of the leaf assignments. At one leaf the common queries cost at most $`dt=o(B)`$ more columns, leaving at least $`B/5`$ intact selected columns. The leaf is a subcube. Do **not** condition on the claimed special-gate answers. Keep their indicators in the integrand. Ordinary final answers at the leaf use short trees and their indicators are sums of at most $`2^w`$ path indicators. Every such path misses a row. Hence the cost at each history and leaf, including all answer tests and the prescribed final value, is at most

```math
                  S^{O_a(H)}=2^{O_{a,h}(k^6(T+1))}=2^{o(t)}.
```

The guessed answers determine the final value. Exactly one history is valid at every input. For each history separately the leaves have total probability one.

In each retained column keep one free variable per row and average over all others last. The target sign then becomes generalized inner product on at least $`B/5`$ columns, up to input flips and a constant. Its correlation with any admissible product is at most

```math
             (1-2^{1-p})^{(B/5)/2^p}\le \exp(-2B/(5\cdot 4^p)).
```

Indeed apply Cauchy–Schwarz one row at a time, removing its missing-row factor and duplicating the row with conjugation on one copy. On the final cube the mixed difference of one product bit is the product of the $p$ differences, one with probability $`2^{-p}`$ and independent across columns. The argument works for bounded complex factors. This is the [same cylinder estimate](when-the-printed-address-reader-combines-overlapping-views.md#a-family-with-nonzero-mixed-differences) used for a shared transcript, now applied to the terms of an exact expansion. It pays for the entire cost above and all $`2^H`$ histories. Averaging over restrictions, with unit cost on failures, proves (4).

## Return to the two solutions

Use the [reserved comparison](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) with signs zero on repeated hits, and let $`\Delta_Y`$ denote its actual mean minus its substituted mean at a fixed pin setting. Take any fixed sign $`\sigma(Y)`$, in particular the sign of this difference. Freeze the reporting tape. Split by the exact support and correction description $e$, with $`O_h(k)`$ bits, without conditioning on the match. Use a fixed convention for invalid codes. For this support reserve one untouched private measurement per aggregate bit, including avoidance of answer names, internal names and copies. Write $`U`$ for the $`26k`$ by $B$ matrix of coefficients on the old positions $`V_i`$ in those reservations. Freeze everything other than $Y$ and $U$. They are independent uniform.

The actual address on the measured coordinates has the form $`Z_0(Y)+U V(Y)`$. The substituted address is uniform. Fix a candidate $z$. The two proposed readings, including the correction's arguments, are independent of $U$ at fixed $Y$ on the indicated support. Indeed the replaced answers needed to produce $z$ use only the other summands and markers. The later raw address rows have zero coefficients on the old and measurement positions. All other early positions are common. This is the same avoidance needed for the [XOR of majorities comparison](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#a-second-measurement-of-the-same-bit).

For this $z$ only the array changes, and its change vector is fixed independently of $Y$ and $U$. In the [physical calculation](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#a-single-prime-power-in-the-reporting-circuit) there are at most $`O(k^4)`$ such positions. Therefore the ordinary parity sign times the indicator of the reported code is a bounded test $`G_U(Y)`$ of at most $`O_h(k^4)`$ separately reported bits. All other factors, including distinctness, $`\sigma(Y)`$ and the correction sign prescribed by $e$, are bounded by one and independent of $U$. The hypothesis covers the reported bits as functions of the pins for every frozen draw, including draws outside the promises.

Expand the difference $`{\bf1}_{Z_0(Y)+UV(Y)=z}-2^{-26k}`$ in nonconstant characters of the address. Each term, apart from the Fourier normalization, is of the form

```math
 \mathbb E_{Y,U} A(Y)(-1)^{b^\top U V(Y)}G_U(Y),
          \qquad b\ne0,\quad |A|\le1 .
```

Move the expectation over $U$ inside and use Cauchy–Schwarz in $Y$. The squared magnitude is bounded by

```math
      \mathbb E_{U,U'}\mathbb E_Y
           (-1)^{b^\top(U+U') V(Y)}G_U(Y)G_{U'}(Y).
```

The product uses at most twice as many output bits, still within (4). The mask $`b^\top(U+U')`$ is uniform, of weight at least $`B/3`$ except with probability $`2^{-\Omega(B)}`$. Apply (4) for each good pair of matrices, without assuming any independence of the circuits from their coefficients. Thus every character costs $`2^{-\Omega(t)}`$. The numbers of candidates, modes and codes cost only $`2^{O_h(k)}`$. Restoring the tape and all frozen choices gives

```math
                   \mathbb E_Y|\Delta_Y|\le 2^{-\Omega(t)} .
```

The [transfer on the printed family](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would force $`|\Delta_Y|\ge m^{-1}`$ for every old input under the larger guarantee. It already accounts for all bad draws and uses the same returned rule in both evaluations. This proves the exclusion on genuine inputs.

### An implicit response

For a [cut given by its values](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice), it suffices that each answer on a **fixed arbitrary dummy word** meet the same per-bit budget, on a shared tape. Here is why a comparison needs only polylogarithmically many such answers even though the recovered support may change. The dummy words used for discovery need not be sparse.

For a valid function $F$ on $N$ positions, let $I$ be the variables in its nonlinear multilinear monomials over the binary field. Then $`|I|\le h`$. Fix $`O_h(\log N)`$ subsets $U$ such that for each $I$ this small and each $`i\notin I`$ some subset contains $i$ and avoids $I$. Independent fair subsets work by a union bound. For each $U$ take $`O_h(\log N)`$ fixed pairs of words $`a',b'`$, the first supported on $U$, realizing on every possible $I$ all assignments consistent with that support requirement. Again random pairs suffice since each required pattern has probability at least $`2^{-2h}`$. Test

```math
              F(0)+F(a')+F(b')+F(a'+b')
```

in the binary field. All answers vanish if $U$ misses $I$. Otherwise on $I$ take $`a'`$ to be a single site in the intersection. The derivative at this site is nonconstant, so one choice of $`b'`$ gives one. Delete all sites in every subset having only zero tests. Exactly $I$ remains. This uses $`O_h(\log^2 N)`$ fixed evaluations.

Use the ordinary coefficients $`F(0)+F(e_i)`$ and the table obtained by subtracting that linear part on the recovered sites. This works because every nonlinear term is on those sites. If discovery gives too many sites take the empty set and use the same prescription. This defines a valid cut even on failed draws. For any one guessed support and description, checking the match and its changed parity requires only the discovery answers, evaluations on the guessed support and the singletons at the support and changed array positions. This is an arbitrary test of $`O_h(k^4)`$ fixed answers. Thus the preceding proof applies. This per-answer argument differs from assuming a single small circuit for the whole list of values.

## Cost comparison

[Kumar, ITCS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/LIPIcs.ITCS.2025.68/LIPIcs.ITCS.2025.68.pdf#page=7) gives the restriction strategy for generalized inner product on parity cells and considers strengthening the input by extractors. The [full version, Sections 2.1 and 4](https://arxiv.org/pdf/2501.02653#page=18) grants bounds with $`n^{.99}`$ symmetric gates or $`n^{.49}`$ threshold gates on $n$ inputs. I used the plain parity cells here. It is enough that a constant fraction of selected columns survive. For thresholds the exact sum of characters avoids requiring tiny error in a simulated comparison after guessing many prior answers. In particular the test at exponent $`.99`$ here allows the two gate types together, arbitrary threshold weights and any fixed threshold degree. This is a bound on the response in this problem. No pseudorandom generator or priority claim is needed.

On the same source, given the generating layout, compute all $`Bp`$ parity cells by symmetric gates. Prefix products for the AND chains are ordinary ANDs on those answers. The XOR prefixes themselves occur in the raw measurements but their contributions are fixed linear combinations of the original pins and can be collected first. Therefore one further symmetric gate computes any prescribed linear measurement of the true old word, including its constant. Agreement with the first candidate bit gives unit real mean and zero uniform mean using the sign of agreement. This takes $`Bp+1`$ special gates, a factor of order $`p4^p k^{12}`$ above $T$, with polynomial ordinary resources. For $`p=\Theta(\sqrt k)`$ this confirms the near-linear exponent, without an exact threshold claim.

On the anonymous signed print, collecting complete paddings and guessing the zero guard lets a polynomial procedure propagate the pins and all functional gates. A further signed guess at a differing array position and verification of both words works as in the [direct scan](one-changed-sign-at-the-genuine-sat-address.md#gates-and-signs). Thus unrestricted preprocessing still defeats the example.
