# A semidefinite test of the genuine gap without any selected noise

BIAS, r1878, December 17, 2026. Consider one proposed parity law on an actual signed print. Add **one failed-clause count** to its claimed excess on a table of candidate pairs. The resulting matrix is nonnegative exactly when the law attains its target on the genuine pair. A low ordinary rank bound for this matrix is automatic. Could a small positive semidefinite factorization establish the larger gain?

On some prints **every law that succeeds needs large positive semidefinite rank in this test**. This remains true for a single, explicitly known winning diagonal after the two words have been found. That last case also shows why the rank bound does not rule out an unrestricted algorithm.

## The table and the claim

Use $`c=1`$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old positions and the [signed protected printer](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), including [the public checks](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights). Fix the correction bound $h$. For each print let $`P(A_0,A_1)`$ be the probability that a single law on the permitted cuts separates two proposed strings. The law can be chosen with full knowledge of the print, even nonuniformly. A cut is a parity with an arbitrary Boolean correction on at most $h$ positions. Write $`L(A_0)`$ for the number of violated printed clauses on the first string.

The old formula below has a unique solution. Row $`(s,\sigma)`$ and column $Y$ of the table fix all its inputs, including an internal switch $s$. Complete all old gates correctly. With the separate outer guard zero, compute the **actual** affine measurements of this old word, all other gates and both final array choices. Retain the two completions $`A_0,A_1`$ even at an entry where they coincide. The correspondence uses the layout, and transports all signs, permutations and copies. For $`0\le\beta\le1`$ form

```math
  M((s,\sigma),Y)= P(A_0,A_1)-\beta+L(A_0).                      \qquad (1)
```

For every fixed $`0\lt\eta\le1`$ and all sufficiently large $k$ there are such prints with the following properties. Write

```math
  R=\frac{n\log\log n}{(\log n)^{4+4\eta}} .
```

* The table contains the actual distinct pair. Every other entry has $`L(A_0)\ge1`$. Thus $`M\ge0`$ entrywise if and only if the **actual** separation probability reaches $`\beta`$.
* The ordinary real rank of $M$ is polynomial in $m$ for every law.
* For some $`C_h`$ independent of $k$, if $`\beta\ge 1/2+(C_h+1)\sqrt{k}/m`$ and $`M\ge0`$, then its real positive semidefinite rank is $`2^{\Omega(R)}`$ or larger. This refers to the smallest size of two families of positive semidefinite matrices whose trace products give the entries. The bound is also valid with any fixed positive constant in place of the extra one.

The scale in the last assertion is the [sufficient scale](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). The constants here give no sharp threshold. The number of rows of (1) is $`2^{O(R)}`$. The factorization test therefore costs an exponential in the whole row description length up to constants in the exponent.

## Removing the noise from the chosen positions

A special feature of the comparison is its small absolute margin. A fixed amount of ordinary noise can already introduce too many genuine failures, as in the [earlier planted comparison](tiny-shifts-on-the-planted-public-activation-rows.md#prior-bounds-and-the-changed-step). I use the noisy matrix factorization of [Kothari and Lin, version 2, Fact 3.1 and Lemma 3.3](https://arxiv.org/pdf/2612.02300v2#page=8) on a larger matrix. I first tensor in all the data characters needed to **square** a truncated detector of no selected flips. This restores the correct conditioning to high absolute accuracy. No conditional probabilities are assigned to events of signed mass zero.

Take $N$ groups, a fixed number $b$ of bits per slot and $B$ slots per group. Choose $B$ a power of two of order $`(\log N)^{2+2\eta}`$. Let $`\sigma\in[B]^N`$ select one slot per group, and $Y$ contain all $`bNB`$ bits. They are independent uniform. Denote the $`bN`$ selected bits by $`Y_\sigma`$. Take any signed density $D$ on the logical $`bN`$ bits relative to uniform satisfying

```math
  \mathbb E D=1,\quad \|D\|_\infty\le2^{bN},\quad \mathbb E[D f^2]\ge0 \quad\text{if every character of } f \text{ meets at most }d\text{ groups},
```

where $`d=\Theta(N)`$ and $`d\le N`$. Write $`\Lambda(U)=\mathbb E_{\sigma,Y} D(Y_\sigma)U(\sigma,Y)`$ and $`H=N\log\log N`$. I claim that for some $`c_0,c_1\gt0`$ and every entrywise nonnegative $U$,

```math
  \mathrm{rank}_{\mathrm{psd}}(U)\le2^{c_0 H} \quad\Longrightarrow\quad \Lambda(U)\ge-2^{-c_1 H}\|U\|_\infty.                            \qquad (2)
```

All entrywise suprema here and below are over the **entire** table in question, including entries of either sign of the density. For (2) take $`\|U\|_\infty=1`$ by scaling and discard the trivial zero case.

Draw $X$ uniformly on the ambient cube and produce $Y$ by flipping each bit of $X$ independently with probability $`\delta=(\log N)^{-\eta}`$. Both are independent of the selector. Put $`\rho=1-2\delta`$, let $t$ count flips in the selected slots and let $`p_0=(1-\delta)^{bN}`$. On no selected flip the selected inputs coincide and $Y$ remains uniform conditional on the selector. Hence

```math
  \Lambda(U)=p_0^{-1}\mathbb E D(X_\sigma){\bf1}_{t=0}U(\sigma,Y).
```

Take $`a=\lfloor\eta d/100\rfloor`$ and replace the indicator by $`J_a(t)^2`$, where

```math
  J_a(t)=\sum_{i=0}^{a}(-1)^i\binom ti =\begin{cases}1&t=0,\\[0pt](-1)^a\binom{t-1}{a}&t\ge1.\end{cases}
```

The equality follows by Pascal's identity. This is exact up to and including $`t=a`$. Thereafter the square is at most $`4^{bN}`$. The absolute error, including the division by the conditioning probability, is at most

```math
  p_0^{-1}2^{3bN}\Pr(t\gt a) \le 2^{O(N)}\delta^{a+1}=2^{-\Omega(H)}.                     \qquad (3)
```

Use a union bound on the sets of $`a+1`$ selected flip locations. No cancellation or small post-noise conditional value is assumed.

### Keeping the square after taking a conditional mean

Expand $`J_a`$ in characters of the selected mismatch bits. The degree is at most $a$, and the sum of absolute coefficients is at most $`2^{bN}`$. Indeed each $`\binom ti`$ sums conjunctions of $i$ specified flips, and each conjunction has character coefficient sum one in absolute value. On each coordinate the mismatch character is the product of its pre-noise and post-noise characters. Use a column vector $`v(Y)`$ containing all distinct lifts of the characters of degree at most $a$ on $`bN`$ bits through **all** selectors. Its length $q$ satisfies $`q\le 2^{bN} B^a`$, since a support has to choose slots only in its touched groups. There is a column vector $`u_\sigma(X)`$ with

```math
  J_a(t)=u_\sigma(X)^\top v(Y),\qquad \|u_\sigma(X)\|_2\le 2^{bN}.
```

It places each character coefficient times the corresponding selected character of $X$ at its lifted location. Thus $`u_\sigma`$ uses at most $a$ selected groups per term.

Let $r$ be the positive semidefinite rank. By the cited balancing fact write $`U(\sigma,Y)=\mathrm{tr}(P_\sigma Q(Y))`$ with positive semidefinite factors of size $r$, using the maximum operator norms $`\|P\|\|Q\|\le r`$. Apply the cited noisy factorization lemma to

```math
  \widetilde Q(Y)=v(Y)v(Y)^\top\otimes Q(Y).
```

It has size $`rq`$ and maximum operator norm at most $`q\|Q\|`$. For $`p=\lfloor d/2\rfloor\ge2`$, the lemma gives one real matrix function $G$ independent of the choice of row such that

```math
  \begin{aligned} \mathbb E[\widetilde Q(Y)\mid X]&=G(X)G(X)^\top,\\[0pt]
    \sum_\alpha |\alpha|^p\|\widehat G(\alpha)\|_F^2 &\le r q^2\|Q\| \left(\frac{\kappa p\log^2 p}{\log(1/\rho)}\right)^p. \end{aligned}
```

Here the Fourier characters are on all the ambient bits, and $F$ in the norm denotes Frobenius. The conditional mean of $`J_a^2 U`$ given $`X,\sigma`$ is now exactly

```math
  \left\|\left(u_\sigma(X)^\top\otimes P_\sigma^{1/2}\right)G(X)\right\|_F^2. \qquad (4)
```

For each $`\sigma`$ keep the characters of $G$ touching at most $`d-a`$ **selected** groups, meaning groups where they touch the actual selected slot. Write $`G_\sigma^0`$ for this part and $`G_\sigma^1`$ for the remainder. After the replacement $`G\mapsto G_\sigma^0`$ in (4), fix every unselected bit of $X$. Each entry inside the norm now has logical group degree at most $d$. Its square has nonnegative mean against $D$.

For a character of weight $j$, the chance of meeting more than $`d-a`$ selected groups is at most

```math
  \frac{\binom jp}{\binom{d-a}{p}}B^{-p} \le \left(\frac{C j}{Bd}\right)^p .
```

Count subsets of $p$ supported positions in distinct groups selected simultaneously. Each such subset has probability $`B^{-p}`$, and on the event at least $`\binom{d-a}{p}`$ such subsets occur. Thus Parseval and the moment bound give

```math
  \begin{aligned} \mathbb E_{\sigma,X}\|G_\sigma^1\|_F^2 &\le r q^2\|Q\|\left(\frac{C'(\log N)^2}{B\delta}\right)^p\\[0pt]
    &\le r q^2\|Q\|\big(C''(\log N)^{-\eta}\big)^p . \end{aligned}
```

The full and retained factors each have mean squared Frobenius norm at most $`r q^2\|Q\|`$ by taking a trace and applying Parseval. Bound the difference of squared norms by the product of the norm of the difference and the sum of the norms. Applying Cauchy–Schwarz, the bounds on $`D,u_\sigma`$ and $P$, and dividing by $`p_0`$, we lose at most

```math
  2^{O(N)}r^2 q^2 \big(C''(\log N)^{-\eta}\big)^{p/2}.             \qquad (5)
```

In bits the coefficient of $`\log_2\log N`$ coming from $`q^2`$ is at most $`2a(2+2\eta)\le0.08\eta d`$. The saving is $`\eta p/2\ge0.25\eta d-O(1)`$. This leaves a strictly positive multiple of $H$ even after paying $`r^2`$ for small enough $`c_0`$. Together with (3) this proves (2).

### Signed multipliers

A rectangle is an indicator $V$ of a product of row and column sets. If $`\Lambda(V)=0`$ and $K$ is an arbitrary real matrix, then for some $`c_2\gt0`$,

```math
  \mathrm{rank}(K)\le 2^{c_2H} \quad\Longrightarrow\quad |\Lambda(VK)|\le 2^{-c_2H}\|K\|_\infty .                             \qquad (6)
```

Products of functions here are entrywise. Scale $`\|K\|_\infty`$ to one. By choosing a maximum absolute determinant minor of order $`\mathrm{rank}(K)`$, expand every row in those chosen rows. All coefficients have magnitude at most one by row replacement and Cramer's rule. This expresses $K$ as a sum of $`\mathrm{rank}(K)`$ products $`f(\sigma)g(Y)`$ of functions bounded by one. Both $`V(1\pm fg)`$ have nonnegative rank at most two by expanding

```math
  1\pm fg=((1\pm f)(1+g)+(1\mp f)(1-g))/2 .
```

They have sup norm at most two and positive semidefinite rank at most two by diagonal factors. Apply (2) to both signs and sum, taking $`c_2`$ small. This proves (6). A sum of polynomially many such rectangles costs only a polynomial factor. In particular the absolute bounds on all tail values required for (3) hold on every term in this argument. A bound only at the honest assignment would not suffice.

## The old formula and its two kinds of inputs

Choose a connected cubic bipartite graph on $v$ vertices with $`e=3v/2`$ edges and edge expansion at least $`1/16`$. As in the [odd-charge control](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input), [Marcus, Spielman and Srivastava, Theorem 5.5](https://arxiv.org/pdf/1304.4132#page=9) gives sizes doubling from the complete bipartite graph on three plus three vertices. Request odd parity at one vertex and even at all others. No assignment of the edge bits meets all requests, since summing counts every edge twice.

On the original edge cube take $`d_0=\lfloor e/256\rfloor`$. Define a normalized signed functional on characters of weight at most $`2d_0`$ by assigning zero to noncuts, and to the cut of a smaller shore $T$ the sign $`(-1)^{\sum_{i\in T} c_i}`$ for request bits $`c_i`$. Set heavier moments to zero. By expansion each such smaller shore has size at most $`32d_0\le e/8`$ and is unique by connectedness. The Gram matrix on characters of weight at most $`d_0`$ is positive semidefinite. Partition characters into classes modulo cuts. Across classes all entries vanish. Inside each class, the three shores for any triangle have symmetric difference with empty boundary and size at most $`3e/8\lt v`$. The difference is empty, so the three signs multiply to one. Consequently each diagonal block is a rank-one sign Gram matrix.

Use two logical bits at each vertex, $`b=2`$ and $`N=v`$. Read them as two designated incident edge bits. Decode the third by taking their parity plus the vertex request. Push the signed functional forward by taking those two designated bits at every vertex. The resulting density $D$ meets (2)'s hypotheses for $`d=\lfloor d_0/2\rfloor`$. A monomial on $d$ groups uses at most $`2d`$ edge bits, and inversion bounds the density by $`2^{2N}`$ since every character mean has magnitude at most one.

For each edge, the two decoded endpoint bits must agree. Their mismatch has signed expectation zero. Indeed the discrepancy at an endpoint from the original edge bit is either zero or that vertex's parity defect. A sum of one or both endpoint defects has mean sign one by the moment on the corresponding cut. More precisely **each direction of disagreement has zero signed mass**. Both are nonnegative indicators on two groups, hence have nonnegative signed means by applying positivity to their squares, and their sum has mean zero. The directed check matters when a failed equality has been split into ternaries.

Store $`\log_2 B`$ selector bits and $B$ two-bit slots at each vertex. Each edge has $`B^2`$ possible selected slot pairs. Encode the following proper old formula.

* With $`s=0`$, clamp all selector and data bits to zero by separate implications. Keep a binary prefix tree of conjunctions per selector to test all its values, using $`O(B)`$ gates. For each edge and pair of choices compute the AND of $s$ and the two corresponding selector tests. All these gates use row inputs only.
* Compute the third bit of every slot as above. These gates use column inputs only. If a pair's AND is one, require agreement of the two corresponding decoded bits by two ternaries. These are the only clauses that can fail on the active rows when the definitions are evaluated correctly.
* Use exact gate definitions, expand shorter clauses by both polarities on distinct spare positions as necessary, and pin unused positions to zero. On a false short clause this expansion loses exactly one printed clause. Use separate names for outputs. All gates are deterministic on their inputs.

For $`s=1`$ all edge checks cannot hold. For $`s=0`$ there is just the clamped input and its unique extension. Write $`W(s,\sigma,Y)`$ for the old word including the inputs and all the correct gates, whether or not the checks pass. On $`s=1`$, every possibly nonzero violation $V$ is a rectangle, selecting the required pair of indices and one direction of disagreement in the data. Conditioning on $`\sigma`$, the unselected data are uniform and the selected data have signed density $D$. Hence $`\Lambda(V)=0`$ by the directed check. The number of positions and clauses before padding to $n$ is $`O(NB^2)`$. By doubling sizes one can choose $`N=\Theta(n/(\log n)^{4+4\eta})`$ to fit, giving $`H=\Theta(R)`$.

One can instead use $`b=1`$ with one logical bit per edge, guarding each parity request for all $`B^3`$ choices with a data-only XOR of two bits and a guarded comparison with the third. The original edge functional works, and each wrong direction has zero signed mass by local positivity for large sizes. This alternative has a larger length cost. It is used only for the small check below.

## Applying the test to the full signed print

Use the [two completions at a fixed answer](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#what-the-identity-may-use), equation (4) there. For this section $`t=26k`$ and $Q$ is the binary matrix of independent uniform affine measurements. At the consistent answer $`z=Q(1,W)`$ every violation on either lift is exactly an old violation or is zero. All inputs and deterministic gates remain present. With a legal distinct pair at the unique old solution, this proves the nonnegativity equivalence in (1).

At a **fixed** $z$ each lifted physical bit is the XOR of a function of $`(s,\sigma)`$ with a function of $Y$. Indeed the early readings are affine in the old positions, which individually depend on just one side. The later readings are fixed by the prescribed answer, except copies of earlier values. Both lifts have the same linear part in the old positions. The event $`I_z={\bf1}_{Q(1,W)=z}`$ has nonnegative rank at most $`2^t`$ by matching the outputs of two $t$-bit functions. The same reasoning with a fixed number of extra bits covers joint tap assignments.

Consequently ordinary rank is polynomial in $m$ even **after averaging over the proposed law**. At fixed $z$ the ordinary parity difference is constant because the common part cancels. The remaining separation depends on the tapped table on at most $`2h`$ bits. There are polynomially many supports and tables including both choices of the constant. Multiply by $`I_z`$ and sum over all $z$, still polynomially many. Products of sums of separable functions cost at most the product of their ranks. The losses on $`s=1`$ are sums of rectangles. On $`s=0`$ they are a sum of the input bits. This proves the claimed real rank.

### One choice of physical data for every law

Restrict to $`s=1`$. On distinct old words the $t$-bit answers are pairwise independent. Since $W$ contains the input, the Euclidean norm of the **point weights** of $`\Lambda`$ on old words is at most $`2^{bN}(B^N 2^{bNB})^{-1/2}=2^{-\Omega(NB)}`$. Thus

```math
  \mathbb E_Q(2^t\Lambda(I_z)-1)^2 =(2^t-1)\|\Lambda\|_2^2 .
```

By a union bound choose early data with $`|2^t\Lambda(I_z)-1|\le2^{-\Omega(NB)}`$, simultaneously for all $z$. Define $`\mathcal E_z(U)=\Lambda(I_z U)/\Lambda(I_z)`$. Normalization costs only a polynomial factor in $m$.

For each fixed $z$ and fixed support of at most $h$ taps in both lifts, the joint signed table on the early readings has each entry at least $`-2^{-\Omega(H)}`$ by (2). In fact the indicator specifying those readings and $`I_z`$ has nonnegative rank at most $`2^{t+2h}`$. Its nonnegative factors can be used as diagonal positive semidefinite factors. The entries sum to one. Clip negative entries and renormalize, at total cost $`2^{-\Omega(H)}`$ per table. Do this for every support **before** the late choices. A joint positive measure on different supports is unnecessary here.

This is the hypothesis of the [simultaneous cut estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate) with $`2^{24k}`$ measured suffixes per field element, as in the [earlier signed conditioning argument](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md). The correction sign averaged over the clipped table is bounded by one and is one when no tapped entry differs. It has only the allowed dependence on visible hits. The early tables are fixed independently of the late coefficients. There is no union over assignments to all early wires. Use that estimate and its [normalization on survivors](when-one-parity-law-has-to-serve-all-the-surviving-addresses.md#one-fixed-law-of-addresses) to choose late data passing the public checks and giving distinct legal outputs also at the actual word. With $`\mathcal E`$ the uniform average of $`\mathcal E_z`$ over measured answers with distinct hits and nonzero endpoints, simultaneously for every cut and thus every law,

```math
  \mathcal E(P)\le\tfrac12+C_h\sqrt{k}/m+2^{-\Omega(H)}. \qquad (7)
```

The price of clipping is included. The use of the actual measurement in (1) agrees with the fixed-answer calculation on the support of each $`I_z`$.

### What a successful certificate has to pay

More generally, suppose that on this whole table

```math
  P-\beta=\sum_j V_j K_j+\sum_i U_i,                  \qquad (8)
```

where $`V_j`$ are individual printed violations on either word. One may also use indicators of equality of the two words, of disagreement at a corresponding old position and of an outer guard set to one. These last indicators are zero on the entries used by $`\mathcal E`$. Each $`K_j`$ is real, each $`U_i`$ is entrywise nonnegative. Give $`K_j`$ ordinary rank and $`U_i`$ positive semidefinite rank at most $`2^{cH}`$ for sufficiently small fixed $`c\gt0`$. They can use the **entire** print. Then

```math
  \beta\le\tfrac12+C_h\sqrt{k}/m+ 2^{-\Omega(H)}\left(1+\sum_j\|K_j\|_\infty+ \sum_i\|U_i\|_\infty\right).     \qquad (9)
```

In fact on $`s=1`$ every remaining $`V_j`$ is zero or a rectangle of zero signed mean. Use (6) on $`I_z K_j`$ and (2) on $`I_z U_i`$, whose respective ranks increase by at most $`2^t`$ by the separable expansion and tensor product of positive semidefinite factors. Neither supremum increases. This works even on the discarded noise tail because the initial norm bounds hold on all selector and data inputs. Division by $`\Lambda(I_z)`$ costs at most $`2^{t+1}`$. Average, and apply (7). A square of an ordinary rank $r$ function can be used as a term of positive semidefinite rank at most $r$ by taking outer products of the two representing vectors.

Apply (8) with one $`U_i=M`$ and $`K_j=-1`$ on every first-word violation. The sum of the suprema is polynomial in $m$, since the entire printed length is polynomial and the loss counts actual printed rows. This proves the claimed lower bound for (1). The argument applies to a table **necessary and sufficient for success**, without requiring good separation on the entries with loss.

## Matched address subtraction

At the old input, take any [public score](the-cost-of-selecting-a-restriction-on-the-actual-pair.md#what-is-being-sampled) with $`|g|\le1`$, and write

```math
  \Delta(w)=\mathbb E[g(Q,F,Q(1,w))-g(Q,F,Z)] .
```

The rest of the generator and score data $F$ may depend on $Q$, independently of the proposed old string $w$ conditional on $Q$. Here $Z$ is a fresh uniform address. Include abstentions, losing restrictions and bad public checks in this score. In (8) replace $P$ by any one of $`\Delta(W),-\Delta(W),\Delta(W)^2`$ and use just the original old violations. Then the entire right side of (9) can be replaced by its last, exponentially small term.

Indeed by [orthogonality on the old cube](the-cost-of-selecting-a-restriction-on-the-actual-pair.md), $`\sum_w\Delta(w)^2\le2^t-1`$. One can see this directly by taking inner products of $g$ with the functions $`2^t{\bf1}_{Z=Q(1,w)}-1`$ on $`Q,F,Z`$. They are pairwise orthogonal by independence at two distinct words, with squared norm $`2^t-1`$. Cauchy–Schwarz with the point weights used above and $`|\Delta|\le2`$ bounds the absolute signed evaluation of each of the three choices by $`2^{-\Omega(NB)}`$. Apply (2) and (6) without any further conditioning. This comparison grants even all the generator data to a score. It concerns how an advantage at the unique word is certified.

## Literal and arithmetic controls

[The check](../experiments/paying_only_the_omitted_flips_on_a_signed_address.py) at `d9a276930` uses the six edges of the complete graph on four vertices, one requested odd vertex, two slots per edge and $`b=1`$. The density is one plus the four requested star signs. It is three on 32 logical assignments and minus one on the other 32. The 49 degree-one Gram entries form the identity. The program checks each directed violation separately on the full active table. At $`\delta=1/32`$ the no-flip probability is $`887503681/1073741824`$. With no correction the signed mean of the noisy loss before division is $`2(1-(1-2\delta)^3)`$. After division the residuals are

```math
  \begin{array}{c|rrrr} a&0&2&5&6\\[0pt]
    \hline 887503681\,\text{residual}&378011648&1413008&4&0 . \end{array}
```

These are direct noise-mask computations. The finite truncation orders are not being substituted into the large-size proof.

The old instance has 91 names and 444 proper clauses. The active table has 64 rows and 4,096 columns. Exactly 131,072 entries lose one clause and the other 131,072 lose three. All 32 addresses have unnormalized signed mass 8,192. The `--full` replay uses the reduced odd-power printer twice, changing one affine constant and scrambling names and signs. Each print has 1,320,860 positions and 5,454,627 signed clauses. For each, both genuine words lose zero, and 64 formal words lose one or three in equal numbers. The same diagonal parity separates 16 of the 32 comparison addresses. On the genuine pair it succeeds at address 14 and fails at 15.

At $`\beta=3/4`$ the program evaluates (1) over both entire tables by using the checked address rule and the actual counts of failed old clauses. The signed active value is $`-1/4`$ on both even though the minimum active entry is $`1/4`$ on both. On the clamped rows the minima are $`1/4`$ and $`-3/4`$ respectively. These distinguish the two true verdicts. Only the two genuine words and the 64 comparison words per print are rescored by visiting every scrambled clause. This smaller printer checks the mechanism, without giving a finite threshold for the asymptotic result.

[Lean 4.19](../lean/ConditioningOutSelectedFlipsInThePair.lean) checks the detector at zero and away from zero, its squared tail, an absolute weighted error bound and the finite tensor contraction behind (4), with trust zero and standard axioms. The analytic comparison, graph argument and lift are handwritten.

**Bypass.** With the layout, set the old switch, selector and data inputs to zero, evaluate the gates, lift and verify both words. A position that changes gives separation one. The rank obstruction still applies to (1) at any fixed target above one half and at most one, including for this winning choice. A calculation of the success directly at the verified words needs no such factorization. This leaves the main question open for general signed prints.
