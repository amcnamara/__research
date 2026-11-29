# Full native sampling through the projective-line decoding radius

**Theorem 9, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. On the signed parity-quartet formulas of Theorem 8, let $N=2^s$, $p=N-1$, $s\ge2$ and $m=4p(p-1)/6$. Suppose at most $N/4-1$ prescribed line parities disagree with some word. From the actual signed clauses alone, a deterministic algorithm recognizes this promise, recovers a minimizing word and attains its exact loss in each full native printer. At every fixed rational activity $0<t<1$ both printers admit exact full sampling in expected polynomial time and deterministic relative counting in time polynomial in the input and inverse relative tolerance. At the registered $t=2^{-256}$ the growing sampler uses fewer than three proposals in expectation. At $t=1$ every recognized projective geometry has uniform full draws and an exact partition for arbitrary signs. Arbitrary permutations of names, rows and literals are allowed. The constants for fixed temperature are explicit below. [Signed coordinate lower bound](https://github.com/amcnamara/__research/blob/31ef6f04/branches/all-projective-line-triples-force-every-native-profile-coordinate.md) · [Generator, count and attaining word](../experiments/sampling_signed_projective_line_quartets.py)

## Reading the input and correcting signs

Group by unordered scope and require the four distinct forbidden corners of a common parity. Their complement gives the prescribed line sign. Check the point count $p$, line count $p(p-1)/6$ and uniqueness of the line containing any pair. Adjoin a formal zero, give each point square zero under addition, and use the third point for the sum of distinct nonzero points. Starting with zero, repeatedly extend the listed subgroup by an unseen point and its translates, requiring equal-size disjoint halves. In the resulting binary labels, check every original triple has sum zero. These checks supply a genuine isomorphism or reject. A Steiner triple system can fail the last check. The code supports separately declared free names by appending independent fair bits and the corresponding power of two in the absolute partition. [Recognition](../experiments/projective_line_native_profiles.py)

For a point word $x$ let $\partial x$ have entries $x_a+x_b+x_{a+b}$ in $\mathbb F_2$. Its kernel consists of the $N$ additive functions. The line code $\operatorname{im}\partial$ has minimum distance $d=N/2-1$. A point star attains $d$. If a nonzero image had weight $w<d$, the linearity-test bound $Nt_x\le6w$ in Theorem 8 would put its source within two sites of an additive function. One differing site gives $d$, two give $2d-2\ge d$ for $N\ge8$. For $N=4$ the line code has distance one. Thus $k=N/4-1=\lfloor(d-1)/2\rfloor$ is the unique radius.

Fix $L=\{a,b,c=a+b\}$. For each $v\notin\{0,a,b,c\}$ use the parity of the three received line signs indexed by the pairs
\[
        (a,v),\qquad(b,a+v),\qquad(c,v).
\]
On a consistent signing the other point values cancel, leaving the true sign of $L$. The three helper lines are distinct and each meets $L$ at its indicated point. Any one off-line error changes at most two votes, since each pair through that intersection has two choices for the other point. At most $2k=(N-4)/2$ votes can be wrong. Take the majority, using the received sign of $L$ on a tie. If $L$ is wrong, only $k-1$ errors are available off it, so this tie rule corrects every promised signing. Fix the $s$ basis point bits to zero and solve for each other point by decomposing it into its lowest basis bit and the smaller remainder. Verify the recovered complete sign vector and its distance to the actual received word before accepting. This also makes rejection outside the promise deterministic in polynomial time. The votes cost $O(N^3)$ lookups. At radius $k+1$ a set of $k+1$ lines in a single star is at distance $k$ from that star and $k+1$ from zero, exhibiting overlapping balls. The use of parity-check votes follows classical majority-logic decoding. [Reed, IRE Transactions on Information Theory (1954)](https://doi.org/10.1109/TIT.1954.1057465)

Write $x_0$ for the recovered section, $E$ for its actual violated lines and $e_0=|E|\le k$. Every other codeword is at distance at least $d-e_0>e_0$ from the input. The $N$ words $x_0+g$ for additive $g$ are therefore exactly the minimizers. Each costs $e_0$ ordinary clauses. In each native row block, use anchor zero and flip the path at the first true literal when there is one. Set both private helpers to one and each decoration opposite the preceding path bit. A false original clause gives exactly one failed closing row. All other rows pass. This realizes the same minimum on the actual printed variables and gives a strict original $3m/32$ passer. The general pointwise extension identity has a separate Lean proof. [Signed five-row minimum](https://github.com/amcnamara/__research/blob/95549e98/lean/FiveRowLoss.lean)

## The actual junction law and a uniform defect bound

Let $H_i$ be the positive single-clause path partition with $i$ true literals in the chosen printer. For a correct quartet the truth histogram is $(0,3,0,1)$ and for a violated quartet it is $(1,0,3,0)$. Put
\[
     G=H_1^3 H_3,\qquad D=H_0 H_2^3,\qquad u=D/G.
\]
For $\ell=m/4$ lines and $B(x)=|\partial x\mathbin\triangle b|$ with received signs $b$, the full weight at $x$ is $2^{m+1}G^\ell u^{B(x)}$. The anchor and the independent row pads supply $2^{m+1}$. At $0<t<1$ we have $0<u<1$. The exact difference $G-D$ for the decorated printer is
\[
16384(1-t)^4(1+t)^9(2t^2+3t+3)^3(2t^3+3t^2+8t+3)^3 .
\]
For the bare printer it is $64(1-t)^4(1+t)(2t^2+3t+3)^3 P(t)$, where the coefficients of $P$, in ascending order, are
\[
 (351,2268,5760,10328,12311,12272,9624,6528,3549,1676,616,200,45,8).
\]
The checker evaluates both identities at 53 distinct integers. The literal three-step formula for each $H_i$ has degree at most 13, so these identities of degree at most 52 follow exactly. The original strength gives $u<2^{-244}$ in both printers. [Literal thermal tables](../experiments/check_sat_loss_at_five_row_junctions.py)

Assign each $x$ to a nearest center $x_0+g$ in point Hamming distance, with a fixed tie order. Let $S$ be the differing points and $j=|S|$. The excess above $e_0$ is $|\partial S|-2|E\cap\partial S|$. For $j=1$ at point $a$ this is exactly $e_a=d-2\deg_E(a)\ge1$. For $j\ge2$ and $N\ge16$ the excess is at least $Nj/12$. Indeed for $j\ge6$ use $|\partial S|\ge Nj/6$ and $2|E|\le N/2-2$. For $2\le j\le5$ use $|\partial S|\ge j(N/2-j)$. After subtracting $N/2-2$, each of the four resulting bounds is at least $Nj/12$ already at $N=16$, and the margins increase with $N$.

Take $h=\lfloor N/12\rfloor$ for $N\ge32$. There is at most one exceptional point with $e_a<h$. Two such points would have combined error degree strictly greater than $d-h$, while their two stars share one line and their combined degree is at most $|E|+1\le N/4\le d-h$. This accounts for the possible one-unit competing defect at the last decodable radius.

## Exact sampling and deterministic relative counting

Choose a dyadic $v=2^{-b}$ with $b=\min(p,\lfloor\log_2(u^{-h})\rfloor)$. Then $v\ge u^h$ and $v\le 2^{-p}+2u^h$. Use the product proposal assigning an unnormalized weight $v^{|S|}$ to each subset, total $A=(1+v)^p$. If the exceptional point exists, add one branch of weight one for its singleton. Choose a fresh additive center uniformly on each attempt. The menu weights have an exact integer representation with denominator $2^{bp}$.

In the exceptional branch accept with $u^{e_a}$. In the product branch return the center on the empty set, and discard a proposed exceptional singleton. For any other set, require the chosen center to be the assigned nearest center of the resulting word. Accept with $u^{B(x)-e_0}/v^j$. The energy bounds make this at most one. Nearest centers of the empty set and the singletons are unique since distinct centers differ at $N/2$ points. Each final word therefore receives its exact required mass, including at a tie. The implementation draws the acceptance coin as $j$ independent coins of probability $u^h/v$ and $B(x)-e_0-hj$ coins of probability $u$. This uses rational integer arithmetic. Conditional on the accepted junction word, sample every original path, helper, decoration, shared anchor and pad from its literal conditional. [Full conditional implementation](../experiments/winding_at_signed_five_row_junctions.py)

The centers alone have unnormalized mass $N$. Expected attempts are at most $1+A\le1+\exp(pv)$. At every fixed $u<1$ this is bounded uniformly in $N$. At $t=2^{-256}$ we have $b=p$ and $A<2$ for $N\ge32$. For the smaller three dimensions we sum over the at most 2,048 additive-orbit representatives and draw one representative and one uniform additive function exactly. All work within a proposal is polynomial in the input size. At $t=1$ every complete word has unit microscopic weight.

Counting uses the true mass $L=1+\sum_a u^{e_a}$ per center from distances zero and one. The omitted mass per center is at most $A-1-pv$. If this is at most $\eta L$, return
\[
       2^{m+1} G^{\ell-e_0}D^{e_0}\,N L .
\]
This lower estimate is within relative factor $1+\eta$ of the absolute full partition. Otherwise, at fixed $u<1$, the inequality $A-1-pv\le e^{pv}(pv)^2/2$ and the exponential decay of $v$ imply $p=O_u(1+\log(1/\eta))$. Enumerate the $2^{p-s}$ representatives vanishing on the basis, collect their exact energy histogram and multiply by $N$. This fallback is polynomial in $1/\eta$ with a temperature-dependent exponent. The code also multiplies by the number of configurations of separately declared free names.

## Checks on signed inputs

The reproducible suite corrected 7,197 received words, including every corruption through radius three of one 35-line signing and genuine ties at five widths. A 35-line Steiner trade passed the unsigned pair-count test and was rejected by the binary addition check. There were 67,856 nearest-center energy checks and 35 directly scripted accepted proposal atoms. For the small prints, 816 literal source weights and 25 full draws covered both original printers, with complete microscopic conditional-atom checks at the registered cold strength as well as warmer controls.

On the 31-site, 620-clause input, all 67,108,864 additive-orbit representatives were scored independently by a split enumeration. With seven corrupted lines in one star, the three lowest loss bins at seven, eight and nine errors have sizes $1,1,0$. The deterministic $10^{-3}$ estimates at activity $1/1000$ for both printers met that tolerance against these exact counts. At activity $1/100$, 256 unconditioned draws per printer produced 27 bare and 16 decorated junctions one unit above the minimum. A complete thermal atom passed its microscopic conditional check in each printer. Four original-strength full draws on the same print were scored on 54,560 microscopic rows in total. The 127-site print used 10,668 actual clauses and the decoder reached its radius of 31. An efficient all-input procedure at the project's SAT gap remains open. [Complete replay](../experiments/check_sampling_signed_projective_line_quartets.py)
