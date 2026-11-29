# How many repetitions detect a nonwitness on the signed SAT test

Consider the registered dyadic positive-noise schedule with $b\ge25$, $t=2^b$, $g=71b+35$ and $A=b+g(t-1)=\log_2(1/e_{\min})$. For a fixed old word $x$ let $w$ be its actual fraction of failed old clauses. Use the same word on the distinct copies queried by the verifier.

* If $uw\ge A$, every coherent scalar right proof giving exact zero-noise parity with the left dictator at $x$ fails the original $3s/32$ verifier, even with optimal pivots and $N/20000$ additional exterior edits. This holds on every proper degree-five old input, and the right proof can be nonlinear.
* If $uw\le A/22$ and $x$ lies in the affine hull of the commonly allowed assignments on every old scope, there is an explicit shared character giving a strict native word. The disjoint degree-five patches can always produce a word in the required hulls; $w$ in this statement is measured after patching.
* On the connected gap-hard image with the known two-copy proof, a deterministic parser and word constructor pass the positive-noise verifier on **either** promise through $u=7\cdot10^{14}$ at these inner parameters. A claimed soundness reduction from this diluted old gap needs greater repetition. All numerical statements refer to fixed reduction parameters; no test of that size was materialized.

## An arbitrary old loss fraction

The clauses in a right question come from independently selectable distinct copies, so $k$, the number false at $x$, has the binomial law with parameters $u,w$. At a fixed right question, every nonzero Fourier support $\beta$ of a zero-noise-compatible right function has the parity projections of the product singleton. Project onto the $k$ failed positions, deleting other positions and canceling repeated labels modulo two. The result consists solely of tuples of nonzero triples relative to $x$. It meets every product of Fano lines oddly and therefore has at least $(7/3)^k$ elements. In particular the original support has at least this size. This uses independence of left coordinate choices across positions, including the freedom to sum out every spectator. [Parity projections and line products](zero-noise-folded-sat-tables-admit-an-odd-word-on-every-input.md)

With probability at least $1-\exp(-uw/200)$, one has $k\ge9uw/10$ by the multiplicative Chernoff bound. On that event $e_{\min}(7/3)^k\ge 2^{A/10}$ when $uw\ge A$, since $(7/3)^9>2^{11}$. Apply Håstad's projected-support estimate to each nonzero right Fourier coefficient at its own question; the squared coefficients sum to one. The mean absolute conditional correlation of the pair of signed right answers is at most
\[
 \chi\le \exp(-uw/200)+2^{1-A/350}.
\]
On an exceptional question its absolute value is at most one. Averaging the outer right question conditional on the left one can only decrease the absolute mean. The full 15+15 printing argument gives variation at most $15\chi+200\cdot2^{-25}<1/20000$ from the fair exterior law, retaining optimal pivots. The fair loss excess over $3s/32$ pays this error and $N/20000$ site edits. This extends the earlier conclusion for a left word failing every clause to any fixed positive false fraction at the corresponding repetition. [Håstad, §6, Lemma 6.9](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=40) · [Full signed copying and native loss margins](a-wrong-left-dictator-defeats-every-odd-right-proof-on-a-satisfiable-sat-image.md)

For the upper bound, an incompatible scope violates at least one of its old clauses and has at most five occurrences. Their weighted fraction $v$ is therefore at most $5w$. The tensor of local odd sets uses mean support $M\le(1+2v)^u$. Since $\log 2>0.69$, its binary logarithm is at most $10uw/0.69$. With $j=\lfloor0.74t\rfloor$, the inequality $uw\le A/22$ gives $\log_2M+7<b+gj$ for all $b\ge25$. The first $j$ noise levels cost at most $1/8$ each and the rest at most $1/(128\cdot8)$ each. The copying factor is less than $1.01$, leaving strict normalized loss below $3/32$. The general lower and upper estimates price the same old loss at scales within a factor of 22 when its shared affine supports exist. [Price of the actual positive channel and regular printing](positive-noise-prices-for-shared-right-characters-on-the-sat-reduction.md)

## The public near-word on the hard family

The original Boolean formula of the 4,900-fold construction is recoverable up to renaming from its canonical output. Read the clone cycles and the linearity templates as for the two-copy parser. In the equality chains, join the two named occurrence cells. In a nine-bit source chain, read each of the three cell directions to recover the sign of its original literal. Name each original variable by its least occurrence and check the reconstructed source by printing it again. Set its bits by conditional expectation, minimizing the expected number of false clauses under independent fair remaining bits. Each proper ternary clause initially has failure probability $1/8$. Thus on $m$ original clauses the ordinary word has at most $m/8$ failures, regardless of satisfiability. [Parser, deterministic conditional expectation and complete old word](../experiments/public_two_copy_lists_for_gap_sat.py)

Lift this word by its kernel colors and the prefix helpers. The only failed scopes are the last rows of chains encoding false original clauses. These scopes each occur once. Every other scope admits the lifted word on all its signed clauses. Thus for the printed old formula $v=w\le1/39200$ and every incompatible scope is simple. For $k$ failed clauses in a right question use seven labels on each pair, and on an odd count use the three-label singleton or the 19-label triple construction as appropriate. The support is always at most $(3/\sqrt7)(\sqrt7)^k$. The mean over the disjoint copies is therefore
\[
 M\le(3/\sqrt7)\big(1+(\sqrt7-1)w\big)^u.
\]
For $u\le7\cdot10^{14}$ use $\sqrt7<8/3$ to get
\[
 \log_2 M+7\le 8+\frac{(5/3)\,7\cdot10^{14}}{39200(69/100)}
       <25+1810\lfloor0.74\cdot2^{25}\rfloor .
\]
The same averaged-level bound gives strict native passage, with an even smaller price for $b>25$. This algorithm works from the numbered old input and its own compiler map. The outer gap is the source gap divided by 4,900. Increasing repetition enough to enforce that gap is still available. In particular the family does not supply a passing word on every YES of the reduction at its soundness parameters. [Exact source gap and two-copy hardness](old-gap-sat-remains-hard-with-every-two-copy-three-label-answer-supplied.md) · [Literal parser replay, support sizes and exact scale comparisons](../experiments/check_repetition_price_on_a_gap_source_with_public_answers.py)
