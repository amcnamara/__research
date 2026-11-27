# A known cut size and one reservoir edge for terminal inference

At physical leaf weight zero the named-pair data law on an $M$-edge graph is proportional to $2^{k(x)}$, where $k$ counts cut edges. An unweighted fixed-cardinality cut law on the graph with **one pendant path** approximates this law to any prescribed accuracy. The cut size is explicit, every data assignment extends, and the same domain allows another test using only the mean of a single edge of the pendant path. This gives a way to target energy-conditioned sampling without needing to identify an optimum cut size. [Named-pair reduction](one-distant-spin-pair-for-sat.md)

## Constructing the slice

Attach a path of $K$ edges at one vertex. For either value of that vertex the path edge differences are in bijection with arbitrary $K$ independent bits. Take $K$ divisible by six, $J_1=2K/3$, and use the uniform law on all vertex words with exactly $J_1$ cut edges. At fixed old data $x$ the number of extensions is $\binom{K}{J_1-k(x)}$. For $K\ge12(M+1)$ all old words extend, and a uniform conditional extension is just a uniform subset of that known size. On a connected graph, each binary cut vector represents exactly two vertex words; on a disconnected graph the multiplicity is still a common power of two. The cut vector alone determines the terminal product whenever the terminals are connected, as they are on the strong-pair promise.

More generally put $J=pK$ for $p=1/2$ or $2/3$. The exact ratio of this multiplicity to its value at $k=0$ is $\prod_{i=0}^{k-1}(J-i)/(K-J+i+1)$. Relative to $(p/(1-p))^k$ its logarithm belongs to $[-8M(M+1)/K,0]$. Indeed each term after removing the odds is $\log(1-i/J)-\log(1+(i+1)/(K-J))$. Use $\log(1-y)\ge-2y$ for $0\le y\le1/2$ and $\log(1+y)\le y$. Write $\varepsilon=8M(M+1)/K$. The normalized data likelihood ratios are between $\exp(-\varepsilon)$ and $\exp(\varepsilon)$, also within either pinned terminal sector. Choosing $K\ge 800M(M+1)$ gives pair mean error at most $e^{1/100}-1$. Thus on exactly $2K/3$ cut edges the sign is still the SAT sign with magnitude above $0.7$. Increasing $K$ polynomially achieves inverse-polynomial accuracy. At $J_0=K/2$ the same argument compares the old marginal to the uniform data law.

For a preparation in the reverse direction, start at the true canonical law on the augmented graph with odds two per cut. The old word has exactly the target canonical law, and the attached path differences are independent Bernoulli $2/3$. Accept precisely $J_1$ total cuts. The conditional outcome is the uniform shell law, since all accepted words have the same canonical weight. Its acceptance probability is $\Omega(1/\sqrt K)$ uniformly over old words when $K\ge800M(M+1)$. At the binomial mode $2K/3$ the probability is $\Omega(1/\sqrt K)$ by Stirling's bounds, and the probability ratio at $2K/3-k$ is at least $\exp(-\varepsilon)$ by the product bound and the compensating binomial odds. By comparison, for uniform spins on the whole augmented graph this shell has probability $\exp[-\Omega(K)]$ since the fair path needs at least $2K/3-M$ cut edges. Both the reservoir bits and a word with the prescribed total are easy to produce at any fixed old assignment. Producing the correct common old-word distribution is the remaining task.

## Inferring the sign from a single exchangeable edge

For $\sigma\in\{+,-\}$ restrict the two old terminal spins to product $\sigma$. Let $A_j^\sigma$ be the number of full words in shell $j$ under this restriction. Let $p_j^\sigma$ be the probability that a specified reservoir edge is cut in its uniform shell. All reservoir edges have the same mean. For $J_0\le j\le J_1$ every old word in the sector extends, and $(j-M)/K\le p_j^\sigma\le j/K$. Double-count adding one cut to a reservoir difference vector to obtain
$$
        A_{j+1}^\sigma/A_j^\sigma=(1-p_j^\sigma)/p_{j+1}^\sigma .
$$
In spin coordinates the bijection toggles a suffix of the path; it preserves all old bits. No access to the partition counts is required in this identity.

Put $R_j=\log(A_j^+/A_j^-)$. At $J_0$ the sector counts of the unweighted old data are equal, so $|R_{J_0}|\le\varepsilon$. At $J_1$, $R_{J_1}$ differs by at most $\varepsilon$ from the canonical log odds, whose magnitude is at least $\log7$. To estimate the difference, sum
$$
 \log(1-p_j^+)-\log(1-p_j^-)-\log p_{j+1}^+ +\log p_{j+1}^-
$$
over $J_0\le j<J_1$. On this interval all probabilities and their complements exceed $1/4$ (or are at least $1/3$ for complements). Absolute accuracy $1/(100K)$ in each probability changes the sum by less than $1/4$, using a derivative bound of 5 per log after perturbation. Thus a uniform polynomial-time quantum estimator of **one reservoir edge's mean**, to this inverse-polynomial accuracy on these specified shells and terminal pins, would give SAT in BQP. The external premise $P=BQP$ would give $P=NP$. The old terminal orientation is supplied as evidence in each query. Every such query has an explicit word and allows any data assignment compatible with those two pins. The estimator must account for shifts on the scale of one bath edge; the easy bound $|p_j^\sigma-j/K|\le M/K$ is too coarse for this integration. [Finite shell and flux controls](../experiments/a_fixed_cut_shell_for_the_named_pair.py)

## Why the unconditional energy histogram loses the distinction

The same attached path permits a bound against every bounded function of total cut size on **uniform** vertex words. Let $D$ be the old terminal distance, and let $P_+,P_-$ be the probability laws of the augmented cut count conditional on the two terminal products. Then
$$
 \|P_+-P_-\|_{\rm TV}
  \le \sqrt{M+K+1}\left(\frac{e M^2}{K D}\right)^{D/2},
$$
where $e$ in this display is Euler's number. For $K\ge800M(M+1)$ and the original $D=\Omega(\log M)$ construction this is smaller than every inverse polynomial in the augmented size for sufficiently large inputs. Yet the particular interior shell $2K/3$ has the constant SAT gap. The comparison is between the two terminal sectors of the *same* graph.

Indeed the signed measure $\nu=(P_+-P_-)/2$ has Fourier transform $\mathbb E[O\exp(it k)]((1+e^{it})/2)^K$, with the old word uniform. Multiplying the first expectation by $e^{-itM/2}$ centers the old cut count in $[-M/2,M/2]$ without changing its magnitude. All its moments against $O$ through order $D-1$ vanish. Each product of fewer than $D$ pair characters has zero expectation against $O$, since no such edge set can have just the two terminals as its boundary. Taylor's integral remainder on the real axis therefore bounds the first factor by $(M|t|/2)^D/D!$. For $|t|\le\pi$ the other factor has modulus at most $\exp(-Kt^2/8)$ by the cosine bound. Maximizing the product in $t$ and using $D!\ge(D/e)^D$ gives the stated exponential factor. Cauchy–Schwarz followed by Parseval bounds $\|\nu\|_1$ by $\sqrt{M+K+1}$ times the maximum Fourier magnitude. Coherent states storing just the square roots of the two histogram laws also have trace distance at most $\sqrt{2\|P_+-P_-\|_{\rm TV}}$. These bounds allow direct inspection of the graph or removal of its public path by other algorithms. [Histogram check](../experiments/smoothing_the_cut_histogram.py)

## Reading one uniformly selected original edge

The comparison above also permits a readout on the original graph. Write $M>0$ for its edge count and $F$ for the canonical log odds of the terminal product. Choose its pin $\\sigma=\\pm1$ fairly. For fugacity $u$ define $Z_\\sigma(u)=\\sum_{x:O=\\sigma}u^{k(x)}$ where $k$ is the old cut size. Choose $u$ uniformly on $[1,2]$ and read the cut bit $b$ on one uniform old edge under this pinned law. With probability $1/u$ output $Y=\\sigma(2b-1)$, otherwise a fair sign. Thermodynamic integration gives
$$
 M\\mathbb EY=\\int_1^2\\frac{\\mathbb E_{u,+} k-\\mathbb E_{u,-} k}{u}\\,du=F.
$$
Indeed the integrand is the derivative of the log sector ratio and the ratio starts at one. A uniform rational midpoint on $H\\ge100(M+1)^2$ bins changes $M\\mathbb E Y$ by less than $1/100$. Differentiation of each mean produces its variance divided by $u$, so the integrand has derivative bounded in absolute value by $M^2/4+M$. Flipping a single terminal pairs the sectors and changes at most its degree $d$ cuts, hence $|F|\\le d\\log 2$. The inverse-linear scale of the averaged response is sharp for the bounded-degree reduction with $|F|\\ge\\log7$.

There is a fixed-shell version with the same observable. Let $K,J_0,J_1$ be as above. Draw $j$ uniformly from $J_0,\\ldots,J_1-1$ and choose a fair branch. The lower branch uses shell $i=j$ and weight $h=1/(1-j/K)$. The upper branch uses $i=j+1$ and $h=K/(j+1)$. Under the fair terminal pin, read a uniform old edge's cut bit $b$ in that shell. Output $Y=\\sigma(2b-1)$ with probability $h/3$, otherwise a fair sign. Then
$$
                 |M\\mathbb E Y-F|\\le 2\\varepsilon+6M^2/K .
$$
To see the normalization, set $x_i=i/K$ and $d_i=p_i^- -p_i^+=(\\mathbb E_{i,+} k-\\mathbb E_{i,-}k)/K$. The two random choices and the $1/3$ factor give $M\\mathbb E Y=\\sum_j[d_j/(1-x_j)+d_{j+1}/x_{j+1}]$ since there are $K/6$ choices of $j$. This is the first-order expansion of the log count telescope. Each $p_i^\\sigma$ lies within $M/K$ of $x_i$, with both the probability and its complement at least $1/4$. Each logarithm has second derivative of magnitude at most 16 along this interval. Four Taylor remainders per step contribute at most $32(K/6)(M/K)^2$. The two endpoint comparisons contribute at most $2\\varepsilon$. Therefore for the stated $K$ the bias still has the SAT sign and magnitude greater than $1.8/M$. This version needs only signed accuracy in the overall mean. Sampling a uniformly random edge under the specified pinned canonical or shell experiment remains an inference requirement. [Readout checks](../experiments/one_random_old_edge_for_the_terminal_sign.py)
