# The registered split-walk loss conditional on its core history

On the original equal-rate paired expander, a partially observed path determines an **exact, polynomially computable conditional probability of native passage at its final tick**. The observation retains all core flips, the identity of each selected local block and the registered-update flags. Each of the \(k\) hidden guard/dummy blocks then has an independent posterior law conditional on this transcript and the starting word. The resulting scalar terminal test prices the probability of a **first** pass through any polynomial registered budget within a polynomial factor and an exponentially small additive error. This leaves the distribution of rare observed core paths as an explicit unresolved part of the passive-start problem. [Literal transition and posterior calculation](../experiments/split_core_passage_transcript.py) · [Original paired walk and threshold](active-core-sets-in-the-resplit-paired-expander.md)

Let \(b=\beta k\), \(0<\beta\le1/2\), with \(k\) sites per shore. The actual native loss \(f\) counts failed work rows and directed occurrence-cycle descents. Each failed effective row corresponds to precisely one failed printed row at any pad word. In a continuous clock construction give the three marked choices of each effective row rate \(1/3\). A proposal at a satisfied row changes nothing and is unregistered. A proposal at a failed row registers one native step, including a genuine pad hold on the clones. The sequence of registered choices is the original uniform failed-printed-clause walk. All statements hold conditional on any complete initial clone word and therefore under the true passive initialization, with its possible correlations. [Printed projection](uniform-repair-after-mandatory-occurrence-splitting.md#the-projected-transition-and-the-score-on-all-printed-rows)

## A public tick and its hidden local choices

There are \(64k\) effective rows. Of these, \(34k\) involve only cores, namely \(26k\) core-cycle rows and \(8k\) work arcs. At each \(P\) site the two length-eight guards and its length-six dummy have 22 hidden clone bits. The eight local work rows and the 22 hidden-cycle rows give 30 rows at that site. Its only visible inputs are the pin positions of the two local core fibers.

Uniformize at rate \(64k\). On a core-only tick expose the row and its one of three marks. Its failure, its possible core change and its registered flag are then known. On a local tick expose its \(P\) site but hide the uniform choice among its 90 marked instructions. Report whether it registered, and which of the two core pin bits changed, if either. A registered local tick with unchanged cores includes hidden flips and pad holds.

For a two-bit pin word \(p\), hidden word \(g\) and reported outcome \(o\), let \(M_{p,o}(g,g')\) count the local marked choices giving hidden word \(g'\) and observation \(o\). All entries are nonnegative integers, and summing over \(o,g'\) gives 90. From a hidden-block distribution with unnormalized row vector \(v_i\), the conditional probability of \(o\) is
\[
                         \frac{v_i M_{p,o}{\bf1}}{90\,v_i{\bf1}}.
\]
Replace \(v_i\) by \(v_iM_{p,o}\) and perform the reported pin flip. Every other hidden vector keeps its previous value. A core-only observed tick has likelihood determined entirely by the known cores. Starting the \(v_i\) at their respective initial point masses, induction now proves conditional independence of the hidden words at every eligible transcript. It also gives an exact generator of the marginalized public path, including the real arc-head competition, suppressed tail deaths and repeated transmissions across the same link.

For a terminal core word \(x\), compute the visible loss \(f_0(x)\) on its \(34k\) rows. With \(\ell_i(g,p_i)\le19\) the number of local failed rows, the conditional loss probability generating function is
\[
 z^{f_0(x)}
   \prod_{i=1}^k
    \frac{\sum_g v_i(g)z^{\ell_i(g,p_i)}}{\sum_g v_i(g)}.                    \tag{1}
\]
Summing coefficients of powers strictly below \(b\) gives \(p_t\), the exact conditional passage probability at tick \(t\). Integer vectors have \(2^{22}\) entries per block and gain at most \(\log_2 90\) bits per local tick. The sparse implementation iterates only over positive entries. Multiplication of these bounded-degree polynomials, truncated at \(\lceil b\rceil-1\), takes polynomial work for polynomial transcript lengths. Conditional sums of \(k\) independent losses in \([0,19]\) also give
\[
 \Pr\bigl(\,|f_t-\mathbb E[f_t\mid{\cal H}_t]|>\epsilon k
                           \mid{\cal H}_t\bigr)
        \le 2e^{-2\epsilon^2 k/361}
\]
for every possible observed transcript \({\cal H}_t\). A union bound allows a polynomial number of ticks, including a time subsequently selected from the full native path. A loss-dependent stopping event need not preserve conditional independence by itself.

## A terminal comparison for the original first-passage budget

Let \(H_T\) be the probability of visiting \(f<b\) by registered step \(T\), including the initial state. Let \(C_t\) be the observed number of registered steps at uniformized tick \(t\), and set
\[
    m=\lceil128(T+k+1)/\beta\rceil,\qquad
    G=\sum_{t=0}^m {\bf1}_{C_t\le T}\,p_t .
\]
Then
\[
                    \frac{\mathbb E G}{m+1}\le H_T
                     \le \mathbb E G+ e^{-(T+k+1)/4}.                        \tag{2}
\]
At each tick the expectation of its summand equals the probability of that same registered budget and a true full-clone pass. The count of such ticks is at most \(m+1\) times the indicator of a first pass and is at least one on any hit within the tick cap. A later first hit by registered step \(T\) requires no pass and at most \(T\) registered updates through the cap. Before passing, each attempt has conditional probability \(f/(64k)\ge\beta/64\) of registering. Coupling its indicator to independent Bernoulli \(\beta/64\) trials up to the hit, the latter count at \(m\) has mean at least \(2(T+k+1)\). Its binomial lower tail proves (2). The construction continues proposing ticks after absorption, so an absorbed state causes no ambiguity at a finite cap.

Equivalently, sample a uniform tick up to \(m\), draw the public transcript, and return its local conditional probability from (1) when the registered budget holds. Its expected value separates a polynomial chance of first passage from negligible passage up to the explicit factor in (2). Computing the expectation over all transcripts remains a separate task. The starting word is either supplied or drawn from the specified passive law, and the construction never replaces that initial law by independent bits.

## Literal checks

The checker reproduces all marked choices at 14,040 local and 15,912 core-only ticks on two printed graph sizes, including the actual false representative in every padded pair. Direct enumeration of two hidden blocks through a shared observed history agrees at all 49,472 joint posterior atoms after inspecting 567,630 marked choices, including intervening core transfers. In a four-site-per-shore example the two occupied dummy runs have one bit each and all cores are zero. Two local selections that register no step leave loss two certain. When they each register one step with the same unchanged core word, the exact loss histogram is \((1,4,4)/9\) at losses \(0,1,2\). The actual strict cutoff is two, so the two transcripts give passage probabilities zero and \(5/9\). [Exact posterior, literal pad and threshold checks](../experiments/check_split_core_passage_transcript.py)

    python3 -B experiments/check_split_core_passage_transcript.py
