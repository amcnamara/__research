# Three projections certify the phase of a saved folded SAT word

On a true product of \(u\) signed ternary clause domains, three incident left questions certify that a saved right word is close to evaluation at its declared label, up to one sign. Two questions suffice exactly when the label is a neighbor of the forbidden corner in every factor. Both claims allow an arbitrary nonconstant truth table on the designated sites. They sharpen the phase estimate used to multiply the acquired words in the signed SAT reader. [Parent proof](odd-products-of-the-recovered-signed-sat-evaluation-words.md) · [Original folded test, Håstad §6](https://johanhastad.se/optimalinap.pdf)

## The left questions

Fix one underlying occurrence tuple, its true domain \(D=\prod_i(\{0,1\}^3\setminus\{h_i\})\), and a label \(y\) allowed in every contributing domain at this right scope. An incident query selects one site in each triple. Write \(\pi\) for its \(u\)-bit projection. Choose the truth table testing equality to \(\pi(y)\), with the arm orientation that forces its matching fiber. All points in the fiber are forced and every other point is optional. This is a legal nonconstant folded query, including when \(u=1\). The acquisition algorithm has already solved the retained signed opposition system for the complete arm vector at \(y\). Choosing a few of its equations for the proof requires no new information at execution. [Signed acquisition and tuple erasure](union-evaluations-through-punctured-signed-sat-domains.md)

Three projections can read the first, second and third site, respectively, in every triple. Their forced fibers have intersection \(\{y\}\). More precisely, if \(y_i\) is one bit away from \(h_i\), observing the two coordinates on which they agree isolates \(y_i\) among the seven allowed corners. Choose these two coordinates independently in every factor to obtain the two projections. One coordinate leaves at least three possible completions in a factor. If some \(y_i\) is two or three bits from \(h_i\), all three of its one-bit neighbors are allowed. Any two designations miss a coordinate in that factor. Flipping that coordinate gives a different allowed point with identical designated bits in both queries, whatever their truth tables. Its dictator passes both complete arms perfectly and disagrees with either sign of the desired dictator on half the masks. This proves the minimum for a fixed menu certifying the specified target on that domain.

## Conditional resampling and the error in the product

Write \(B(g)\in\{-1,1\}\) for the saved word pulled back to a uniform unfolded mask on \(D\). Folding gives \(B(g+\mathbf1)=-B(g)\). Set \(A(g)=B(g)(-1)^{g(y)}\), which is invariant under full complement. Take one of the selected arms with optional set \(O\). In the folded opposition comparison the translation \(T\subseteq O\) contains each optional entry with probability \(1-e\), independently at fixed schedule level \(e\). The target is forced, so translating by \(T\) preserves \(g(y)\). The retained parity equations and the ideal erased mass give \(\Pr[A(g)\ne A(g+T)]\le\xi\), where
\[
   \xi=5^u\bigl(\delta^{3^u}+2\rho/(1-\rho)\bigr).
\]
The factor \(5^u\) charges the entire possible erasure to one specified occurrence tuple. Folded collisions have zero opposition error. This uses the unpunctured saved Boolean solution for a common label. [Erasure bound and collision convention](union-evaluations-through-punctured-signed-sat-domains.md#the-repeated-right-scope-and-its-directed-banks)

Let \(g'\) replace all bits in \(O\) with independent fair bits. On each Walsh character meeting \(O\) in \(k>0\) positions, the resampling disagreement coefficient is \(1/2\), while the translation coefficient is \(\mathbb E[1-(2e-1)^k]/2\). Its minimum over positive \(k\) is
\[
                  \kappa=2\mathbb E[e(1-e)] .
\]
Odd \(k\) costs at least \(1/2\). Even \(k\) costs least at \(k=2\). Consequently the probability that \(A\) changes on a resampling is at most \(\xi/(2\kappa)\). At a singleton optional set the same bound holds. [Fourier energy of a folded arm](reading-signed-sat-domains-after-entire-folded-tokens-are-erased.md)

Now successively resample each of the \(r\) selected optional sets, where \(r=2\) or \(3\) as above. Every intermediate mask is uniform. Every position except \(y\) has been independently refreshed at its last resampling. The initial and final masks are therefore independent given \(g(y)\). Complement invariance makes the distribution of \(A\) the same under both values of \(g(y)\). If \(p\) is its distance from the nearer constant, the probability it changed over the path is exactly \(2p(1-p)\). The union bound over the steps gives
\[
       4p(1-p)=1-\widehat B(\{y\})^2\ \le\ r\xi/\kappa .
\]
In particular \(p\le r\xi/(2\kappa)\). Choose this nearer sign separately for every true \(D\) and \(y\). In an odd product over \(\beta\), each received site gauge occurs once modulo two. The product of the chosen signs is common to both mask evaluations in a row with underlying domain \(D\), so it cancels in their equality test. Each endpoint is uniform conditional on the tuple and arm. Summing its disagreement probabilities over both endpoints and all saved words bounds the additional ideal loss by \(\sum_{y\in\beta}r_y\xi/\kappa\). Dependence between the saved words or the two endpoints is allowed. Comparing endpoints drawn from different domains would require controlling their relative signs.

At \(\delta=2^{-25}\), \(u\ge4\), \(\rho\le\delta^2/(64\cdot175^u)\), the first level alone gives \(\bar e\ge\delta^2\), and \(\kappa\ge2(1-\delta)\delta^2\). Using \(|\beta|\le3^u\), an upper bound on the added ideal loss is
\[
 \frac{3}{2(1-\delta)}
 \left[15^u\delta^{3^u-2}+\frac{(3/35)^u}{32(1-\rho)}\right]<2.6\cdot10^{-6}.
\]
At the maximal allowed \(\rho\), each term decreases from \(u=4\). The original \(C<1.01\) copying factor therefore keeps \(C(5/64+2.6\cdot10^{-6})<3/32\) whenever the earlier \(5/64\) ideal price applies. This certifies the complete-inventory theorem under its fixed legal repetition, tolerance, signed reconstruction and old-center hypotheses. The finite tests below use selected records. [Complete printing and ideal price](positive-noise-prices-for-shared-right-characters-on-the-sat-reduction.md)

## What all incident questions can detect at zero noise

There is an exact local control even if all incident questions are available. In the vector space of masks over \(\mathbb F_2\), let \(V\) be spanned by indicators of individual fibers of all one-site-per-triple projections. On a single factor, the span has basis \(1,x_1,x_2,x_3\). Restricting to seven corners preserves independence, since a nonconstant affine bit has four ones on the full cube. Tensoring over the factors gives \(\dim V=4^u\). The span of the optional sets from all \(y\)-forced arms is \(V_0=\{v\in V:v(y)=0\}\). Indeed choose the tensor basis with \(x_{ij}\) replaced by \(x_{ij}\mathbin\oplus y_{ij}\). Each nonconstant basis tensor is the truth set of a conjunction of selected bit differences, at most one per factor, which is optional in a legal \(y\)-forced arm. The constant tensor completes the basis.

At zero noise \(T=O\) deterministically. Exact agreement on every ideal arm gives \(A(g+v)=A(g)\) for \(v\in V_0\), and folding gives the same under the constant-one mask. Conversely every function constant on cosets of \(V\) gives an exact local solution by multiplying by the target dictator. Thus the solution count is \(2^{\,2^{7^u-4^u}}\). Already at \(u=1\), \(h=000,y=111\), the character on \(\{001,010,100\}\) passes all zero-noise arms and is fair relative to the intended evaluation. Each of the three optional sets meets its support twice, so its actual positive-noise error in every arm is exactly \(\kappa\). The counting statement concerns one true domain before any further identifications with other domains. [Earlier shared zero-noise characters](zero-noise-folded-sat-tables-admit-an-odd-word-on-every-input.md)

The checker classified 3,535 target labels, tested 233,457 two-arm intersections and every one of the 256 complete noiseless words in the seven-label control. It compared direct noisy translations with independently refreshed endpoints for 96 folded functions, including the character attaining the local spectral coefficient. [Exact rational and cubical checks](../experiments/check_three_projections_of_a_saved_folded_sat_word.py)

## Which complete word the public reader returned

The signed parent revisions 0558fa05 and 148fc41c supply two entries. One attempts the general domain inverse. The calibrated entry can also read occurrence triangles, probes and padding from finite packets. I reproduced the numbered input bytes independently, then gave the receiver just the triples decoded from each file. For each selected local evaluation I checked its old corner, active triangle equations, affine probe parities and padding. I recomputed the XOR of its saved endpoint bits, transported it through each acquired coordinate and gauge, and checked the actual exterior of each complete word in both orientations. A separate scorer read the signed integers from the file, checked every named value and counted false clauses without consulting these graphs. [Input hashes and bit-level replay](../experiments/check_saved_odd_bits_in_complete_numbered_sat_words.py)

| Retained source | Bare and decorated row counts | Center used for the comparison | Nearest loss | Odd-product loss | General domain entry | Word actually returned by the combined entry |
| --- | ---: | --- | ---: | ---: | ---: | --- |
| 86 pivots | 49,020 and 64,500 | Literal majority | 328 | 1 | 0 | Its first binary decision already gave zero. |
| 322 pivots | 183,540 and 241,500 | Literal majority | 966 | 0 | 973 | The default repeated-pair center was perfect. Its singleton evaluation gave zero. |
| 322 pivots, changed signing | 183,540 and 241,500 | Default repeated-pair center | 967 | 2 | 977 | Three saved evaluations at the missed scope gave the selected word of cost two. |
| 344 pivots, split names | 196,080 and 258,000 | Literal majority | 1,312 | 4 | 824 | The existing matched center at divisor four gave zero. |

Each nearest and odd loss in the table occurred in both orientations on both formats. The respective strict cutoffs are \(241.875\), \(905.625\) and \(967.5\) at 86, 322 and 344 pivots. On the changed signing the checker followed the exact candidate object returned by the unmodified dispatcher. Its physical chart, first orientation and all 3,593 received exterior bits agree with the independently assembled product, on each printer. The earlier bank reader gave 16 there and 27 on the other 322-pivot signing. None of the eight general-domain calls reached its full mask table. Running the comparison against the signed 148fc41c receiver produced 112 complete words, 122,468 exterior product-bit checks, 14,372 additional checks on selected words and 20,861,280 direct clause evaluations. These finite records establish acquisition, scoring and selection on the stated packets. The complete-law result uses its separate erasure and rounding hypotheses. [Parent acquisition and original comparators](odd-products-of-the-recovered-signed-sat-evaluation-words.md#a-fixed-repeated-pair-return-and-a-hidden-divisor)
