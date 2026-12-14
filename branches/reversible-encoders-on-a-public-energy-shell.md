# A reversible encoder for many words at one prescribed energy

Consider the [linear bath and its public energy shell](a-linear-reservoir-at-one-public-energy.md) at the unshifted or recentered energy. There is a public bit threshold $`d_*`$ with the following gap. From a satisfying native word one can construct, in deterministic polynomial time, an efficiently invertible encoder of at least $`d_*`$ independent bits into distinct configurations of that exact energy. On NO there are too few shell configurations for such an encoder to exist. More generally, on YES any shell sampler with output entropy at least $`d_*`$ yields a native word below the NO loss allowance with constant probability. Supplies of legal configurations of low entropy need not find a witness. Estimating one specified bond and preparing a high-entropy shell output are distinct tasks even on this family.

## Entropy of an arbitrary proposed shell sampler

Use bits for entropy. Write $x$ for the old system including the energy reporters, $H(x)$ for its energy in the original units and $E=DH$ in grid units. The bath has $K$ bonds, and the prescribed total is $j$ in grid units. Given $x$, its bath discrepancy set has a prescribed size $j-E$. Its number of choices is $`W(x)=\binom K{j-E}`$. Write $`B_j=\log_2\binom Kj`$. Choose the fixed bath-size constant sufficiently large that every old word extends and
```math
          |\log_2 W(x)-B_j+H(x)|\le m/4 .
```
Both public center choices have this property by the finite binomial estimate. For a joint shell output $P$ with old marginal $Q$ let $`U_x`$ be uniform on its permitted bath sets. The chain rule gives the exact identity
```math
 H_2(P)=B_j+\left(H_2(Q)-\mathbb E_Q H\right)
 +\mathbb E_Q[\log_2 W-B_j+H]
 -\mathbb E_Q D_2(P(\cdot\mid x)\Vert U_x).
```
A uniform conditional bath achieves the upper bound for each prescribed marginal. It is exactly samplable by choosing and unranking a uniform subset, in expected polynomial time with fair bits. The formula applies to the measured distribution of a quantum output supported on the shell.

Let $`K_0`$ be the base reward and padding normalization, $h$ the active reward field, and $B$ the number of two-spin reporters per clause. Take the integer threshold $`d_*`$ within one bit of
```math
             B_j+\log_2 K_0+ Bm\log_2(13/8)+(h-2)m .
```
A prescribed effective rounding with one bit slack suffices. Conditional on an old pre-reporter word, the added reporter partition is exactly $`(13/8)^{Bm}`$. Conditional entropy minus reporter energy is at most the log of that partition, including for arbitrarily correlated reports. The identity therefore forces a pre-reporter variational score at least $`\log_2 K_0+(h-2.25)m-1`$ when the shell entropy passes. This exceeds the [public variational threshold](product-free-energy-and-native-word-extraction.md#an-entropy-test-on-the-actual-unpinned-base) for all large $m$. Its event inequality for arbitrary joint trials gives a probability of at least $5/8$ that one of the two occupation orientations has conflict score above $(1-g/2)m$. Try both, delete conflicting records, fill the remaining native bits, and verify. On NO the previous upper bound on the entire partition already gives $`\log_2 A_j\lt d_*`$, where $`A_j`$ is the shell cardinality. Boundedly many small inputs may be solved directly. The entropy premise concerns the spins returned, so an auxiliary record discarded when reading those spins cannot be counted toward it.

## A constructive lower bound with an inverse

On YES fix the active occupation record in each clause from a native satisfying word, all selectors active and all references positive. Before charging the weak strengthening edges and the optional marked edge, there is a product of constant-alphabet cells inside this chart. They are the old reward bits, the fair padding bits and the independent reporter pairs, whose selectors and anchors have already been fixed. Identical cell tables can be grouped into a constant number of classes. Denote the energy without the weak terms and optional edge by $`H_{\rm cell}`$. Its restricted partition is exactly
```math
        Z_{\rm fiber}=K_0\,2^{hm}(13/8)^{Bm}.
```
The true energy on these words is between $`H_{\rm cell}`$ and $`H_{\rm cell}+m/4+1`$. The extra terms may depend on the individual reward and padding spins.

In each class keep a most probable composition of the cell alphabet under its independent normalized weights $`2^{-h(a)}`$. There are only polynomially many compositions since the alphabet and number of classes are fixed. Enumerate them, comparing multinomial counts times rational weights exactly, and keep a maximizer. All words of the resulting joint composition have the same $`H_{\rm cell}=E_0`$; their number $N$ obeys $`N2^{-E_0}\ge Z_{\rm fiber}/\mathop{\mathrm{poly}}\nolimits(m)`$ because some composition has at least that fraction of the mass. Standard multinomial ranking and unranking order these words bijectively by $`0,\ldots,N-1`$ using polynomial bit operations.

Increase the bath constant so that $`j\lt K/2`$ and the binomial estimate also covers $`e^\sharp=\lceil D(E_0+m/4+1)\rceil`$ (the old energy bound may be enlarged by a fixed linear factor). Set $`B_{\min}=\binom K{j-e^\sharp}`$. Every composition word admits at least $`B_{\min}`$ fillings by monotonicity of the binomial coefficients up to the middle. Its full energy is evaluated from the printed interactions before unranking a bath set of size $j-DH(x)$. Using the common lower count gives
```math
 \log_2(N B_{\min})\ge B_j+\log_2 Z_{\rm fiber}-m/2-O(\log(m+2)).
```
Thus for large inputs the floor of this logarithm exceeds $`d_*`$. Map binary seeds of that many bits to the corresponding initial segment of the $`N B_{\min}`$ pairs of indices. Divide the seed index by $`B_{\min}`$, unrank the old word by its composition, and unrank the bath using the remainder. Conversely rank each of the two parts to recover the input. Their product may be exponentially large but its *bit length* is polynomial. The circuit needs the witness or a way of identifying an equally useful family of old words. Computing the threshold or filling the bath is inexpensive.

Accordingly a uniform polynomial construction of a shell-valid injective encoder above threshold on YES would put SAT in RP by sampling seeds and verifying native words. If the guaranteed encoder or high-entropy shell output is produced in uniform BQP, the verified decision is in BQP. Only with the external premise $`P=\mathrm{BQP}`$ would this give $P=NP$ by the quantum route.

## A named bond can be forced at constant entropy cost

For the uniform shell both values of any specified bath discrepancy have probabilities bounded below by a positive constant: condition on $x$ and use $(j-DH(x))/K$, with $j/K$ close to $`p=1/(1+2^{1/D})`$ and $DH(x)/K$ uniformly small. Conditioning the uniform shell on that bond being zero or one yields a uniform subset with entropy loss $`-\log_2\Pr[\text{chosen value}]=O(1)`$. This can reverse the single-bond decision even with an $O(1)$ deficit from maximum shell entropy. The native decoder remains sound for high-entropy samplers. On the exact uniform shell the fixed bond and the average bond still agree by exchangeability. This is a reason to specify the output guarantee when using the reduction. [Finite entropy and encoder controls](../experiments/reversible_encoders_on_a_public_energy_shell.py)
