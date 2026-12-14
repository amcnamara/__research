# Reading several native parity bits when the witness can change

Add $k$ free mask rows $`R\in\mathbb F_2^{k\times n}`$ and $k$ marked outputs to the [four-class verifier](one-relative-active-sign-of-an-isolated-native-word.md) by using one deterministic parity chain per row. All queries for one verifier use the same graph. After fixing the reference and masks, the legal joint outputs are exactly $RW$ for the nonempty set of accepting witnesses $W$. The word realizing an output can change on every query. No consistency between different masks is assumed.

## A quantitative extraction from a classical joint response

Let a uniform procedure on evidence $R$ return $`z\in\mathbb F_2^k`$. Suppose $`\Pr[z\in RW]\ge\delta`$ for uniform independent rows and its internal randomness. Write $`s=|W|`$, $q=2^k$ and $`p_w=\Pr[z=Rw]`$. If $`\delta>s/q`$, an efficiently queryable noisy predictor has a heavy Fourier coefficient at an accepting word. Explicitly its sum over the accepting words is at least $`(q\delta-s)/(q-1)`$.

To construct it at one given mask $h$, choose $`u\ne0`$ uniformly in $`\mathbb F_2^k`$, then choose $R$ uniformly subject to $`u^\top R=h`$. Choose all rows except one with $`u_i=1`$ fairly and determine that row by the constraint. Return $`(-1)^{u\cdot z}`$. For its expected response $f(h)$, orthogonality gives
```math
  \widehat f(w)=\mathbb E_{h}[(-1)^{w\cdot h} f(h)]
       =\frac{q p_w-1}{q-1}.
```
In this expectation $R$ is exactly uniform and independent of $u$. At each legitimate response at least one accepting witness matches, giving $`\sum_{w\in W}p_w\ge\delta`$. Thus at least one accepting coefficient is at least $`(\delta-s/q)/(s(1-1/q))`$. The classical heavy-parity decoder with independent chosen queries lists it and verifies it. The guarantee gives polynomial time for a polynomial bound on $s$ and inverse-polynomial margin $`\delta-s/q`$. In particular, exact legal answers suffice with $`k=\lceil\log_2 s\rceil+1`$, or with this choice made using a polynomial upper bound on $s$. Only a joint output is used; each of $k$ individually legal bits could come from different words and violate this hypothesis. [Elementary list decoder](one-relative-active-sign-of-an-isolated-native-word.md#reading-the-bit-with-weak-correlation) · [Original inner-product decoding](https://www.wisdom.weizmann.ac.il/~oded/X/gl.pdf)

With a uniformly implementable quantum response circuit, the probability of recovering *some* accepting word is at least
```math
        \sum_{w\in W}|\widehat f(w)|^2
        \ \ge\ \frac{(q\delta-s)^2}{s(q-1)^2}.
```
Implement the preceding randomization coherently, apply a phase to the parity of its response, reverse the preparation and the procedure, then Fourier-transform the uniform mask register. Its amplitude at $w$ with clean work is $`\widehat f(w)`$. A uniform nonzero $u$ can be prepared to the needed inverse-polynomial precision, or exactly sampled for the classical version. Repeated successful ordinary circuit verification gives one-sided acceptance. This is a statement about a list of classical answer bits or a circuit producing them. The [earlier quantum address test](reading-witnesses-from-random-guard-parity-tests.md) supplies a different input interface with interference between addresses.

For arbitrary witness counts, ordinary randomized isolation before the construction still suffices if the guarantee holds on isolated verifiers. The new extraction applies directly on the *original* few-witness verifier without selecting a distinguished witness. When it supplies a uniform quantum algorithm on the isolated trials it gives SAT in BQP, hence $P=NP$ under the external premise $P=BQP$. No uniform response with the required excess success has been constructed on every such input.

## How many witnesses can conceal a false globally consistent response?

Fix a word $`v\notin W`$. The answers $Rv$ pass every $k$-row consistency test exactly when $W+v$ meets every subspace of codimension at most $k$. For $`1\le k\lt n`$ the **smallest possible** such $`|W|`$ is $`2^{k+1}-1`$.

For the lower bound start with the zero subspace, which avoids $W+v$. If its dimension is $`t\lt n-k`$, there are $`2^{n-t}-1\ge 2^{k+1}-1`$ nonzero cosets. With fewer witnesses, one coset avoids the translated set. Add its representative to the current subspace, preserving avoidance, and continue to dimension $n-k$. Taking this as the kernel of $R$ exposes $Rv$ as illegal. For equality take all nonzero vectors in a $(k+1)$-dimensional subspace translated by $v$. Every codimension-$`k`$ kernel meets that subspace nontrivially. This elementary count is the binary instance of the projective blocking-set bound. If $`k\ge n`$, the identity mask already exposes every false word.

The extremal example is a small native verifier: fix $n-k-1$ input bits equal to their target values and require that the other $k+1$ do not all equal the remaining positions of $v$. The deterministic NOR encoding and the four public classes preserve its exact set of inputs. Returning $Rv$ is then always legal despite $v$ failing the original verifier. This obstructs identifying a true witness merely by insisting the fitted linear answer be legal at every mask. An algorithm may inspect the printed verifier, or use several outputs bearing information beyond that fixed answer. The exact obstruction and the sufficient noisy extraction have different hypotheses and thresholds. [Finite mask and incidence controls](../experiments/reading_several_native_parities_with_changing_witnesses.py)
