# Entropy limits for quadratic seed maps into an exact energy shell

The [reversible shell encoder](reversible-encoders-on-a-public-energy-shell.md) can use high-degree Boolean functions when ranking and unranking subsets. For either specified shell in the SAT reduction, choose the linear reservoir constant sufficiently large. Then a generator driven by fair independent bits whose **bath discrepancies** are all quadratic Boolean polynomials has an entropy deficit of order the bath size relative even to the public bath count. This holds on every input. Arbitrary polynomials, connectivity and computation on the old spins are allowed; the proof only uses their number. In particular a reversible circuit made from affine Boolean gates and one parallel layer of Toffoli gates cannot reach the entropy threshold, even if its gate choices depend on a satisfying word.

## A discrete set of possible biases

Let $D$ be the fixed energy denominator, $K=Ln$ the number of bath bonds for $n$ old spins, and $j$ the supplied grid energy. Write $t=j/K$. The bath calibration is $`p=1/(1+2^{1/D})`$. Both the unshifted and the recentered choices satisfy $`|t-p|\le D\theta/L+2/K`$ with a fixed constant $`\theta`$. Both lie below $1/2$ for a sufficiently large fixed $L$.

For a degree-at-most-two Boolean polynomial $f$ over independent uniform bits, its probability of being one belongs to
```math
 \mathcal A=\{0,1,1/2\}\ \cup\ \{1/2\pm 2^{-s-1}:s=1,2,\ldots\}.
```
Indeed the alternating bilinear polar form $B(u,v)=f(u+v)+f(u)+f(v)+f(0)$ has even rank $2s$ by successive symplectic pivot elimination. Squaring the mean of $(-1)^f$ and substituting $u=x+y$ gives the uniform average of $`(-1)^{f(u)+f(0)}`$ over the radical, multiplied by $`2^{-2s}`$. On that subspace the exponent is linear, giving either zero or $`2^{-2s}`$ for the square. This elementary quadratic bias calculation allows a dense polynomial on all seed bits. The set $`\mathcal A`$ is closed. If $D=1$, $p=1/3$ is not dyadic. If $`D>1`$, $`2^{1/D}`$ is irrational by prime factorization, whereas every element of $`\mathcal A`$ is rational. Hence $`\Delta_D=\mathop{\mathrm{dist}}\nolimits(p,\mathcal A)>0`$. It is effectively bounded by enumerating the finite prefix before the remaining tail lies close enough to $1/2$.

## Entropy of the actual spin output

Let $X$ be the old spins and $`Y_i`$ the discrepancy at bath bond $i$. These bits and $X$ uniquely describe the entire word. Write $`u_i=\Pr[Y_i=1]`$. Exact energy and $`H(X)\ge0`$ imply $`\sum_i u_i=j-D\mathbb E H(X)\le j`$. Subadditivity and the binary relative entropy identity yield
```math
 H_2(X,Y)\ \le\ n+\sum_i h_2(u_i)
 \ \le\ n+K h_2(t)-\sum_i D_2(\mathrm{Bern}(u_i)\Vert\mathrm{Bern}(t)).
```
Here the discarded linear term is $`(\sum_i u_i-Kt)\log_2((1-t)/t)\le0`$. For sufficiently large $L$ and all large $m$, $`|t-p|\le\Delta_D/2`$. Each quadratic bath discrepancy contributes at least $`\kappa=\Delta_D^2/(2\ln2)>0`$ bits to the divergence sum, by binary Pinsker. At the mean of a binomial with parameters $K,t=j/K$ its mass is maximal and at least $1/(K+1)$. Thus
```math
   H_2(X,Y)\ \le\ \log_2\binom Kj+n+\log_2(K+1)-\kappa b ,
```
where $b$ counts the bath discrepancies computed by degree-at-most-two polynomials. Enlarge $L$ so $`n\le\kappa K/4`$. For $b=K$ this misses the bath count in logarithmic units by at least $`\kappa K/2`$ for all sufficiently large cases. The native entropy threshold exceeds $`\log_2\binom Kj`$ there. The estimate is unchanged if generating the inputs sometimes consumes more time while preserving the assumed joint uniform seed law.

A classical mixture of $J$ such exact-shell laws has at most $`\log_2 J`$ more entropy than their maximum. It needs exponentially many components to attain the public threshold. For an injective quadratic encoder the uniform seed fills its whole image uniformly; the same bound on image size then applies to any reweighting of that encoder. Exact postselection onto the shell from a larger support with unknown fiber sizes has different hypotheses. So do nonlinear maps driven by biased or correlated inputs. The obstruction applies to the uniform-bit low-degree family even when the native instance is easy. Sampling the correct conditional fixed-weight subset once $X$ is known already circumvents this particular limitation.

## Using a tractable encoder for native search

If a deterministically constructed shell encoder does attain the entropy threshold and permits its pair moments to be computed after arbitrary seed-prefix pins, those computations can give a deterministic native word. Choose the compiler constants for the [anchor-averaged occupation test](anchor-averaged-occupation-score.md). On YES the pre-reporter variational score of the encoder passes that test. The mean anchored conflict score is then separated above the original NO allowance by a fixed fraction of $m$. Compute that mean from the scored pairs. Fix each fair seed bit to the branch with higher remaining mean; the two branch means average to the parent mean. Once the seed is fixed, test both absolute reference signs and greedily delete conflicting records. With $O(d)$ seed decisions, an additive error less than the original slack divided by $4(d+1)$ per score evaluation leaves a passing word. The nonlinear bath need not enter this computation at all: the score only uses original occupations and references. This preserves a role for tractable predictors of the old spins while ruling out a complete quadratic encoder for the bath. [Quadratic bias and entropy controls](../experiments/entropy_of_quadratic_encoders_on_energy_shells.py)
