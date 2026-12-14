# Transient calibration errors and the cold readout time

On the entire connected YES corner family, a prescribed polynomial readout time $`t\ge k^{5/2+\epsilon}`$ gives the wrong first physical parity with probability at least $`1-2^{-20}-2^{-98}-o(1)`$ for every fixed $`\epsilon>0`$. The printed coherent initialization, the actual single-site heat bath and all original strength and layout assumptions are as before. At the other end of the time range, the first 42-bit cell stays completely at its initial word with probability at least $1-54/1000-o(1)$ through $A k$ updates, where
```math
                       A=\frac{1}{1000(9L)^{960}\eta}>2^{3243986}.
```
The penalty and compiler strengths are fixed as $k=22230r$ grows. The earlier $`2^{-332000}`$ correct-bit bound through $10^6 k$ applies at every individual input size. There is still a range of individual deterministic times between these conclusions. [Actual wrong start](a-cold-parity-walk-on-positive-expander-copies.md) · [All-grid interior comparison](low-order-shear-orbits-and-cold-terminal-readouts.md)

## A fixed-time estimate for a binary heat bath

Let $`P=k^{-1}\sum_i P_i`$ resample a uniform bit of a strictly positive law $`\pi`$. Each $`P_i`$ is conditional expectation on functions in $`L^p(\pi)`$ and is reversible. Suppose every full single-site conditional has both atoms at least $`u>0`$. From a point $x$ with $`H=\log(1/\pi(x))`$, we have at every integer $`t\ge0`$
```math
       \max_i\|\delta_x P^t-\delta_xP^tP_i\|_{\rm TV}^2
          \le \frac{32 e^{H/k} k^{5/2}}{u(t+1)} . \qquad (1)
```
This is an estimate at the specified iterate. The usual relative-entropy dissipation gives local stationarity at a random time and bounds how many exceptional times there can be. [Liu, Mohanty, Raghavendra, Rajaraman and Wu, Theorem 1.3](https://arxiv.org/html/2405.20849v4)

Here is a direct proof of (1). On a binary conditional fiber write $E$ for the mean. For $`1\lt p\le2`$ and complex $`|z|\le u\sqrt{p-1}/16`$, the operator $E+z(I-E)$ contracts complex $L^p$. Write the input as $m+h$ with $Eh=0$ and $`D=\max |h|`$. If $`D>4|m|/u`$, the input norm is at least $`u(D-|m|)`$ from the atom attaining $D$, and the output norm is at most $`|m|+|z|D`$. This proves the claim there. Constant inputs are immediate. Otherwise the path from $m$ to $m+zh$ stays outside the disk of radius $`|m|/2`$ about zero. The Hessian of $`|w|^p`$ in two real dimensions has eigenvalues $`p(p-1)|w|^{p-2}`$ and $`p|w|^{p-2}`$. Taylor expansion about $m$ followed by averaging gives
```math
 \begin{aligned}
 E|m+h|^p-|m|^p&\ge \tfrac12p(p-1)(|m|+D)^{p-2}E|h|^2,\\[0pt]
 E|m+zh|^p-|m|^p&\le \tfrac12p(|m|/2)^{p-2}|z|^2 E|h|^2 .
 \end{aligned}
```
The linear terms vanish. In the lower bound a segment crossing zero can be split there, since the second derivative along it is locally integrable for $`p>1`$. Our choice of $z$ gives $`|z|^2\le (p-1)/[2(1+4/u)]`$, which makes the upper increment no larger than the lower one.

Integrating over fibers and averaging the $k$ operators shows that $P+z(I-P)$ is a contraction in the same disk. Differentiate its $(t+1)$-st power at zero. Cauchy's coefficient bound, applied to its scalar matrix elements in dual unit vectors, yields
```math
             \|(I-P)P^t\|_{p\to p}\le\frac{16}{u(t+1)\sqrt{p-1}}.
```
For a density $`f=P^tf_0`$, write $`\mathcal E_i(g)=\langle g,(I-P_i)g\rangle_\pi`$ and average these forms to obtain $`\mathcal E`$. A stationary $`P_i`$-step from $X$ to $Y$, Jensen's inequality and Cauchy–Schwarz give
```math
 \|f\pi-(P_i f)\pi\|_{\rm TV}^2
       \le \frac{8}{p^2}\mathcal E_i(f^{p/2}).
```
Indeed $`|a-b|\le(2/p)|a^{p/2}-b^{p/2}|(a^{1-p/2}+b^{1-p/2})`$ and $`E_\pi f^{2-p}\le1`$. Also $`\mathcal E_i\le k\mathcal E`$, and Cauchy–Schwarz applied to the integrals of the scalar powers gives
```math
 \mathcal E(f^{p/2})\le\frac{p^2}{4(p-1)}\langle f^{p-1},(I-P)f\rangle_\pi.
```
Hölder's inequality and the preceding operator bound price the square of each single-site distance by $`32k\|f_0\|_p^p/[u(t+1)(p-1)^{3/2}]`$. Take $p=1+1/k$ and $`\|f_0\|_p^p=e^{H/k}`$ to obtain (1).

In the physical chain $`H\le k\log 2+10944r\log L`$ and $`u=(1+L\eta^{-2})^{-1}`$. The fixed 24-bit redraw for a singleton terminal multiplies the single-site distance by at most $`24(2u)^{-24}`$. For $`t\ge k^{5/2+\epsilon}`$ its contribution tends uniformly to zero. All other correct-root cases have at least one of the two neighboring interior halves at phase one. The all-modulus reflected comparison bounds those at every polynomial time. [Conditional redraw and singleton erasure](fixed-time-local-errors-in-the-cold-parity-walk.md#applying-a-conditional-redraw-to-the-named-component) · [Interior bound](low-order-shear-orbits-and-cold-terminal-readouts.md)

## The first departure from the 42-bit calibration cell

In the hostile auxiliary cloud a nonempty connected interior component of size $j$ costs an integer number of extra failed observations at least $`\max(1,j/960)`$. Thus the chance a given interior half is one at time $s$ is at most
```math
 \sum_{j\ge1} 9^{j-1}L^j\eta^{\max(1,j/960)}+\Delta_T
       \le 2(9L)^{960}\eta+\Delta_T,\qquad 0\le s\le T .
```
Here $`\Delta_T`$ is the previously bounded exit probability, smaller than every inverse polynomial at polynomial $T$. For $`j>960`$ use the geometric ratio $`9L\eta^{1/960}<1/2`$. Until the first departure, the cell is its initial all-ones raw word. A selected cell site then has change probability at most $`L\eta`$ whenever its exterior neighbors are at their initial values. Only the three terminal sites have exterior switch neighbors, two each. Summing the unconditional hazard of a first departure over the independent uniform choices of raw address gives
```math
       \Pr(\tau_{\rm cell}\le T)
       \le (T/k)\big[42L\eta+6\{2(9L)^{960}\eta+\Delta_T\}\big].
```
At $`T=\lfloor Ak\rfloor`$ this proves the claim. The numerical scale follows from $`\eta\le(2^{-20}L^{-24})^{1563}`$, $`L\ge2^{88}`$, $`9<16`$ and $`1000<2^{10}`$. In particular $A$ is a fixed number of sweeps for fixed parameters. A run that looks continuously for the first correct raw bit can eventually succeed even while a deterministic readout remains biased.

## Literal communication heights

Hold the six surrounding half-spins fixed and keep the three terminal tables in the loss. Start at the coherent all-ones raw cell. Write $`p=0,\ldots,7`$ for the three terminal error bits, with the named bit at weight one. A coherent destination has all internal tables and all 21 matches satisfied. The communication height is the smallest possible maximum number of local observation failures along a sequence of single raw flips from the initial word to that destination. Vary the two neighbors of the named terminal as shown and keep the other four at phase zero.

| Neighbor phases | First raw read with error | Coherent destination heights for $`p=0,1,\ldots,7`$ |
| --- | ---: | --- |
| Both zero | 2 | 0, 3, 3, 3, 3, 3, 3, 4 |
| One zero and one one | 2 | 1, 4, 4, 3, 4, 3, 4, 4 |
| Both one | 1 | 1, 3, 3, 2, 3, 2, 4, 3 |

The heights count absolute failures. A mixed neighboring pair makes its terminal table fail at either raw value. For verification, use two affine coordinates for each of the seven variable-side triplets, four for the odd check violations, three for the terminal values, and 21 for matching disagreements. XOR the coordinates of the initial word from this vector. A raw flip adds a fixed column. The sublevel search visits every reachable vector under each cap and traces a shortest witness for each found destination back to direct literal rows. At good boundaries the sublevels through costs one to four contain respectively 13, 376, 18,251 and 208,475 reachable states. If the entire exterior parity word is held fixed, its conditional cell law gives every other word mass at most $`L^{42}\eta`$ times the coherent atom at good boundaries. Starting at that atom, invariance therefore bounds the probability of any cell error at each time by $`2^{42}L^{42}\eta`$ under any fixed sequence of internal refreshes. The full walk changes the exterior.

## Extending the attractive comparison to the cell

In coordinates where an error is one, a local even parity check has conditional cost differences $1,-1,1$ as the number of other errors rises. Replacing its energy by $(0,1,0,-1)$ on counts $0,1,2,3$ yields an attractive upper update for the actual check. Keep all other first-cell costs exact, use field $L$ toward each error, and even pin all six switch neighbors at the favorable zero phase. The resulting upper cell has
```math
                        \Pr(\text{all 42 in error})\ge(1+1/L)^{-42}.
```

Indeed every check costs at least $-1$. Three checks use the distinct singleton labels $1,2,4$. A reward of $-1$ requires that its check-side endpoint at that singleton be in error. The path from this endpoint through its match, its label triple and the terminal's match to the good external table then pays at least one, by inspecting the endpoint bits. The three paths use separate costs. The fourth check therefore gives a global energy floor of $-1$. All 42 errors attain it, with three failed terminal tables and four rewarded checks. The external field now gives a word missing $d$ errors at most $`L^{-d}`$ times the all-error mass. Summing proves the assertion. This comparison would favor the correct YES answer even in an isolated cell whose true equilibrium strongly favors the coherent wrong word. Handling the intermediate deterministic times still calls for the actual odd-check transitions. [Literal sublevel and upper-model checks](../experiments/check_cold_calibration_transient.py)

The checker certified 1,280 complex conditional contractions by outward rational square-root bounds, checked 537 polynomial-coefficient and Dirichlet identities, visited 490,241 sublevel states across the specified boundary conditions, and rescored 904 path steps directly on the printed variables. It also enumerated 384 endpoint and triple assignments in the attractive-upper payment. [Reproduction](../experiments/check_cold_calibration_transient.py)
