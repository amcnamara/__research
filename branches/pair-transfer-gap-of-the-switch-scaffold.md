# A transverse spectral gap for the bosonic switch scaffold

Let $P$ be the symmetric stochastic transition matrix of the connected free-sign scaffold on $`N\ge2`$ sites, including its loop ports. Write $`g=\lambda_2(I-P)>0`$. On $`t\ge2`$ bosonic site registers, the scaffold Hamiltonian $A$ chooses an initial site uniformly, a second site by $P$, and performs the normalized opposite-sign pair test. A loop contributes zero. Then
```math
                A\ \succeq\ \Delta(I-P_{\rm flat}),\qquad
                \Delta=\frac{g}{Nt(t-1)} ,
```
where $`P_{\rm flat}`$ projects onto all zero-energy bosonic scaffold states. At $t=2$ equality holds for the first positive eigenvalue for every such scaffold. On the [native eight-port scaffold](switching-expander-covers-for-sat.md) one may use $`g=1-5\sqrt2/8`$. This makes a polynomial finite penalty sufficient for an inverse-polynomial gap above the exact YES space and a constant lower bound on scaled total energy on gap-NO.

## Uniform pair transfers

In the normalized occupation basis $`|n\rangle`$, $`\sum_i n_i=t`$, write $`a_i^2|n\rangle=\sqrt{n_i(n_i-1)}\,|n-2e_i\rangle`$, interpreted as zero for $`n_i<2`$. Contraction on two slots with $`\langle ii|`$ equals $`a_i^2/\sqrt{t(t-1)}`$. On symmetric tensors, the normalized pair bra $`(\langle i|-\langle j|)\otimes(\langle i|+\langle j|)/2`$ acts as $`(\langle ii|-\langle jj|)/2`$. Consequently
```math
   A=\frac{K_P}{2Nt(t-1)},\qquad
   K_P=\frac12\sum_{ij}P_{ij}(a_i^2-a_j^2)^*(a_i^2-a_j^2).
```
The directed-port convention assigns probability $1/(dN)$ per port of a $d$-regular scaffold and preserves multiplicity; a self-loop has zero test regardless of its available sign.

Let $`U_{ij}=1/N`$. For any input tensor $v$ apply the scalar Poincaré inequality separately to the output coordinates of $`i\mapsto a_i^2v`$. It gives $`K_P\succeq gK_U`$. Both kernels agree, since vanishing of all differences on the graph is equivalent by connectedness to their vanishing on all pairs. This comparison also holds for complex amplitudes.

Fix an occupation parity $`r\in\{0,1\}^N`$, and write $`n_i=2k_i+r_i`$, $`\sum_i k_i=L=(t-|r|)/2`$. Use only feasible sectors with nonnegative integral $L$. Put
```math
        b_r(k)=\prod_i ((2k_i+r_i)!)^{-1/2},\qquad
        h_i(k)=(2k+r_i)(2k+r_i-1).
```
Conjugating $`K_P`$ by the positive diagonal matrix with entries $`b_r(k)`$ gives the negative Markov generator
```math
 (b_r^{-1}K_P b_r f)(k)=
    \sum_{ij}P_{ij}h_i(k_i)\,[f(k)-f(k-e_i+e_j)].
```
Zero rates contribute zero. For $`i\ne j`$ the undirected annihilation/creation entry has modulus $`P_{ij}\sqrt{n_i(n_i-1)(n_j+1)(n_j+2)}`$. The ratio of the two $`b_r`$ amplitudes converts this to $`P_{ij} h_i(k_i)`$. The diagonal is $`\sum_i(1-P_{ii})h_i(k_i)`$. The chain is reversible for the law proportional to $`b_r(k)^2`$ and irreducible for connected $P$, since each pair at a nonempty site can move one step. For $L=0$ the sector has just one state. Thus the zero space has one basis vector with amplitudes proportional to $`b_r`$ per feasible parity. Every connected choice of scaffold edges has this same kernel.

For $P=U$ this is a zero-range process with a uniform destination and site-dependent rates. Its gap is at least two independently of $L,N,r$ in every nonsingleton sector. Start processes at configurations at distance one transfer. Use identical departures at the minimum of the two site rates with the same uniform destination. The two excess departure rates occur at the discrepant sites in opposite processes. Pair them up to their minimum and send both excess pairs to the same uniform destination. This coalesces the processes, even if that destination is one of the two sources. A remaining unpaired departure moves one discrepancy or coalesces, so the distance stays at most one. Since $`h_i(k+1)-h_i(k)=8k+4r_i+2\ge2`$, coalescence occurs at rate at least two until it occurs. Afterward use identical trajectories. For every function the Lipschitz seminorm in the single-transfer metric contracts under the semigroup by at least $`e^{-2s}`$ at time $s$, first on neighbors and then by shortest paths. A nonconstant real eigenfunction of eigenvalue $`\lambda`$ for the negative generator contracts by exactly $`e^{-\lambda s}`$ and has positive finite seminorm. Hence $`\lambda\ge2`$. This gives the stated bound for $A$. At $t=2$ the only nonsingleton sector has $r=0,L=1$ and generator $2(I-P)$, proving sharpness. The graph-to-mean-field comparison for general zero-range rates has a broader probabilistic formulation. [Hermon and Salez, Theorem 2 and Corollary 3](https://arxiv.org/abs/1808.00325)

## What a finite penalty protects

Use the native operator $B=(N^2/4)H$ with $H$ the average of the $`J>0`$ normalized native opposite-pole tests. Its norm is at most $b=N^2/4$. The full positive Hamiltonian on the bosonic space is $`H_\Lambda=\Lambda A+B`$. It has the same common zero space as $A,B$ for every $`\Lambda>0`$. In the estimates below set $`L_0=\Lambda\Delta`$ and $`P_0=P_{\rm flat}`$.

First consider its compression $`C=P_0 B P_0`$ on the flat space. For $`t\ge N+1`$ this space is spanned by the projective sign powers $`v_w=(w/\sqrt N)^{\otimes t}`$. Each word has cost $`c_w`$, the fraction of native pair tests it fails. Let $V$ have columns $`v_w`$, and write $`G_k`$ for their Gram at power $k$. The [word-frame bound](initial-overlap-for-signed-switch-states.md) gives $`\|G_k-I\|\le\eta_k=(1+e^{-2k/N})^N-1`$. Choose $t$ such that $`\eta_{t-2}<1`$, for example $`t\ge2+N\ln(4N)`$. For each native test $`\nu`$ let $`D_\nu`$ be diagonal on words, its entries being the signed pair amplitudes on two registers multiplied by $N/2$. Their values belong to $`\{0,1,-1\}`$, with nonzero exactly when the test fails. Consequently
```math
      V^*BV=J^{-1}\sum_\nu D_\nu G_{t-2}D_\nu,\qquad
      J^{-1}\sum_\nu D_\nu^2=\mathop{\mathrm{diag}}\nolimits(c_w).
```
This sandwich by positive quadratic forms gives a *multiplicative* estimate even at cost $1/J$. Ordered increasingly, the flat eigenvalues $`\nu_j`$ and classical costs $`c_{(j)}`$ satisfy
```math
 \ell c_{(j)}\le \nu_j\le u c_{(j)},\qquad
 \ell=\frac{1-\eta_{t-2}}{1+\eta_t},\quad
 u=\frac{1+\eta_{t-2}}{1-\eta_t}.
```
Indeed the denominator of the variational quotient in sign coordinates is the quadratic form of $`G_t`$, whose spectrum lies in $`[1-\eta_t,1+\eta_t]`$. The number of zero eigenvalues is exactly the number of compatible projective words.

For $`j\le\mathop{\mathrm{rank}}\nolimits P_0`$ the full eigenvalues obey
```math
 \frac{\nu_j}{(1+\sqrt{b/L_0})^2+\nu_j/L_0}
       \ \le\ \lambda_j(H_\Lambda)\ \le\ \nu_j .
```
For the upper bound use the flat space in the min–max principle. For the lower bound take a unit vector $v$ orthogonal to the first $j-1$ flat eigenvectors. Its projected part $`P_0v`$ is still orthogonal to these. Write $`E=\langle v,H_\Lambda v\rangle`$ and $`p=\|(I-P_0)v\|^2\le E/L_0`$. The triangle inequality gives
```math
  \nu_j(1-p)\le\|B^{1/2}P_0v\|^2
       \le (\sqrt E+\sqrt{bp})^2.
```
Rearrange and apply min–max on this codimension-$`(j-1)`$ space. Above the flat dimension every full eigenvalue is at least $`L_0`$, by $`B\succeq0`$. In particular at $`L_0\ge b`$ the low eigenvalues are at least $`\nu_j/5`$.

On YES every positive classical cost is at least $1/J$. With $`L_0\ge b`$ the full spectral gap above the exact compatible kernel is at least $`\min\{L_0,\ell/(5J)\}`$. On the native gap-NO image every word incurs at least $hM$ failed active blocks after selecting optimal switches, and $`Jc_w=\sum_i A_iB_i\ge\sum_i\min(A_i,B_i)\ge hM`$. Here $`A_i,B_i`$ count the failures on the two switch poles, $M$ is the block count, and $`h=1/4-10\alpha>0`$. Thus $`\lambda_1(H_\Lambda)\ge\ell hM/(5J)`$. Bounded occurrence gives $`J\le DM/4`$ from $`d_{i,+}d_{i,-}\le Dd_i/4`$, hence a constant lower bound at the stated horizon and fixed compiler parameters. The coefficients, number of registers and required penalty are polynomial. This is a spectral promise for a uniformly specified Hamiltonian. Preparing its low-energy state on every YES remains open.

## Low-energy overlap in the full bosonic space

The finite penalty also gives a direct estimate for the [gauge-averaged initialization test](initial-overlap-for-signed-switch-states.md). Let $Q$ project onto the full spectrum of $`H_\Lambda`$ up to $`a\lt L_0`$ and put $`F=I-P_0`$. Then
```math
               \|FQ\|\le \frac{b}{L_0-a}=:\beta.
```
On $F$ the diagonal block $`F H_\Lambda F`$ is at least $`L_0 I`$, and its coupling to $`P_0`$ is $`FBP_0`$. The equation $`(F H_\Lambda F)(FQ)-(FQ)H_{\Lambda,Q}=-FBP_0Q`$ and integration of the separated semigroups bound the norm by $`b/(L_0-a)`$.

Use the orthonormal word isometry $`W=VG_t^{-1/2}`$. The earlier comparison gives $`\|W^*BW-D\|\le\xi=(\eta_{t-2}+\eta_t)/(1-\eta_t)`$ for $`D=\mathop{\mathrm{diag}}\nolimits(c_w)`$. Let $R$ denote the word-label projector onto costs greater than $a+z$, $`z>0`$. The defect of $`W^*Q`$ as an intertwiner from $`H_{\Lambda,Q}`$ to $D$ has norm at most $`\xi+b\beta`$, since $`W^*H_\Lambda=W^*B`$. Using the same separated-semigroup estimate gives $`\|R W^*Q\|\le(\xi+b\beta)/z`$. Write $`f_{a+z}`$ for the word fraction at or below $a+z$. For any state $`\rho`$ fixed across right-site sign encodings, the gauge average satisfies
```math
 \left(\mathbb E_g\mathop{\mathrm{Tr}}\nolimits(Q_g\rho)\right)^{1/2}
 \le \left(\sqrt{f_{a+z}}+\frac{\xi+b\beta}{z}\right)
          \sqrt{\mathop{\mathrm{Tr}}\nolimits(P_0\rho)}
       + \beta\sqrt{\mathop{\mathrm{Tr}}\nolimits(F\rho)} .
```
Split $`\sqrt\rho`$ into its orthogonal outside-flat, good-label, and bad-label pieces before applying $`Q_g`$. The good piece has mean squared Hilbert–Schmidt norm $`f_{a+z}\mathop{\mathrm{Tr}}\nolimits(P_0\rho)`$ by word transitivity. Apply the triangle inequality in mean square and the two operator bounds. Fixed $`a+z<1/4`$ gives exponentially small $`f_{a+z}`$ on this image. Any prescribed inverse-polynomial overlap bound follows with suitable polynomial $`\Lambda`$ and $`t=C N\log N`$. The displayed error from a polynomial penalty is inverse polynomial even if the exact-flat frame error is exponentially small. A start prepared from the actual edge signs can depend on the encoding.

## Evolution with the penalty left finite

Take $`L_0>b`$ and $`\beta_0=b/(L_0-b)`$. The lowest $`\mathop{\mathrm{rank}}\nolimits P_0`$ eigenvalues of $`H_\Lambda`$ are at most $b$ and the next one is at least $`L_0`$. Their spectral projector $`Q_b`$ obeys $`\|FQ_b\|\le\beta_0`$ by the preceding estimate. Since the two projectors have equal rank, principal angles give $`\|P_0-Q_b\|=\|FQ_b\|`$. At every real time $s$ the propagator $`U(s)=e^{-isH_\Lambda}`$ preserves $`Q_b`$. Splitting $`P_0`$ at $`Q_b`$ thus gives $`\|F U(s) P_0\|\le2\beta_0`$ and, by adjunction at $-s$, $`\|P_0 U(s)F\|\le2\beta_0`$. In the differential equation for $`P_0 U(s)P_0`$, its coupling to the complementary block is $`P_0 B F U(s)P_0`$. Integration yields
```math
          \|P_0 U(s)P_0 - e^{-isC}P_0\|\le2|s|b\beta_0 .
```

For encoding-independent $`\rho`$, measure the orthonormal flat word label after full evolution and count outcomes of cost at most $a+z$, rejecting the outside-flat outcome. The mean success probability $p$ over the right-sign encodings satisfies
```math
 \sqrt p\ \le\ [\sqrt{f_{a+z}}+|s|(\xi+2b\beta_0)]\sqrt{\mathop{\mathrm{Tr}}\nolimits(P_0\rho)}
       +2\beta_0\sqrt{\mathop{\mathrm{Tr}}\nolimits(F\rho)} .
```
In the flat block compare first to $`e^{-isC}`$ using the displayed bound, then to the diagonal evolution using the word-frame estimate $`|s|\xi`$. Diagonal word phases preserve good-label mass. The outside-block term is bounded by its transfer norm. For any prescribed polynomial time horizon and inverse-polynomial target bound one can take a sufficiently large polynomial penalty. This result is for the specified static Hamiltonian; an additional driver acting within the flat space could mix word labels.

The finite control certifies both positive semidefinite comparisons in 180 parity sectors by rational elimination, checks 5,096 directed pair transfers and the sharp two-register normalization on five walks. Direct construction in ordered-tuple amplitudes verifies 12 finite-penalty YES and NO gap certificates and 96 word-frame entries for small signed triangles. A separate two-level calculation checks 24 mixing propagators against the finite-time bounds. [Occupation-sector and finite-penalty checks](../experiments/pair_transfer_gap_of_the_switch_scaffold.py)
