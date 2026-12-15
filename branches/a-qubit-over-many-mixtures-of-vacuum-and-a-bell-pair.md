# A qubit over many mixtures of vacuum and a Bell pair

[A projection test on one side](one-sided-agreement-tests-for-a-fixed-quantum-wire.md) extends the estimate to noncommuting directions on entangled physical inputs.

Use $n$ independent physical pairs with state
```math
 \rho=\tfrac12 |00\rangle\langle00|+\tfrac12|\psi\rangle\langle\psi|,
 \quad |\psi\rangle=(|01\rangle+|10\rangle)/\sqrt2,
 \qquad a=\mathrm{diag}(3/4,1/4).
```
Both marginals are $a$. Consider two [local placements](how-many-independent-copies-change-a-moving-wire.md) of the same wire of dimension $m$. The left produces the wire in $W$, the right in $Y$. Each placement consists of local isometries with its own arbitrary finite shared pure resource independent of the input. The output spaces agree, including all work. Put
```math
 e^2=\mathrm{Tr}\big(\rho^{\otimes n}(W-Y)^\dagger(W-Y)\big),
 \qquad d=\mathrm{Tr}\big((a\otimes a)^{\otimes n}(W-Y)^\dagger(W-Y)\big).
```
Then
```math
                         d\le150\,m^{3/4}\sqrt e . \qquad (1)
```
In particular a single qubit cannot keep $d$ bounded away from zero when $e$ tends to zero. An explicit wire of dimension $`n+1`$ does so below. This leaves a gap in the required dimension, which by (1) is at least $`\Omega(e^{-2/3})`$ for constant separation.

The partial transpose has a negative principal minor on $`00,11`$, excluding the product decomposition used in [the separable comparison](a-fixed-quantum-wire-over-many-separable-memories.md). Instead retain the other copies of the **local marginal** in a norm calculation. Their geometric weights pay for finding one lowering operator on a randomly chosen set of positions. The true bipartite error throughout uses $`\rho^{\otimes n}`$.

## The two placements

Use the [contraction identity](a-fixed-quantum-wire-over-many-separable-memories.md#which-prior-appears-in-each-sum). Denote the prior Schmidt probabilities by $`\eta_r,\omega_s`$. The left contraction $T$ maps physical input with $r$ to physical output with $`h,s`$, where $h$ indexes the wire. The right contraction $U$ maps physical input with $s$ to physical output with $`h,r`$. One composes the producing isometry with the adjoint of the other placement's local isometry. No loss is removed from the errors.

On one physical qubit the matrices
```math
 I,\quad A=2|0\rangle\langle1|,\quad B=A^\dagger/\sqrt3,\quad
 D=\mathrm{diag}(-1/\sqrt3,\sqrt3)
```
are orthonormal for $`\mathrm{Tr}(aX^\dagger Y)`$. They are orthogonal also for the row norm squared $`\mathrm{Tr}(aXX^\dagger)`$, with weights $`g=(1,3,1/3,1)`$, and the geometric square norm $`\|a^{1/4}Xa^{1/4}\|_2^2`$, with weights $`\sqrt g`$. Direct multiplication gives diagonal correlation form $`\mathrm{Tr}(\rho(X^\dagger\otimes Y))`$ with entries $`\lambda=(1,1,1/3,-1/3)`$. Thus the ordinary complex coefficient is one and the geometric coefficient is $`1/\sqrt3`$, consistent with [George and Tomamichel v3, Theorem 50](https://arxiv.org/pdf/2505.15281v3#page=35). The exact matched operators are the linear span of $`I,A`$, containing only scalar self-adjoints. Even on tensor powers, matched matrices are triangular with constant diagonal, so there is no nontrivial matched projection.

Write $z$ for a tensor word of this basis, with products $`g_z,\lambda_z`$. Denote by $`t_z,u_z`$ the coefficients of $`T_{h,sr},U_{h,rs}`$ with open indices. Form vectors in the same index order $`h,s,r`$,
```math
 f_z=\sqrt{\eta_r}\,t_z,\qquad b_z=\sqrt{\omega_s}\,u_z.
```
The two overlaps subtracted from 2 with multiplier $`2\Re`$ in $`e^2,d`$ are respectively $`\sum_z\lambda_z\langle f_z,b_z\rangle`$ and $`\langle f_0,b_0\rangle`$, where $`0`$ denotes the identity word. From the column and row contractions,
```math
 \sum_z\|f_z\|^2\le1,\qquad
 \sum_{z,h,s,r}\omega_s g_z|t_z|^2\le m,\qquad
 \sum_{z,h,s,r}\sqrt{\eta_r\omega_sg_z}\,|t_z|^2\le\sqrt m.
 \qquad (2)
```
The last inequality is Cauchy. The same holds on exchanging $`T,U`$ and their priors.

Call a word matched if it uses only $`I,A`$, and identify it with the subset $S$ of sites carrying $A$. Expand $`e^2`$ as the two column defects plus the sum of $`\|f_z\|^2+\|b_z\|^2-2\lambda_z\Re\langle f_z,b_z\rangle`$. All terms are nonnegative. Consequently
```math
 \sum_{\text{unmatched }z}(\|f_z\|^2+\|b_z\|^2)\le3e^2/2,\qquad
 \sum_S\|f_S-b_S\|^2\le e^2.
 \qquad (3)
```
Each column defect is at most $`e^2`$. For matched words, (2) also gives
```math
 \sum_S 3^{|S|/2}\,2|\langle f_S,b_S\rangle|\le2\sqrt m. \qquad (4)
```

## Retain the spectators

For $`0\lt e\le1`$ set $`k=\lceil4\log_3(1/e)\rceil+1`$, so $`(k+2)e\le4`$. Work with any set $J$ of live sites. In the left contraction alone, apply $T$ to the physical and resource halves of the canonical purifications of $`a^{\otimes n}`$ and $`\eta`$. Call the output $`\Xi`$, keeping the untouched labels. Group the spectator sites into the input and output indices
```math
 R=(x,r),\qquad S'=(y,s),\qquad
 \alpha_R=a_{\bar J}(x)\eta_r,\qquad \beta_{S'}=a_{\bar J}(y)\omega_s ,
```
where $`a_{\bar J}(x)`$ is the product of diagonal weights. The input index $R$ has an untouched copy. This grouping changes no contraction. In particular $x$ and $y$ need not agree.

On each live physical site with its label, the matched plane is spanned by
```math
 u=(\sqrt3|00\rangle+|11\rangle)/2,\qquad
 v=(A\otimes I)u=|01\rangle .
```
Project $`\Xi`$ onto live strings in $`u,v`$ with at most $k$ occurrences of $v$, retaining **all** spectator vectors. Call the result $`\Theta`$, its part with exactly $`\ell`$ occurrences $`\Theta_\ell`$, and put $`\delta=\|\Xi-\Theta\|`$. Then
```math
 \delta\le3 m^{1/4}e,\qquad
 \sum_{\ell=0}^k(\ell+2)^2\|\Theta_\ell\|^2\le52\sqrt m. \qquad (5)
```
Indeed the orthonormal expansion on the full purification assigns weight $`\|f_z\|^2`$ to word $z$. Discarded matched words have $`|S|\gt k`$. Their total weight is at most $`e^2+2\sqrt m\,3^{-(k+1)/2}`$ by (3) and (4). All unmatched words together cost at most $`3e^2/2`$. For the second bound, the unmatched and matched difference terms cost at most $`(5/2)(k+2)^2e^2`$. The overlap terms cost at most $`12\sqrt m`$ by (4) since $`\ell\le|S|`$ and $`\sup_{j\ge0}(j+2)^2 3^{-j/2}\le6`$ on integers. This second estimate removes a logarithmic factor.

## Read one lowering

Expand $T$ now on the live sites only. For $`j\in J`$ let $`T_j`$ be its matrix coefficient for $A$ at $j$ and $I$ elsewhere on $J$, mapping $R$ to $`(h,S')`$. Put
```math
 B_j=\overline{T_j},\qquad K=\sum_{j\in J}B_j^\dagger B_j,\qquad
 L=A/\sqrt3,\qquad Z=\sum_{j\in J} L^{(j)}\otimes B_j .
```
The bar means entrywise conjugation. Both the column and row projections hold as operator inequalities on the open indices. Indeed averaging $`T^\dagger T`$ against the live marginal gives the sum of coefficient column squares. Averaging $`TT^\dagger`$ gives the row squares weighted by $`g_z`$ on the live words. Hence $`K\le I`$ and $`\sum B_jB_j^\dagger\le I/3`$. Here all wire outputs stay together.

The operator $Z$ acts only on the untouched live labels and the untouched copy of $R$, creating a second output index of type $`(h,S')`$. This is a norm test, with no label access in either physical placement. On the initial vector each label action has squared norm $`c=1/3`$ and different sites give orthogonal changes. Consequently $`\|Z\Xi\|^2\le c\,\mathrm{Tr}(\alpha K)`$ by contractivity. Within the live plane the compressions of $`L,L^\dagger L`$ acting on labels are $`|u\rangle\langle v|`$ and $`cI+|v\rangle\langle v|`$. Components outside the plane are orthogonal across distinct sites. Writing $`C_F`$ for the coefficient of $`\Theta`$ with $v$ on $F$, as a matrix from the untouched input label to the original output, gives
```math
 \|Z\Theta\|^2=c\langle\Theta|K|\Theta\rangle+P,\qquad
 P=\sum_{F\subseteq J}\left\|\sum_{j\in J\setminus F} C_{F\cup\{j\}} B_j^{\mathsf T}\right\|_2^2 .
 \qquad (6)
```
Above the cutoff take the coefficients zero. At degree one $`C_{\{j\}}=T_j\sqrt\alpha`$.

On vectors with at most $`\ell`$ sites orthogonal to $u$, the [collective test](a-fixed-quantum-wire-over-many-separable-memories.md) bounds both $`Z,Z^\dagger`$ in norm by $`2\sqrt{\ell+1}\|L\|`$. For terms acting on an excited site use the row bound and sum site excitation probabilities. For terms acting on $u$, each output excitation set has at most $`\ell+1`$ possible contributing sites. Apply Cauchy followed by the column bound. The adjoint exchanges the bounds. Each action changes the excitation count by at most one, including on the whole orthogonal complement. Thus at most five input counts can contribute to each output count of $`Z^\dagger Z`$, giving by (5)
```math
 \|Z^\dagger Z\Theta\|\le4\|L\|^2\sqrt{5\cdot52}\,m^{1/4}\le90m^{1/4}.
```
Expand $`\|Z\Xi\|^2`$ about $`\Theta`$ and drop the positive square. The $K$ expectation decreases by at most the column defect $`e^2`$ through $T$, since $K$ acts on the untouched index. Projection changes it by at most $`2\delta`$. Hence
```math
 P\le 2\cdot90m^{1/4}\delta+(e^2+2\delta)/3\le543\sqrt m\,e .
```
Test the $`F=\varnothing`$ matrix of (6) against the unit diagonal matrix in Hilbert–Schmidt norm having entries $`\sqrt{\beta_{S'}/m}`$ at $`(h,S')`$. This gives
```math
 G_J(T)=\sum_{j,h,S',R}\sqrt{\alpha_R\beta_{S'}}\,|(T_j)_{hS',R}|^2
 \le\sqrt{mP}\le24m^{3/4}\sqrt e . \qquad (7)
```
The mirror test on $U$ uses the opposite two priors.

## Return every matched word

The sum in (7) takes the geometric square norm on spectator matrices. This is why retaining the spectators matters. By geometric orthogonality it includes the following nonnegative contribution from full matched words,
```math
 G_J(T)\ge\sum_{S:\,|S\cap J|=1}\sum_{h,s,r}
       3^{(|S|-1)/2}\sqrt{\eta_r\omega_s}\,|t_S|^2 .
```
Choose sites of $J$ independently with probability $`1/3`$. On any nonempty $S$, even the event that a specified one of its sites is the unique live one in $S$ gives expected multiplier
```math
 \tfrac13 (2/\sqrt3)^{|S|-1}\ge\tfrac13 .
```
Thus by (3), the overlap identity and $`2|xy|\le|x|^2+|y|^2`$,
```math
 d\le \tfrac72 e^2+3\,\mathbb E_J\big[G_J(T)+G_J(U)\big]\le150m^{3/4}\sqrt e.
```
Use any positive upper bound on $e$ and take a limit at zero. Above one use $`d\le4`$. The [Lean check](../lean/OneLiveCoordinateOnEntangledInputs.lean) covers the singleton estimate after restricting to $S$, the projection price from the stated norm estimates and the final scalar combination.

## What changes with a growing wire

Take identical local isometries in the two placements, applied on the producing side only. With $`\alpha=1/8`$ and $N$ the diagonal number of ones, use blocks
```math
 F_j=\sqrt{\alpha/n}\,A^{(j)}\quad(1\le j\le n),\qquad
 F_0=\sqrt{I-4\alpha N/n}.
```
Every nonzero outcome label has exact matching on the true state and zero mean on either marginal. The independent squared error is at least $`2\alpha`$. On the true state the sole error comes from label zero. The diagonal joint law gives $`\mathbb E(N_L-N_R)^2=n/2`$, and the scalar derivative bound gives $`e^2\le2\alpha^2/((1-4\alpha)n)`$. The resources here are trivial.

[Full contractions](../experiments/one_live_lowering_over_vacuum_and_bell_inputs.py) check twenty examples through four copies, including unequal prior ranks $`2,3`$, complex perturbations and column loss. Each nonempty live subset and each live cutoff was tested. On four copies the growing wire gave $`e^2=0.00937824`$, $`d=0.257038`$. The single qubit with hit $`A^{\otimes4}/64`$ has no full-word singleton coefficients, yet $`\mathbb E G_J=0.0005011721`$ in each orientation. This checks the distinction between deleting the spectator sites and retaining their weighted matrices. The general entangled-input transfer remains open here.
