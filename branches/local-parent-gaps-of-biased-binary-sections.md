# Local verification gaps of the biased binary section

There is a specified complete doubled ten-symbol SAT reduction on which the exact coherent binary-section target has an exponentially small gap for **every** bounded-locality, polynomial-total-norm Hamiltonian having it as its unique ground state. This holds on every input. On a second choice of the padding parameters there are exponentially many low modes in the square root of the instance size, even if a polynomial ground-space degeneracy is allowed. The padding itself has an [efficient coherent circuit](preparing-biased-sections-through-random-cluster-bonds.md). The result concerns a local Hamiltonian for the final target, and allows nonstoquastic interactions and arbitrary long-range placement of its local terms.

## A two-phase factor on a complete image

Use a loopless bounded-degree edge expander on an odd number $N$ of vertices such that $`|\partial S|\ge(2/5)|S|`$ for every $`|S|\le N/2`$. The [project's Margulis–Gabber–Galil construction](sampler-counterexamples.md#the-source-formula-and-the-information-shared-across-a-cut) gives this inequality on $N=s^2$ for all sufficiently large odd $s$, keeping parallel edges with multiplicity. For each edge $uv$ introduce a fresh bit $`z_e`$. For each of the two clauses $`\neg x_u\vee x_v,\ x_u\vee\neg x_v`$, print both its proper ternary completions by $`z_e`$ and $`\neg z_e`$. Double every resulting clause as in the base verifier. For either setting of $`z_e`$, a disagreeing edge now costs exactly two violated clauses; an agreeing edge costs zero. The pad has $`8|E|=\Theta(N)`$ proper clauses, bounded occurrence, and perfect words at both constant vertex signs.

Start with the [normalized doubled SAT gap source](balanced-projection-residual.md#a-projection-verifier-with-the-same-minimum-loss). Append independent pads occupying at most a fixed small fraction of the clause count. A YES has perfect extensions. If the old NO threshold was $`\gamma_0 m_0`$, the padded fraction is at least $`\gamma_0 m_0/(m_0+m_{\rm pad})`$, a fixed positive constant. Start with strict slack if a particular lower threshold is desired. Use the standard ten-symbol section on this actual enlarged source. Pick a common positive rational bias parameter $t$ sufficiently small for the [original word tail bound](biased-binary-sections-of-the-ten-symbol-verifier.md) at the new threshold and also $`a=W_0/W_1<1/32`$. The word marginal of each pad on its $N$ vertex bits is then exactly proportional to $`a^{2|\partial S|}`$, where $S$ is the set of ones. Pad third bits are independent fair bits, and distinct pads and the old word law are independent. The pure section has the same measured word marginal through its local reference ports.

Define the pad phase to be $+1$ when $`|S|>N/2`$ and $-1$ otherwise. Both values have probability $1/2$ by complementation and odd $N$. For the middle band $`B_w=\{||S|-N/2|\le w\}`$, provided $`w\le N/4`$, each word in the band has boundary at least $N/10$. Using both constant words in the denominator gives
```math
                   p=\Pr(B_w)\le \tfrac12(2a^{1/5})^N. \qquad (1)
```

## The variational partner and ordered projector tests

Read each pad vertex bit at a fixed incident clause port. On an arbitrary section basis vector one ten-bit clause string can affect at most three such readouts. This defines a phase-sign unitary $S$ diagonal on the *whole* ambient space, also at invalid sections. A term acting on at most $k$ physical qubits can change at most $w=3k$ of the measured vertex bits; for an explicit word register use $w=k$. Extra ancillas do not increase the count. Consequently a term connecting opposite phase subspaces must connect two basis vectors in $`B_w`$. The statements below only need this support property, so they apply also to gates controlled by other coordinates when their transitions still obey the width bound.

Let $`H=\sum_j h_j`$ with $`J=\sum_j\|h_j\|`$, and suppose a normalized ground state $`\psi`$ has the target pad marginal. Its amplitudes can carry phases and can be entangled with other systems. The vector $`S\psi`$ is orthogonal to $`\psi`$. Writing $`\Pi_\pm`$ for the two phase projections and $`E_0`$ for ground energy, the Rayleigh excess is
```math
 \langle S\psi,H S\psi\rangle-E_0
   =-4\mathop{\mathrm{Re}}\nolimits\langle\Pi_-\psi,H\Pi_+\psi\rangle
   \le 2Jp. \qquad (2)
```
For each term both vectors in the cross term can be restricted to the band; twice the product of their norms is at most their summed squared norms. A unique ground state therefore has spectral gap at most $2Jp$. One pad of order $`N=\Theta(m_0)`$ is available at a small fixed clause fraction by rounding $s$ to a nearby odd integer. Equation (2) bounds the gap by $`\exp(-\Omega(m_0))`$ for polynomial $J$ and even for $`3k\le N/4`$. If a ground state's pad marginal is only within total variation $`\eta<1/2`$ of the desired one, the same argument applied to $`(S-\langle S\rangle)\psi`$ bounds its orthogonal Rayleigh excess by $`2J(p+\eta)/(1-4\eta^2)`$. Constant target error gives no exponential conclusion.

There is an order-sensitive use of the same support estimate. Let each contraction $`K_j`$ have $`\|K_j\|\le1`$, preserve $`\psi`$ exactly, and obey the width bound. This includes a sequence of local accepting projections or reflections fixing the target. The two output phase components of $`[K_j,S]\psi`$ are orthogonal, and each can use input only from the opposite phase inside the band. Thus $`\|(K_j-I)S\psi\|=\|[K_j,S]\psi\|\le2\sqrt p`$. Telescoping the unnormalized accept branch yields
```math
              \|K_T\cdots K_1 S\psi-S\psi\|\le2T\sqrt p .
```
Polynomially many such operations leave the orthogonal excitation nearly fixed. Target-projecting tests using these operations would accept it with probability near one. This calculation allows arbitrary ordering and does not require the contractions to commute. It does require each individual operation to fix the final target. General preparation circuits and intermediate targets in an annealing path need a separate analysis.

## Many independent phase modes

Use $b$ pads each of order $N$. For any product of their phase signs, the corresponding twist of $`\psi`$ has Rayleigh excess at most $2Jbp$: opposite product signs require a phase change in some pad, so both endpoints belong to the union of the $b$ bands. The $2^b$ twists are orthonormal since the measured pad phases are independent fair bits. By the minimum-trace variational principle the sum of the lowest $2^b$ eigenvalues of $`H-E_0`$ is at most $`2^b\cdot 2Jbp`$. At least half of these eigenvalues are at most $4Jbp$ by nonnegativity. This conclusion does not assume that the twists diagonalize $H$.

Take $N$ and $b$ both of order $`\sqrt{m_0}`$, with constants small enough that $bN$ fits the chosen fixed overhead. Then at least $`2^{\Omega(\sqrt{m_0})}`$ eigenvalues lie within $`\exp(-\Omega(\sqrt{m_0}))`$ of the ground energy. In particular the same upper bound holds on the gap *above* any polynomial-dimensional ground space containing the target. The native verifier is disconnected across the deliberately appended factors. Each factor can be removed for decision or prepared by the global bond circuit, while coherent preparation of the original hard component remains open. A low-loss word on a YES can lie entirely in one pad phase.

The [finite control](../experiments/local_parent_gaps_of_biased_binary_sections.py) checks the exact padded loss, the cut probability, local-projector Rayleigh costs, ordered reflections, and orthogonality and trace bounds for two independent pads.
