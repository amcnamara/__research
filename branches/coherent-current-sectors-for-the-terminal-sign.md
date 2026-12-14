# Coherent current sectors for the named terminal sign

Two positive states needed for a signed current test can be prepared efficiently on the [complete named-pair construction](one-distant-spin-pair-for-sat.md). A separate circuit puts the terminal correlation itself in the amplitude ratio of one qubit conditional on a measured pattern of virtual edge signs. On the required sign class its ideal conditional measurement has bias at least $24/25$ in magnitude. The class is exponentially rare on the physical graphs. The unconditional output of this particular measurement has a polynomial classical simulation.

## Preparing currents with prescribed odd vertices

For an edge set $F$, let $`\partial F`$ be its odd-degree vertex set. Use independent edge parameters $`0\lt z_e<1`$, and let $`Z_D(z)=\sum_{\partial F=D}\prod_{e\in F}z_e`$. Start a ferromagnetic random-cluster bond register with opening parameters $`p_e=2z_e/(1+z_e)`$ and cluster factor two. A [polynomial quantum circuit](preparing-biased-sections-through-random-cluster-bonds.md) prepares its positive square-root amplitudes to inverse-polynomial error. Retain bonds $A$ on which $`\partial F=D`$ has a solution supported in $A$. Each component must meet $D$ evenly. By binary elimination, append a uniform superposition of its $`2^{|A|-n+c(A)}`$ solutions. Divide the bond weight by that count to get the joint unnormalized weight
```math
 2^n\prod_{e\in A}(p_e/2)\prod_{e\notin A}(1-p_e)
 \,\mathbf1[F\subseteq A,\ \partial F=D] .
```
Given $F$, its own edges are open and each remaining bond independently opens with probability $`z_e`$. Erase these conditional rotations and forced bits. The remaining pure state has amplitudes proportional to $`\prod_{e\in F}\sqrt{z_e}`$ on $`\partial F=D`$. This is a coherent version of the even-subgraph coupling, including its affine translates. [Grimmett and Janson](https://arxiv.org/abs/0709.3039)

For $`D=\varnothing`$ all bonds are eligible. For $`D=\{u,v\}`$ we need connectivity. At $`z_e=\theta=(1-c)/(1+c)`$ on the named graph, this eligibility has probability at least $3/4$. Indeed, [conditioning this same bond measure on bipartiteness](bipartite-bonds-for-the-named-spin-pair.md) gives the antiferromagnetic expansion, and the absolute terminal correlation is bounded by its connection probability. Connectivity is increasing and bipartiteness decreasing, while the unconditioned random-cluster law has positive association. The lattice inequality follows directly from supermodularity of the component count in its positive weight. Hence removing the conditioning can only increase the connection probability. Both prescribed current states are efficiently prepared on either side of the reduction.

Applying the full edge Pauli $Z$ string to the two states yields expectations $`s_D=Z_D(-\theta)/Z_D(\theta)`$ and $`s_\varnothing=Z_\varnothing(-\theta)/Z_\varnothing(\theta)`$. The physical correlation is $`[Z_D(\theta)/Z_\varnothing(\theta)]s_D/s_\varnothing`$. Each parity signal is exponentially small on the printed family. For $k$ edge-disjoint odd cycles of length at most $d$, partition the current configurations into cosets of their cycle toggles. Conditional on a coset the $k$ choices are independent because their edge supports are disjoint. If a cycle has length $l$ and representative occupancy $j$, the conditional absolute parity bias of its toggle is $`|1-\theta^{l-2j}|/(1+\theta^{l-2j})\le (1-\theta^d)/(1+\theta^d)`$. Multiplying these bounds and averaging proves exponential suppression for both boundaries. The construction has a linear number of such physical cycles. Preparation of the two sectors alone leaves a relative-precision problem for this Pauli test.

## A qubit conditioned on virtual signs

Instead take $`z_e=\theta_e^2`$ for known positive edge magnitudes $`\theta_e<1`$. Add a virtual edge $uv$ of current weight one. In the bond preparation this edge is always open, so the two vertices are contracted during bond sampling; retain the edge when drawing the uniform even subgraph. The same joint-weight identity gives the state
```math
            \sum_{b=0}^1 |b\rangle
               \sum_{\partial F=bD}\prod_{e\in F}\theta_e\,|F\rangle
```
up to normalization. Here $b$ is virtual-edge occupation. No separate source-sector postselection is required. Hadamards on the physical current edges give a joint amplitude at edge-sign word $y$ and flag $b$ proportional to $`Z_{bD}(((-1)^{y_e}\theta_e)_e)`$. In spin coordinates $`Z_\varnothing`$ is the uniform-spin mean of the strictly positive product $`W_y(x)=\prod_{ij}(1+(-1)^{y_e+x_i+x_j}\theta_e)`$, and $`Z_D`$ is the same mean with $`O(x)=(-1)^{x_u+x_v}`$ inserted. Thus conditional on $y$ the qubit is exactly $`(|0\rangle+C_y|1\rangle)/\sqrt{1+C_y^2}`$ in the ideal circuit. Its $X$ bias is $`2C_y/(1+C_y^2)`$. A virtual sign change by a cut changes $`C_y`$ only by the computable endpoint gauge sign.

For the physical all-negative target, a successful gauge class requires odd virtual parity on every odd cycle. On a coset of the disjoint cycle toggles, the positive current state factors into independent two-entry positive vectors on these toggles, separately at either flag. In the Fourier measurement each has probability at most $1/2$ of the negative $X$ outcome. Indeed its $X$ expectation is nonnegative. The cycle-character projectors preserve each toggle coset, so discarding coherences between cosets does not change the bound. The ideal probability of the whole target gauge class is at most $`2^{-k}`$. The large conditional bias describes the ideal state; inverse-polynomial global preparation error does not control an exponentially rare conditional output.

For unrestricted virtual signs this particular measurement is itself efficiently simulable. A flag $X$ outcome $(-1)^j$ has joint weight with $y$ proportional to
```math
 \big(\mathbb E_x[ W_y(x)(1+(-1)^j O(x))]\big)^2 .
```
Expand in two spin replicas $x,x'$. Summing over $y$ gives each relative spin $t=x+x'$ weight proportional to $`\prod_{ij}(1+\theta_e^2(-1)^{t_i+t_j})`$ provided $`t_u=t_v`$. Sample this zero-field ferromagnet with $u,v$ identified, choose $x$ uniformly, and set $`j=x_u+x_v`$. Conditional on those words the $`y_e`$ are independent. An edge gets a fair virtual sign if the replicas have opposite edge parities. Otherwise its virtual sign agrees with the common parity with probability $`(1+2\theta_e/(1+\theta_e^2))/2`$. This sampler reproduces the full measured joint law, up to the chosen ferromagnetic sampling accuracy. It does not estimate the sign of the prescribed rare class.

The [exact control](../experiments/coherent_current_sectors_for_the_terminal_sign.py) checks both current boundaries, every virtual-sign amplitude ratio and every replica output probability. It also tests the disjoint-cycle suppression when the terminal sign can take either value.
