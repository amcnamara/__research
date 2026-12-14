# The named thermal pair as a uniform orbit statistic

Use the [single named spin pair](one-distant-spin-pair-for-sat.md) at physical weight $b=0$. Let $`x\in\mathbb F_2^n`$ be a data word on the plain graph, and let $m$ count edges. A perfect leaf assignment on an edge is forced if the endpoints are equal and has two possible values otherwise. Thus the data law is proportional to $`2^{|\delta(x)|}`$, where $`\delta(x)`$ is the cut. Uniform sampling of a class of an explicit commuting affine action gives exactly this law. Its stabilizers, orbits, simultaneous diagonalization and individual transition steps have elementary polynomial algorithms.

## The abelian action and its invariant state

The group $`H=\mathbb F_2^m`$ acts on pairs $`(x,z)\in\mathbb F_2^{n+m}`$ by
```math
         S:(x,z_e)\longmapsto(x,z_e+S_e(1+x_i+x_j)),\qquad e=ij .
```
At fixed $x$, the orbit permits arbitrary changes on uncut edges and retains the bits on the cut. Thus there are exactly $`2^{|\delta(x)|}`$ orbits over $x$. A canonical representative puts all uncut bits to zero. The stabilizer is the coordinate subspace of subsets of $`\delta(x)`$. Drawing a uniform orbit gives the desired two data spins even if no edge register is output.

Each generator is an affine Clifford permutation implemented by a NOT and two controlled NOTs on its private edge target. Hadamards on all edge qubits simultaneously diagonalize the generators. At fixed $x$, the joint character on a Fourier-basis edge word $y$ has bit $`y_e(1+x_i+x_j)`$ at $e$. The maximally mixed state on the common invariant subspace therefore has the desired data law. Its normalized pair trace decides SAT with the stated constant gap. This uses a common invariant **subspace**, with orbit vectors as one orthonormal basis. Merely choosing a uniform input word and forming its uniform orbit superposition leaves its data word unchanged.

On the maximally mixed full input, a measured character supported on $S$ has multiplicity
```math
              \sum_{x:S\cap\delta(x)=\varnothing}2^{|\delta(x)|}.
```
The conditional data law is exactly the target law with the endpoints of each edge in $S$ pinned equal. This follows by forcing the Fourier bits on uncut edges to the stated character and allowing every bit on the cut. Consequently each outcome is an Ising contraction minor rather than a fresh arbitrary sign distribution. The probability of the trivial character is $`\mathbb E_{x\text{ fair}}2^{-\#\mathrm{uncut}(x)}`$. If the graph has a matching of size $r$, this is at most $(3/4)^r$ by independence on that matching. The nonisolated portion of the bounded-degree compiled graph has a matching of linear size in its edge count, by greedily deleting edges incident to either endpoint at each choice. Uniform full-space projection is thus exponentially rare on this family.

The same orbit task can be expressed with a nilpotent group of class at most two. Let $W$ have coordinates $(t,x,z)$ and let $H$ act linearly on $W$ by the same shears using $`t+x_i+x_j`$. In $`W\rtimes H`$ the commutator subgroup lies in the central $z$ coordinates. Conjugacy on the named subset $`\{(t,x,z)\in W:t=1\}`$ is exactly the affine action above, since conjugation by $W$ fixes $W$. This is uniform sampling of classes **inside that specified subset**. The distribution of an unrestricted random group element is different.

## A global update and an exact two-sector test

Given a data word $x$, choose a uniform subset $A$ of its cut edges, then choose independent fair orientations on the components of $(V,A)$, making each selected edge bichromatic. The resulting data word is one step of the orbit walk that alternates a uniform stabilizer element with a uniform point fixed by it. Its stationary distribution is proportional to the number of stabilizer elements $`2^{|\delta(x)|}`$, by the uniform joint law on compatible $(x,A)$. The empty subset is possible from every state, so the walk is irreducible and aperiodic. Each step costs polynomial time, and only the mixing of the terminal observable would be needed. General slow mixing of Burnside walks is known. [Goldberg and Jerrum](https://doi.org/10.1017/S096354830100493X) · [Bond formulation](bipartite-bonds-for-the-named-spin-pair.md)

Write $`O(x)=(-1)^{x_u+x_v}`$. For a specified $x$ let $h(x)$ be the probability that $u,v$ connect after independently retaining each edge of $`\delta(x)`$ with probability $1/2$. For the one-step operator $K$,
```math
                     (KO)(x)=O(x)h(x).
```
Connectivity forces the original relative orientation along the path. Disconnection makes the new product fair. By stationarity the mean of $O(x)(1-h(x))$ is zero. If $`D_+`$ and $`D_-`$ are the conditional mean disconnection probabilities in the two terminal sectors, the equilibrium signed mean is exactly $`(D_--D_+)/(D_-+D_+)`$. The denominator stays bounded below at fixed maximum degree: closing all retained edges incident to $u$ has probability at least $`2^{-\deg u}`$ at every $x$. Thus constant-accuracy estimates of the two *sector-specific averages*, or polynomial convergence of this observable from an efficiently prepared initial law, suffice without demanding full-state mixing. For a fixed data word $h(x)$ itself is accessible by ordinary independent percolation. How to obtain the required sector averages on the compiled family is open. [Finite group and kernel controls](../experiments/abelian_orbits_for_the_thermal_spin_pair.py)
