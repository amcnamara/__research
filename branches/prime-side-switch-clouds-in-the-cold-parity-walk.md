# A wrong fixed-time terminal on prime-side switch clouds

Use the original coherent wrong initialization, positive two-round path, physical single-parity heat bath, fixed strengths and any legal private order. Take infinitely many of the same connected YES inputs by choosing $`r=\lfloor q^2/35\rfloor`$ for odd primes $q$ tending to infinity. The printed switch grid then has side $`\lceil\sqrt{35r}\rceil=q`$. Write $k=22230r$. For every fixed $`\epsilon>0`$ and every polynomial upper horizon, at every deterministic readout time $`t\ge k^{4+\epsilon}`$ within that horizon,
```math
       \Pr_{z^0}(Z_{t,1}=0)\le 2^{-20}
           +\frac{2\theta}{1-9\theta}+o(1),\qquad
            \theta=L\eta^{1/540}<2^{-100}.
```
Zero is the correct output on these inputs. The estimate for the two interior neighbors at the named address holds throughout the run, starting at time zero. The error term in the conditional redraw of a single terminal controls the stated lower time threshold. The direct bound through one million sweeps applies at every grid size. [Fixed-time local redraw estimate](fixed-time-local-errors-in-the-cold-parity-walk.md) · [Literal initializer and equilibrium decision](a-cold-parity-walk-on-positive-expander-copies.md)

## Sparse small sets in the two printed shear layers

The bag labels are $`(x,y)\in\mathbb F_q^2`$. Layer $j=0,1$ has the two forward maps
```math
 A_j(x,y)=(x+2y+j,y),\qquad B_j(x,y)=(x,y+2x+j).
```
Keep both generators as undirected edges from every label, including self-loops and parallel edges. The full base degree is eight. Layer $j$ fixes $`a_j=(-j/2,-j/2)`$, where it has two isolated loops. Translating this anchor to zero gives the integral shears $`A=A_0,B=B_0`$ reduced modulo $q$. [Actual generator and bag order](a-fixed-soft-matching-reads-sat-with-expander-copies.md)

Choose $R$ maximal with $`3^{8R+4}+1\lt q`$. Away from its anchor each radius-$`R`$ ball of a layer has at most one cycle, counting loops and two parallel edges as cycles of lengths one and two. Indeed a breadth-first tree with two additional edges would give two based fundamental words of length at most $2R+1$. They do not commute in the free group of the two generator labels. In a graph with one outgoing edge for each directed label, reduction of inverse letters removes precisely immediate reversals, so its based fundamental group embeds in that free group. The two integral shears themselves generate a free group. A nonzero power of $A$ sends $`|y|>|x|`$ into $`|x|>|y|`$, and a nonzero power of $B$ sends the latter cone into the former. Conjugate any alternating reduced word to one beginning and ending in powers of the same generator, using a power avoiding cancellation, and apply it to the opposite cone. Pure powers also act nontrivially.

The two words fix the same nonzero vector modulo $q$. Its stabilizer in $`\mathrm{SL}_2(\mathbb F_q)`$ is conjugate to the abelian group of upper unitriangular matrices. Their commutator thus reduces to the identity. Its integral matrix has infinity norm at most $`3^{8R+4}`$, since each generator or inverse has norm at most three. Congruence to the identity forces equality over the integers, contradicting freeness. This argument applies uniformly at every nonzero translated label.

Let $`K=\lfloor(9/8)^{R/2}\rfloor`$. For all sufficiently large $q$, every set $S$ of at most $K$ nonanchor labels induces at most $`(1+1/16)|S|`$ edges of one layer. Otherwise remove degree-zero and degree-one vertices to obtain a core of average degree $`\bar d>2+1/8`$ and minimum degree two. A uniform directed edge gives the stationary initial distribution for a nonbacktracking walk. The mean conditional entropy of the next $R$ steps given the initial directed edge is at least $`R\log(\bar d-1)`$, by convexity of $`x\log(x-1)`$ on $`x\ge2`$ under the degree-weighted average. From any initial edge, all continuations lie in its head's radius-$`R`$ ball. For any specified endpoint and length there are at most three nonbacktracking continuations in a unicyclic graph. One avoids the cycle, and the other two directions around it have their lap counts fixed by the length. Hence $`(\bar d-1)^R\le3|S|`$, contradicting $`3K<(9/8)^R`$. This also proves the bound for disconnected sets.

On restoring each layer's anchor and adding the layers,
```math
                  e(S)\le(2+1/8)|S|+2,\qquad |S|\le K. \qquad (1)
```
Here the edges are counted with multiplicity. On any connected full-base set $T$ with at most five labels, and every $`S\subseteq T`$, the sharper $`e(S)\le2|S|+1`$ holds for large $q$. Every connected part of $S$ within a single layer fits in one radius-$`R`$ ball. Also $T$ cannot contain both anchors. A walk of four full-base steps from the zero anchor lifts to integer coordinates of absolute value at most $(3^4-1)/2$, while the closest integral representative of $`-1/2\bmod q`$ has absolute value $(q-1)/2$.

## Pinning all terminals toward the correct phase

Consider an auxiliary process on just the two interior half-spins of every internal switch edge. Pin **all** occurrence-terminal half-spins to phase one and give each interior phase one an extra weight $L$. The auxiliary Gibbs mass on an interior set $D$ of ones is proportional to $`L^{|D|}\eta^{B_{\rm sw}(D)}`$, where $`B_{\rm sw}`$ counts only actual switch tables and internal matching violations with the specified pins. The reference empty interior has a failed table at each of the $35r$ pins. The process uses the same uniform raw clock, holding whenever it lands outside this interior.

This process admits an ordered coupling above the true interior for every update when started above it. In offset-corrected phases the mixed-triple cost equals half the number of unequal pairs in its triangle. Two-site copy tables and the internal matches are ordinary ferromagnetic edges. The auxiliary single-site odds of phase one thus increase in all neighboring phases. A true interior update sees only these two switch observations, with an additional physical odds factor at most $L$, even after conditioning on every other raw parity. This proves the coupling by a common uniform threshold, with the actual binary conditional expressed in phase coordinates. Aliasing a clock position with a cell occurs only at terminals, which are fixed in the auxiliary process.

We prove that for every nonempty set of $`j\le K`$ interior ones in an otherwise empty interior,
```math
                    B_{\rm sw}(D)-B_{\rm sw}(\varnothing)\ge j/540. \qquad (2)
```
Introduce one auxiliary center at each original bag vertex, including every subdivision. At a table its mixed indicator is the minimum number of mismatches with a common center. Choose a majority center, taking zero on a tie. For an original internal edge the path from center through its two physical halves to the next center costs the disagreement of the centers plus $`2\lambda_e`$, where $`\lambda_e\in\{0,1\}`$. A pinned terminal adds the disagreement between its center and phase one. If $C$ is the set of one-centers and $`\Lambda=\sum_e\lambda_e`$, the exact excess is thus
```math
            |\partial C|-\#\{\text{terminal centers in }C\}+2\Lambda.
```
Let $f,p$ count bags that are entirely in $C$ or partly in $C$, and $T$ be their union in the base grid. Every such bag touches an interior one, so $`|T|=f+p\le j`$. A partial bag costs at least two cut edges of its internal ring. Each occupied bag can save at most one terminal disagreement. All generator edges from a full bag to an empty bag cross. With $F$ the full bag set, their number is at least $8f-e(F)-e(T)$. Indeed $`2e(F)+e(F,T\setminus F)\le e(F)+e(T)`$. Therefore the center contribution is at least
```math
 p-f+\left[(15/4)f-(17/8)p-4\right]_+
                   \ \ge\ (13|T|-64)/47.
```
The last inequality uses $`[x]_+\ge16x/47`$. For $`|T|\ge9`$ this is at least $`|T|/9`$. For $`6\le |T|\le8`$ the integer contribution is at least one.

For $`1\le |T|\le5`$, apply the small-set version of (1) to each connected part separately. On a part with new counts $f,p$ this gives $`p-f+[4f-2p-2]_+`$. It is at least one except possibly at $f=p=1$. There every label has at least four distinct other neighbors in the full grid. In each of the horizontal and vertical directions at least one of the two displacements is nonzero and gives two distinct neighbors at an odd prime. The full bag therefore has a generator edge going outside the two bags. The partial ring and the two possible saved pins leave a strictly positive contribution here too. Summing gives at least $`|T|/9`$, also valid for empty $T$.

A bag has at most ten original vertices of degree at most three. At most $`60|T|`$ marked interior halves belong to edges touching a one-center. Each remaining marked half belongs to an edge with both centers zero and $`\lambda_e=1`$, with at most two marks there. Thus $`j\le60|T|+2\Lambda`$, proving (2). For an entire connected one-component of the interior graph the same energy gain holds upon erasure in any background. Every switch factor containing two interior ones connects them in that graph. Fixed terminal bits contribute precisely the costs already counted.

## Coupling through polynomial horizons

Put $`n=\lfloor K/2\rfloor`$. Reflect the auxiliary one-site chain by rejecting every step that would create a connected interior one-component larger than $n$. Its invariant law is its Gibbs law conditioned on that restriction, by detailed balance. Start this reflected chain and an unrestricted auxiliary copy at the same conditional equilibrium draw. Start the actual walk at the given coherent word, with its interior zero. The actual interior stays below the unrestricted auxiliary copy. That copy agrees with the reflected chain until its first attempted exit.

In conditional equilibrium any specified component of size $`j\le n`$ has probability at most $`\theta^j`$ by (2) and injective erasure, which stays inside the restriction. A named interior half belongs to a component of size $j$ with probability at most $`9^{j-1}\theta^j`$ by the degree-three traversal count. A single addition can merge at most three previous components. An exit requires some old component of size at least $`\lfloor n/3\rfloor`$. At any prescribed time through $`T_0`$, the probability that a named actual interior half is one is at most
```math
       \frac{\theta}{1-9\theta}
       +(T_0+1)H\sum_{j=\lfloor n/3\rfloor}^n 9^{j-1}\theta^j, \qquad (3)
```
where $`H\le k`$ counts all switch half-spins. Since $K$ grows as a fixed positive power of $q$ and $k=O(q^2)$, the second term decays faster than every inverse polynomial at every polynomial horizon. The cold inequality $`\eta\le(2^{-20}L^{-24})^{1563}`$ and $`L\ge2^{88}`$ imply the stated numerical bound on $`\theta`$.

At the named terminal a phase one with both its interior neighbors zero is a singleton switch component. The 24-raw-bit fixed-time redraw gives its probability at most $`2^{-20}+24(2u)^{-24}d_t`$ where $`u=(1+L\eta^{-2})^{-1}`$ and $`d_t=O_{L,\eta}(k t^{-1/4})`$. Applying (3) at the two actual neighbors proves the terminal claim. More generally, deleting occurrence terminals from a nonsingleton connected component leaves a connected interior set. Each deleted terminal has an interior neighbor unique to its own table. A rooted actual component of size at least $2j$ therefore requires one of the two neighboring halves to belong to an auxiliary component of size at least $j$, up to the same exit event. This bounds growing connected root errors at every deterministic time. [Conditional erasure and time smoothing](fixed-time-local-errors-in-the-cold-parity-walk.md#applying-a-conditional-redraw-to-the-named-component)

There is also a conclusion without a lower cutoff on the individual times. At any polynomial horizon there are at most $`O_{L,\eta}(k^2)`$ deterministic times at which the correct raw-bit probability exceeds $1/3$. Fix a small constant $`d>0`$ with $`24(2u)^{-24}d<1/8`$. Outside at most $`kH_0/(2d^2)`$ times all individual redraw errors are at most $d$, by entropy dissipation for the unthinned scan. Use the singleton conditional bound and (3). Thus a draw at a uniformly random update time among the first $`k^{2+\epsilon}`$ also gives the wrong readout with probability at least $2/3-o(1)$. The location of every possible exceptional time between the early and late ranges is unresolved.

## Reproduction

The finite checks visit 332,314 labels in ten actual radius-nine balls at the prime $`2^{127}-1`$, including eight unicyclic balls. They enumerate 18,200 small connected sets around ordinary and exceptional labels, and 131,840 allocations of full and partial bags. On three printed prime-side clouds they compare 81 exact hostile-pinned energy differences with the center-star calculation. They also compare 24,606 ordered pairs of literal and auxiliary local updates, including all sign offsets and the hostile terminals. A separate four-site chain verifies reflection and the exit bound at 19 deterministic times by rational propagation. [Executable checks](../experiments/check_prime_side_cold_switch.py)
