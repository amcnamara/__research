# Reading the SAT gap in total equilibrium energy

There is a bounded-degree, zero-field Ising reduction with fixed rational couplings, exactly two supplied ground configurations and a fixed Hamming energy margin. At one fixed inverse temperature, a single equilibrium draw gives the SAT answer from **total energy alone**, with exponentially small error in the old clause count. Even the energy per physical site has a constant gap around a public threshold. The two temperature extremes still admit efficient sampling. General hardness of approximating vertex and edge averages in spin systems is established. Here an exact local identity transfers the extensive phase agreement to the ordinary energy while retaining the old Gibbs marginal and all ground configurations. [Earlier work on spin observables](https://arxiv.org/abs/2206.11606) · [Source model](thermal-parity-at-the-exact-interaction-order.md)

## A two-spin identity

In bit coordinates relative to an anchor sign, write the selector as $s$ and two fresh spins as $a,b$. Add the nonnegative energy
```math
       K_s(a,b)=(2+2s)a+(2-s)b-ab .
```
At $s=0$ the energies on $00,10,01,11$ are $0,2,2,3$. At $s=1$ they are $0,4,1,4$. Both partition sums at inverse temperature $`\beta_*=\ln2`$ are $13/8$. Their mean energies are $11/13$ and $8/13$, respectively. Both satisfy $`K_s(a,b)\ge a+b`$. Writing every bit as half of one minus the product of its physical sign with the anchor gives a constant and only pair interactions. In particular the gadget is invariant under simultaneous reversal of all signs.

For any chosen pairs of old spins, let $`s_i`$ be their disagreement and take one endpoint as anchor. Adding $B$ disjoint copies per pair multiplies the partition sum at $`\beta_*`$ by $`(13/8)^{Bm}`$, independently of **every** old spin. For $m$ pairs with correlations $`C_i`$, the exact change in mean physical energy is
```math
                 \frac{B}{26}\left(19m+3\sum_i C_i\right).
```
This identity requires equilibrium on the original system. Either orientation of the test can be installed, by replacing $s$ with $1-s$. Thus the two orientations have exactly equal partition sums at the test temperature, while their energy difference is $`3B\sum_i C_i/13`$. Their ground fillings are the same. Both statements permit nonidentical couplings in the old model.

## One unconditioned energy measurement

Use the two-ground-word expander version of the [selector construction](thermal-parity-at-the-exact-interaction-order.md#supplying-the-entire-ground-ensemble-and-two-tractable-temperature-ranges). For every real selector choose the private reference of one of its locking terms. These $m$ anchors are distinct. Write $`s_i=1`$ for relative disagreement, the active value. Before fixing $B$, enlarge the constant expander penalties in both old rounding estimates as follows. Each layer has $`N_j\le C_j m`$ sites. With all outside spins fixed, round its minority to its chosen majority. Ignoring the optional unit probe for the moment, the energy gain is at least $`b_j`$ per changed site, allowing for all incident weak edges. Within each majority choice the total relative mass of minorities of size at least $m/32$ is at most $`2^{N_j-b_jm/32}`$ against its homogeneous filling. Choose $`b_j>32(C_j+2)`$. Both are attainable by increasing the corresponding expander couplings. The homogeneous sector masses used in the earlier reduction are unchanged by those increases. Inserting the optional probe costs at most a factor two. The earlier wrong-relative-majority probability is also exponentially small. Consequently, except with probability $`e^{-\Omega(m)}`$, all but $m/16$ of the chosen pairs are active on YES, and all but $m/16$ are passive on NO.

Let $`0\le H_0\le C_0 m`$ be the known energy range of the entire old Hamiltonian, and let $`n_0\le A m`$ bound its site count. All constants have now been fixed. Write $d=3/13$, $M=Bm$, and choose the integer $`B\ge 16\max(1,C_0,A)/d`$. Conditional on the entire old word, the $M$ reporter energies are independent in $`[0,4]`$. By Hoeffding's bound their sum differs from its conditional mean by more than $dM/16$ with probability at most $`2\exp[-2M(d/16)^2/16]`$. The old word has exactly its original Gibbs law. Outside these two exceptional events the **total** energy satisfies
```math
    H/M\le 8/13+3d/16 \quad(\mathrm{YES}),\qquad
    H/M\ge 11/13-2d/16 \quad(\mathrm{NO}).
```
With $`n=n_0+2M`$, the threshold for $H/n$ is the fixed number $19/52$. On YES the upper bound follows by dividing by at least two. On NO use $`n/M\le2+d/16`$ and the lower bound above. On both sides the gap from the threshold exceeds $d/10$. Because $H/n$ is uniformly bounded, the expectation also has a fixed gap for all sufficiently large $m$. Finitely many smaller sources can be decided by enumeration. Repetition on disjoint variable sets in the native source before compilation is another way to meet a fixed lower size limit. The ground energy offsets in this comparison are fixed by the specified nonnegative penalties.

The old Hamming cost is at least $`\gamma d_0`$, where $`d_0`$ is distance to the nearer constant old word. Comparing the full word to that orientation incurs distance at most $`(1+2B)d_0+\sum(a+b)`$, since each anchor serves only $2B$ new spins. The full cost is at least $`\min(1,\gamma/(1+2B))`$ times distance to the nearer constant word. Thus the only ground words are the two constants. All couplings and degrees are still bounded. The high-temperature heat-bath and cold two-chart algorithms of the linked construction apply with new fixed constants.

## Tolerance to temperature and variational error

Let the bad event be the failure of the energy bounds just proved, with target probability at most $`e^{-c m}`$ for sufficiently large inputs. Write $`H\le C m`$ with $`C=C_0+4B`$. At any other inverse temperature $`\beta`$ the likelihood ratio against the target law is at most $`e^{|\beta-\beta_*|Cm}`$, by normalizing the exponential tilt over the stated energy range. The same single-draw decision and its exponential tail hold throughout the fixed interval $`|\beta-\beta_*|\le c/(2C)`$. This claim is about the total energy of the constructed Hamiltonian. The exact marginal identity is used at the central temperature only.

There is also a weaker preparation target. If a proposed classical state $Q$ has relative entropy at most $`\eta m`$ to the thermal law anywhere on this interval, the binary event inequality gives
```math
          Q(\mathrm{bad})\le (\eta m+\ln2)/(cm/2).
```
This follows by grouping good and bad states in the entropy sum and bounding the binary entropy by $`\ln2`$. The same result holds for a quantum state after measuring in the spin basis, by dephasing or data processing. For sufficiently small fixed $`\eta>0`$ one energy measurement succeeds with probability at least $2/3$. Equivalently the variational free-energy deficit measured in natural log units can be proportional to system size. An efficient uniformly prepared state meeting this bound on the full promise, or a uniform bounded-error quantum estimate of the actual intensive energy to accuracy $d/20$, would put SAT in BQP. Under the external premise $P=BQP$ it would give $P=NP$. The present argument supplies the readout and the permitted preparation error. Constructing such a state or estimate remains open. [Exact controls](../experiments/total_energy_at_the_selector_temperature.py)
