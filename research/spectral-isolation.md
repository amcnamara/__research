# How much energy range does a fixed isolating experiment need?

Suppose a device supplies t energy settings for N candidate witnesses. The settings are fixed before the feasible subset is known. A setting succeeds on a nonempty subset when one feasible witness lies strictly below all other feasible witnesses. If each setting can use the integer levels 0 through B, then for t > 0 the precise condition for success on **every** subset is

$$N \le 1+tB.$$

For 16-bit witnesses and 256 levels per setting, the minimum is 257 settings. The result allows arbitrary interactions among the bits of a witness. The device incurs an additional physical cost if it must implement those interactions. [Lean proof, including the numerical example](../PhysicalPnp/SpectralIsolation.lean)

## The lower bound

Start with every candidate still feasible. In any successful setting, delete the unique lowest witness. When at least one witness remains, the minimum occupied level in that setting advances by at least one. In every other setting the minimum stays put or increases. Continue with the smaller set. The original difference between ceiling and floor in each setting pays for these advances. Summing the differences pays for at most N − 1 removals. If the device falls short, there is a failing set of at most two plus the sum of the ranges. On binary witnesses this yields an explicit *form* of counterexample, a disjunction listing that many point assignments, with exactly one literal per witness bit per listed assignment. The existence proof does not give a fast construction against a succinctly described device.

The same argument handles real spectra. If setting j has bandwidth Wⱼ and the detector needs a separation of at least δⱼ > 0, sort each energy into a bin of width δⱼ above its baseline. A resolved separation advances the bin by at least one. Hence N ≤ 1 + Σⱼ floor(Wⱼ/δⱼ). The gaps here are hypotheses on the energy levels of the feasible configurations.

## Reaching the bound

Number the candidates from 0 through N − 1. Setting j ramps from 0 to B on ranks jB through (j+1)B and saturates outside that interval. Given a feasible set with at least two members, its first rank x is below tB. Setting floor(x/B) gives x a lower energy than every later feasible rank. Any setting handles a singleton, including the exceptional last rank. A constant setting handles the possible singleton when B = 0. This construction uses arbitrary functions of the rank.

## Relation to isolation lemmas

Mulmuley, Vazirani and Vazirani choose independent site weights *after fixing a feasible family*. Each particular family then has a unique minimum with probability at least one half. Agrawal, Gurjar and Thierauf discuss prior potential arguments and near-tight parameters for lists of additive weights covering arbitrary families. We use the potential argument with arbitrary spectra and give an attaining ramp for that broader device. An actual SAT algorithm may choose settings from its input formula or exploit a restricted family of witness sets. Extending the lower bound to that choice would require an argument about uniform computation. [Mulmuley, Vazirani and Vazirani, §3](https://people.eecs.berkeley.edu/~vazirani/pubs/matching.pdf) · [Agrawal, Gurjar and Thierauf](https://eccc.weizmann.ac.il/report/2020/098/)
