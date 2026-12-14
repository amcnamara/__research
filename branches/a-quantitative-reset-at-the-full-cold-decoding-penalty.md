# A quantitative reset at the full cold decoding penalty

At **every** originally allowed compiler strength, private layout and fixed decoding penalty $`0<\eta\le(2^{-20}L^{-24})^{1563}`$, the first physical parity of the native heat bath gives the wrong YES answer at every prescribed polynomial time from the coherent wrong initializer. More precisely, for the connected family with $k=22230r$ raw parities, every polynomial $T$ satisfies
```math
      \limsup_{r\to\infty}\ \sup_{0\le t\le T(k)}
        \Pr_{z^0}(Z_{t,1}=0)\le 16/L\le 2^{-84}. \qquad (1)
```
The bound is uniform over the legal private layouts. The equilibrium probability of zero exceeds $`1-(2^{20}-9)^{-1}-2^{-58m}`$. The same trajectory visits zero on the $`\eta^{-2}`$ sweep scale in the cold parameter. The supremum in (1) is taken over the probabilities of individual update times. [Physical construction and stationary signal](a-cold-parity-walk-on-positive-expander-copies.md) · [First visits](when-the-cold-parity-first-appears-and-when-it-is-read.md)

The proof replaces the former small-penalty recovery constant by an explicit microscopic path calculation. The changed boundary conditions and the conditional marks below are comparison devices. The native walk retains its two actual observation rounds, the full microscopic weight $W$, its uniform raw address and its original starting word. The resulting obstruction applies to this readout of this sampler. The general signed-input marginal estimator remains open. [Earlier recovery and restart theorem](the-cold-first-parity-at-every-prescribed-time.md)

## Projecting onto 128 words

Use the first cell in error coordinates, with six temporarily clear exterior halves. In each of seven groups write $`v_1,v_2,v_3`$ for the three copies and $`c_1,c_2,c_3`$ for their matched partners. Each $`c_i`$ enters at most one other nontrivial observation, either an odd check or a terminal table. Let $`\ell`$ be the seven majority values of the $v$ groups in error coordinates. Its canonical word $`C_\ell`$ sets all six sites of each group to their majority. The projected loss $`H(\ell)=B(C_\ell)`$ counts the failures of the four checks and three terminals.

Every word admits a nonincreasing path of at most 35 raw flips to $`C_\ell`$. First set each disagreeing $`c_i`$ to its $`v_i`$, paying for any newly failed observation by repairing that match. In a mixed group next flip its minority $`v_i`$ to the majority, paying for its match by repairing the triple. Flip its $`c_i`$ to repair that match. This takes at most five steps per group. In addition, **every loss-neutral flip preserves $`\ell`$**. A $`v_i`$ flip changing the majority would take one mixed triple to another and change its match by one. All other raw flips preserve its majority directly. In particular every word reachable from $`C_\ell`$ by neutral flips can be returned there in at most 35 neutral steps.

For a change of one majority, flip its six raw sites in a chosen order. Let $U$ be the minimum over these 720 orders of the sum of the positive raw loss increments. For all 896 directed changes between the 128 canonical words the following table gives the count at each pair $(U,H'-H)$.

| $U$ | $H'-H$ | Directed changes |
| ---: | ---: | ---: |
| 0 | $-3$ | 16 |
| 0 | $-2$ | 192 |
| 0 | $-1$ | 48 |
| 1 | 0 | 384 |
| 1 | 1 | 48 |
| 2 | 2 | 192 |
| 3 | 3 | 16 |

For levels $2,3,4,5,6,7$, the maximum number of successive group changes required to reach a strictly lower level, using only $`H'\le H`$ and $`U\le1`$, is respectively $3,3,2,1,1,1$. At level one a single such change suffices to reach a word whose one failed observation is the second, third or fourth odd check. From each of those three words a path of 18 raw flips takes the word to $`o=C_0`$ with total positive increment exactly two. These paths can involve several groups. To verify the finite claims use the 64 literal energies of each single-group filling, minimize over all six-address permutations, and run breadth-first search backwards from the indicated target levels. The checker also supplies each of the three exceptional paths as an ordered list of original raw addresses. [Exact paths, printed loss scores and level distances](../experiments/check_quantitative_cold_terminal_reset.py)

## Waiting for the first change in loss

Let $`M=2(9L)^{960}`$, $d=1/(LM)$, $h=42(1+L)$, $D=53$, and $`w=\lfloor d/(4\eta)\rfloor`$. In a clean block the number $m$ of selected cell addresses will lie between $`10d/\eta`$ and $`84d/\eta`$. At each selection any specified flip of increment $`\Delta`$ has conditional probability at least $`h^{-1}\eta^{[\Delta]_+}`$. The chance of any positive increment at that selection is at most $`L\eta`$, since the address is uniform and every positive flip has this upper bound. Both claims allow the microscopic odds to depend on the entire preceding trajectory through the exterior.

Start a stage at a canonical word with loss $`e>0`$, and choose the next group change on a shortest route as above, or the 18-step final path at its eligible word. A path with $U=0$ can be followed immediately in at most six moves. For $`U\in\{1,2\}`$, allocate $w$ cell selections. Divide the first $`D\lfloor w/D\rfloor`$ into trials of length $D$. A first change in loss which goes downhill is already a success at a lower level. Otherwise seek the chosen path in the trial containing the first change. Conditional on reaching a trial with no loss change yet, first recover its canonical word by at most 35 neutral flips. Following these and the chosen path costs probability at least $`h^{-D}\eta^U`$. If the first change on this path is downhill, stop at that decrease. Otherwise a full successful path reaches the prescribed canonical end. In either case a change occurs inside this trial.

If the probability that the first change is downhill within $w$ selections is at least $1/4$, the stage already has that success probability. Otherwise the probability of no change before any trial start is at least $1/2$, because the probability of any uphill flip during $w$ selections is at most $`wL\eta\le1/4`$. The indicated trials with their first change in different trials are disjoint. Thus the chance of success within $w$ is at least $`w h^{-D}\eta^U/(4D)`$, using $`w\ge2D`$ and the fact that this expression is below $1/4$. After a downhill stop, use at most 35 further nonincreasing flips to finish at a canonical word of loss at most $e-1$. The same accounting covers the $U=0$ route with its immediate six-flip probability. Each ordinary stage succeeds with probability at least $A$, and a final stage with $U=2$ succeeds with probability at least $`A\eta`$, where
```math
                         A=\frac{d}{32D h^{D+35}} .
```
Here $`w\ge d/(8\eta)`$ at every admissible strength. After a recorded success the unused part of its window can be put toward the next stage. The fresh cell randomness after its stopping time supplies the same conditional estimates.

Start any block by forcing the projection from its arbitrary cell word, at probability at least $`h^{-35}`$. Each prescribed same-level move reduces its shortest remaining level distance by one. An accidental downhill stop skips to a strictly lower canonical level. Hence the total number of stages on any successful trajectory is at most $3+3+2+1+1+1+1+1=13$. Only the final stage can require $U=2$. The total allowance $35+13(w+35)$ fits into $`10d/\eta`$. Once $o$ is reached, its chance of surviving the remaining selections is at least $`1-84dL>1/2`$. We have obtained the uniform clean-block estimate
```math
                 \Pr(\text{end at }o)\ \ge\ \tfrac12h^{-35}A^{13}\eta
                         \ \ge\ p=L^{-27500}\eta . \qquad (2)
```
In detail $`h\le L^2`$, $`M\lt L^{1921}`$, $`d\ge L^{-1922}`$, $`32D\le L`$ and $`A\ge L^{-2099}`$. Also $`d/\eta>L^{35590}`$, which verifies the integer window and holding bounds. These inequalities use $`L\ge2^{88}`$ and the full admitted endpoint $`\eta\lt L^{-37512}`$.

## Substitution into the native restart bound

Use the stationary hostile upper switch from the all-time proof and clock blocks of $`b_k=\lfloor dk/\eta\rfloor`$ native updates. A block is unfavorable if any of its six tested upper halves is one during it, or if its cell count falls outside the interval in (2). The first event has probability at most $`6M\eta+6Md`$ by the initial and post-selection upper marginals. For sufficiently large $k$, the binomial mean is between $`40d/\eta`$ and $`42d/\eta`$ and its variance is at most its mean. Chebyshev's bound on the count costs at most $`\eta/d`$. Thus the total unfavorable probability is at most $7/L$.

Set $`N=\lceil 4\log(L)/p\rceil`$ and $`R=4\log L+1\le L`$. Conditional on the noncell randomness each favorable block admits a successful end thinned to mark probability exactly $p$ by (2). The probability of no mark among the $N$ blocks ending at a deterministic $`t\ge Nb_k`$ is at most $`14/L+(1-p)^{N/2}\le14/L+L^{-2}`$. Apply the previously proved comparison from each marked end, using the stationary upper switch with the three tested pins restored to zero. With the same $`D_2\lt L^{41}`$, $`G\lt L^{1965}`$ and superpolynomially small exit probability $`\Delta_T`$, the native error is at most
```math
       14/L+L^{-2}+R D_2\eta^2+R^2Gd\,\eta^2/p+(1+R)\Delta_T .
```
The term $`R^2Gd\,\eta^2/p`$ is below $`L^{-8045}`$ since $`R\le L`$ and $`\eta\lt L^{-37512}`$. At $`t\lt Nb_k`$ the original cubic estimate from the known coherent initializer is at most $`D_2\eta^2+GNd\,\eta^2+\Delta_T`$. This yields (1) on the entire time interval and at every originally allowed fixed penalty. [Stationary comparison and marking identity](the-cold-first-parity-at-every-prescribed-time.md#restarting-the-cubic-comparison-without-a-conditioning-loss) · [Cubic window and constants](when-the-cold-parity-first-appears-and-when-it-is-read.md)

The archive scores 57,344 literal six-site fillings and checks 645,120 six-address orders. It also replays 5,348 nonincreasing projection steps, verifies 3,305 neutral flips on full words, and prices the three final paths on all 54 of their raw updates. [Reproduction](../experiments/check_quantitative_cold_terminal_reset.py)
