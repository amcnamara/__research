# Stopping a quantum score before the verifier

A [score on a public chain](one-address-phase-on-a-public-witness-register.md) may use the formula at any depth. How much of its gap could come from a reversible call that checks a complete assignment? There is a test even for a dense detector with many address-dependent layers.

## Comparison on the same formula

Fix a satisfiable formula and a genuine target. Let $a$ be uniform on the auxiliary addresses, $I$ the indicator of an active address for this target, $`\omega=\mathbb E I`$ strictly between zero and one, and define the **signed** gap of an acceptance probability $s(a)$ by

```math
 \Delta(s)=\mathbb E[(I/\omega-1)s].
```

Suppose the circuit has $t$ designated verification gates. Each is the identity outside the subspace of valid witnesses in its query register. Controlled phase and answer-bit queries qualify. The construction can retain the formula, use every clause elsewhere, query the address, entangle ancillary registers, and use a different query register at each gate. Charge the preparation as well. Purify measurements and pad to a fixed clock, controlling inactive gates.

In a second circuit replace all designated gates by identities, retaining every other operation. Call its score $s_0$. Run this circuit at an **ordinary uniform** address, stopping immediately before a uniformly chosen designated gate. Measure its query register and check the assignment against the formula. Let $P$ be the probability of a valid word. For $`t\ge1`$,

```math
 P\ \ge\ \frac{\omega}{4t^2(1-\omega)}
          \big(\Delta(s)-\Delta(s_0)\big)^2 .
```

For each address write $p_j$ for witness mass just before gate $j$ in the circuit with the identity substitutions. Telescope from a circuit with all gates retained to one with successively longer identity prefixes. The two states at the changed gate coincide before that gate and differ by at most $`2\sqrt{p_j}`$ in Euclidean norm afterwards. The common suffix preserves this bound. For unit vectors a change in event probability is at most their trace distance, bounded by their Euclidean distance. Thus $`|s-s_0|^2\le4t\sum_j p_j`$. The mean of the right side is $4t^2P$. Cauchy–Schwarz against $`I/\omega-1`$, of mean square $`(1-\omega)/\omega`$, gives the result. The hybrids are the [standard quantum search comparison](https://arxiv.org/abs/quant-ph/9701001) also used in the [old pulse argument](https://github.com/amcnamara/__research/blob/6c3ed0f04041872febae2b20dc2c00b5c89150d9/PhysicalPnp/QuantumSearchPulse.lean). Here the weighting converts a change in **conditional** signal into an **unconditional** verified hit.

Suppose $`|\Delta(s)|\ge g`$. Either the identity circuit retains absolute gap at least $g/2$, or the stopped measurement succeeds with probability at least $`\omega g^2/(16t^2)`$. The algorithm does not need to distinguish these cases. If the [random matrix criterion](one-address-phase-on-a-public-witness-register.md#using-measured-scores-without-enumerating-addresses) holds at **half the gap** on the same field, run both procedures and verify the words. For a strict fair-bit clock, draw the index with the next power of two and count unused indices as failures, losing a factor of at most two. The stopped test itself has no field-size requirement beyond the mass bound. On NO, neither procedure can output a valid word.

## What changes the research question

* A phase that marks only a global witness can be removed in this sense. The remaining circuit can still be arbitrarily difficult. If the verifier implementation is the only access to the formula, the comparison with ordinary search is especially important.
* For a sweep using the **pattern of failed clauses**, removing a single gate can change the state on almost all invalid words. The same norm bound then buys a word where that gate acts, which can be useless. This is a reason to test partial information before the final check. It provides no score guarantee.
* A controlled gate that reads a stored answer needs its preparation included. Gates returning assignment-dependent garbage on invalid words cannot simply be replaced by identity in this argument. The conclusion places no restriction on direct formula algorithms.

## Exact small check

Run [the comparison](../experiments/interrupt_public_score_before_verification.py) with Python 3.11 or later. It uses the [two-mode, two-slot law](../experiments/check_single_phase_chain_readout.py), a uniform four-label register, two address phases at the same address, one through four intervening verifier-sign and Walsh layers, and projection back onto the uniform state. Enumerating the 16 possible verifier truth tables tests the inequality for each actual target. The empty table gives 12 controls. All 384 target comparisons pass.

| Field size | Largest increase in absolute gap | Ordinary stopped success at that comparison |
|---:|---:|---:|
| 4 | 0.421086238 | 0.588867188 |
| 64 | 0.099284970 | 0.726039305 |
| 1,024 | 0.079423708 | 0.733865562 |

Each maximum used three layers and three accepting words out of four. Direct uniform guessing succeeds with probability $3/4$ there. These controls check the accounting. They demonstrate no speedup. The argument is on paper with exact rational finite tests, separate from the numerical Lean certificate for one phase.
