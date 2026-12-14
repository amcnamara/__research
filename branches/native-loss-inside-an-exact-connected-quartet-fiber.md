# Native loss among exact solutions of the same measured quartets

November 30, 2026. On the funded two-core connected packet, two exteriors that differ at one named site satisfy the same 48 measured quartets exactly. After optimizing every pivot and filling every private gadget, their native losses are 136 and 116 at a strict cutoff of 135. Both values hold in both exterior orientations and on both original numbered printers. This rules out certifying passage on this partial-period fixture by the optimal marked value alone. The full-period and typical growing-instance theorems have different hypotheses. [Connected fixture](../experiments/connected_five_clause_folded_sat_fixture.py) · [Independent replay](../experiments/check_native_loss_on_one_exact_connected_quartet_fiber.py)

## An exact certificate from the observed cyclic addresses

Consider one 15+15 frame of disjoint literal pairs and a second frame with all its exterior signs reversed. The two pivots are chosen independently to minimize ordinary clause loss. Pool the measured addresses of both frames in a bipartite graph on the 15 left and 15 right positions. Include unobserved positions as isolated vertices. Let component $i$ have $`l_i`$ left and $`r_i`$ right vertices. Under zero measured error the largest possible **sum** of the optimized losses of the two frames is
```math
  \max_{S\subseteq\mathrm{components}}\min\left(\sum_{i\in S}l_i,\sum_{i\notin S}r_i\right).
```

Indeed, label each position by whether its two signed literals agree. A satisfied address requires opposite labels on its two endpoints. Thus on a component either its left positions agree and its right positions are opposed, or the reverse holds. After choosing these alternatives, write $a,b$ for the numbers of agreeing pairs on the two banks. Only agreeing pairs can both be false. Each such pair is false in exactly one of the two frames. If $`a_0,b_0`$ are false in the first frame, the combined optimal loss is $`\min(a_0,b_0)+\min(a-a_0,b-b_0)\le\min(a,b)`$. Set every agreeing pair false in the first frame to attain the bound. This realizes a single common assignment because the 60 underlying names are distinct. The component orientations can be priced by a table of at most 256 pairs of counts. A connected graph covering all positions certifies zero native loss even short of a full cycle through the 225 addresses. Across different frames that share names, summing the local bounds gives an upper bound. Simultaneous attainment would require checking those shared names.

## A one-site change across the actual cutoff

The two-core seed-7411 control uses selected folded rows of a connected degree-five source, heavy multiplicity three, four copies and one clone per copied name. The checker reads the shuffle-2607 numbered clauses back on each printer, reconstructs the pivot signs and banks, and forms the 48 signed equations in the published cyclic order. They have rank 40 on 135 exterior variables and mention only 83. Gaussian elimination with a fixed free-coordinate word gives zero marked loss. Site 129 occurs in the ordinary clauses and in none of these equations. Changing it leaves the entire measured record unchanged.

| Exterior | Failed quartets | Bare loss, orientation 0 / 1 | Decorated loss, orientation 0 / 1 |
|---|---:|---:|---:|
| Initial exact solution | 0 | 136 / 136 | 136 / 136 |
| Flip site 129 | 0 | 116 / 116 | 116 / 116 |

Each score evaluates the entire returned assignment on all 27,360 bare or 36,000 decorated clauses. The common cutoff is calculated on the 1,440 original ternaries. The five-row gadget optimum equals original loss at each fixed exterior and optimal pivots. The graph formula also matched independent enumeration of 16,848 pair configurations over all 80 two-by-two and two-by-three address graphs. The example audits which data certify a word. Inspected supports and chosen multiplicities do not determine how often such an incomplete period occurs on the full connected reduction. [Literal loss identity](sat-loss-at-five-row-private-junctions.md) · [Funded input and verifier protocol](../FRONTIER.md#november-30-0045-utc--final-funded-tests)
