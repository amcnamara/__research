# Three frustrated defect locations on cold Euler orders

An arbitrary signing of the thirteen-row private links admits exact native sampling and deterministic relative counting when different frustrated triangles have circular mark distance at least eleven. Every six-regular Euler order admits at least \(n/63\) such triangles. All three minimum-loss geometric patterns on each of them can occur simultaneously at the native optimum. A separate local test permits every triangle to be frustrated when its incident private states have a common preferred value. The constructions use the original activity \(t=2^{-256}\). [Expander order, exact native transfers and consistent-triangle sampler](affordable-cuts-on-an-expander-order-of-cold-triangles.md)

## Literal weights and promises

On a frustrated triangle replace the one directed corner on each edge by complementary-pad pairs charging both \(00\) and \(11\). Each edge uses four proper ternary rows and retains its single free pad. The all-equal geometric record has weight \(t^3\). Each of the three two-disagreement records has weight \(t\). Consistent triangles retain weights \((1,t,t,t)\). There are \(m=45n+6f\) clauses and \(11n+1\) original variables when \(f\) of the \(n\) triangles are frustrated. The four records on different triangles lift independently to the articulation core, with a common multiplicity \(2^{3n+1}\).

At a printed private position \(i\), the matrix at marked difference \(b\) is
\[
 K_i^b(h,h')=t^{(1+b)([h\ne a_i]+[h'\ne c_i])}\,H(h,h'),
 \qquad H=\begin{pmatrix}1+t&2\\2&2\end{pmatrix}.
\]
This sums its original helper. Both matrices have cross odds \((1+t)/2\), and \(K_i^1\le K_i^0\) entrywise. The algorithm tests those inequalities on the actual matrices, allowing cross odds anywhere in \([1/2,2]\). At fixed records the complete private mass is the trace of the ordered product. At a fixed private word the four contributions of a frustrated triangle are its all-zero weight and three terms with two entrywise ratios \(K_i^1/K_i^0\). Relative to the all-zero weight these terms have coefficient \(t^{-2}\). Retaining all four accounts for the complete thermal law.

Let \(c\) count disagreeing private preferences at the shared sites, including the seam. At fixed marked bits \(b\) the private minimum is exactly
\[
 c+\sum_{i:\ c_{i-1}\ne a_i} b_{i-1}b_i .
\]
At a conflict the two options cost \(1+b_{i-1}\) or \(1+b_i\), and every final helper can be one. Choose all consistent records zero and any one of the three minimizing records at each frustrated triangle. On a loopless Euler order a triangle has no consecutive visits to itself. If marks of different frustrated triangles are nonadjacent, the chosen ones are all isolated. The full native minimum is then \(c+f\), attained by all \(3^f\) choices. Alternating types \((0,1),(1,0)\) have \(c=0\). When \(f=0\) this is YES. When \(f>0\) it is unsatisfiable with minimum below \(m/16\), outside the two promised classes. Two equal type runs have \(c=3n-2\), giving a genuine gap-NO for every even \(n\ge12\), including the mixed frustrated cases.

Greedily taking one name removes from consideration all names within ten circular positions of any of its three marks. This deletes at most 63 names per choice and gives the stated packing on every order. On the earlier spectrally certified Euler family one may keep exactly \(\lceil n/64\rceil\) choices. The old all-deletions proof still has linear width because the surviving balanced crossing count is at least \((11n-54f)/1248\) with the new clause budget. [Native printer and all-cut argument](affordable-cuts-on-an-expander-order-of-cold-triangles.md#what-remains-after-every-affordable-deletion)

## How far a different triangle can change a conditional

Write \(d(j,k)\) for the circular distance between the closest positions of two different triangles. Let \(P_j(\cdot\mid x)\) be the four-way conditional law of record \(j\) with all other records fixed. Changing just \(k\) changes this law in total variation by at most
\[
 \min\{1,8\,5^{1-d(j,k)}\}.
 \tag{1}
\]
For a consistent output triangle \(j\), the bound can also be capped by \(3t\). Its all-zero probability is at least \(1-3t\) under every exterior since inserting a one can only decrease each private entry.

Here is a direct bridge proof of (1). A positive two-state matrix \(M\) acts on an input log-odds by a fractional linear map in the odds. Differentiating its log and maximizing over positive input odds gives the absolute derivative bound
\[
 \tau(M)=\frac{|\sqrt{M_{00}M_{11}}-\sqrt{M_{01}M_{10}}|}
 {\sqrt{M_{00}M_{11}}+\sqrt{M_{01}M_{10}}}.
\]
The maximum is attained, so composition and the chain rule give \(\tau(M_1\cdots M_l)\le\prod\tau(M_i)\). The original odds bound gives each \(\tau<1/5\). A bridge of \(l\ge1\) other positions therefore has absolute log cross odds at most \(4\operatorname{atanh}(5^{-l})\le5\cdot5^{-l}\).

For \(d\ge2\), retain the state endpoints of the three marks of \(j\) and of the three marks of \(k\). Sum every intervening run into its actual bridge matrix. At most six bridges connect the two groups, all of length at least \(d-1\). Fixing different words on the \(k\) endpoints changes the unnormalized log density on the \(j\) endpoints and its candidate record by an oscillation at most the sum of the six absolute log cross odds. Same-group bridges remain in the corresponding endpoint factors. A density change with log oscillation \(L\) has total variation at most \(\tanh(L/4)\le L/4\), by grouping the region of density increase against its complement and maximizing the two-point bound. Mixtures over the \(k\) endpoints inherit this diameter even when the probabilities of those endpoints change. This gives (1). Distance one uses the unit bound. The proof permits pins on arbitrary other triangle records.

## An exact heat bath with random read radii

At distance exactly \(s\ge1\) from a fixed triangle there are at most six different triangle names, one per side of each mark. Replacing all unpinned exterior records beyond radius \(r\) by zero therefore changes the central conditional by total variation at most \(b_r=60\,5^{-r}\), by telescoping (1). Compute that approximate four-atom law \(p_r\) by three bridge products and four traces. At the last radius it is exact and set \(b_r=0\).

Choose a radius \(R\) independently of the exterior. Before the last radius use
\[
 \Pr(R>r)=\min(1,480\,5^{-r}),
\]
also taking the minimum with \(3t\) at a consistent site. At the last radius the tail is zero. Write \(\alpha_r=\Pr(R\le r)\). Starting with zero allocated mass, grow a four-entry subprobability vector to total \(\alpha_r\) at level \(r\). Each coordinate has a guaranteed floor of \(\max(0,p_r(a)-b_r)\). Keep any higher earlier allocation. At a consistent site the zero coordinate also has a certified floor \(1-3t\). Allocate in a fixed atom order. The available total reaches \(\alpha_r\), since the four lower bounds from \(p_r\) sum to at least \(1-4b_r\). Every allocation is a lower bound for the true conditional with any completion of the current exterior. At the final level the allocated vector equals that conditional. Conditional on \(R=r\), use the normalized increments of this allocation, reading just the sites at distances at most \(r\). This is an exact four-way random update. Its map probabilities are rational.

Give a frustrated site weight one and a consistent site weight \(1/128\). At a frustrated root there are at most 48 parents at distances up to eight, and all parents within distance ten are consistent. The total expected number at distances above eight is bounded by \(6\cdot480\,5^{-8}/(1-1/5)\). The expected number of frustrated parents is at most \(6\cdot480\,5^{-10}/(1-1/5)\) by the eleven-site separation. Charging ordinary parents their smaller weight gives total expected parent weight below half the root weight. At a consistent root the total expected number of all parents is at most
\[
 96(3t)+6\cdot480\,5^{-16}/(1-1/5)<1/256 ,
\]
which also gives the half-weight bound. Pins terminate queries.

Use a cyclic heat-bath schedule extending into the past and share every site-time between all its descendants. The weighted path count at depth \(s\) shrinks by at least \(2^{-s}\), so all \(n\) final records require a history of expected polynomial size. Coupling every earlier word on this history gives the exact equilibrium record law. The same maps give worst-start total variation at most \(128n2^{-s}\) after \(s\) complete sweeps, since reaching earlier than those sweeps requires at least \(s\) generations. Draw the free core orientation and pads at the sampled records, then draw the entire ordered private chain and helpers by the exact native conditional. This yields full native moment one on either promised family satisfying the input tests. [Sampler and exact radii](../experiments/separated_frustrated_triangle_records.py)

## Deterministic relative normalization with growing read sets

Truncate a single root history by its total cost \(L=\sum(1+R)\) over distinct explored site-times. Its unfinished probability decays exponentially in \(L\), uniformly in size and pins. To see this, scale consistent and frustrated weights to 1 and 128. During backward exploration let \(Y\) be the change in the weight of pending nodes. The expected change, conditional on previous discoveries, is at most minus half the processed weight. Repeated or pinned parents decrease it further. Also \(|Y|\le128+768R\), and the uniform exponential radius tail gives \(\mathbb E(1+R)<10\). Hence \(X=Y+(1+R)/64\) has uniformly negative expectation and a uniformly bounded exponential moment in a neighborhood of zero. Taylor's inequality gives a fixed \(\theta>0\) with \(\mathbb E(e^{\theta X}\mid\text{past})\le1\). Stopping the nonnegative exponential supermartingale on first crossing the history budget gives unfinished probability at most \(\exp(128\theta-\theta L/64)\). The same bound follows by truncating the stopping time first and applying Fatou's lemma.

Enumerate all completed histories within the cap and integrate their four-way outcomes in chronological order. Sharing predecessors preserves their correlations. A sequence of radii with total cost at most \(L\) has at most \(2^{O(L)}\) possibilities by integer compositions, and each completed history has at most \(4^L\) record evaluations per chronological enumeration. Larger next radii may be discarded together. This gives deterministic additive lower probabilities with their missing total as an upper error certificate. Doubling the cap until the total error is \(O(\epsilon/n)\) costs polynomial time in \(n,1/\epsilon\).

For each still free triangle pick the largest lower probability, refining until the missing total is at most \(\epsilon/(2n)\) times that lower probability. Fix the chosen record and multiply its probability endpoints. The product has relative width at most \((1+\epsilon/(2n))^n\le1+\epsilon\) for \(0<\epsilon\le1\). Divide the exact unnormalized native mass of the final record vector by those endpoints in reverse order. The result encloses the full original partition, including any supplied initial record pins. Scoring a supplied complete native word uses its literal weight \(t^{\rm loss}\) and this normalizer. The bounded-parent counting method is independently available for the earlier private-state chain. [Earlier private-state normalization proof and implementation](deterministic-counting-from-subcritical-update-histories.md)

## An unrestricted density with compatible private preferences

When a private site's two preferred values agree, fixing all geometric differences and all other private states gives wrong-state odds at most \(4t^2\). The two endpoint penalties each cost at least one and each summed helper ratio is at most two. The bound survives summing the geometric records. A fixed preferred update then suffices outside a band of length at most \(4t^2\), even when all incident triangles are frustrated. Within the band the collapsed conditional reads at most ten other private bits. The literal implementation computes the exact minimum and maximum conditional over the two adjacent difference bits and the two immediate state neighbors. It accepts any result giving expected parents below \(3/4\). A compatible site costs at most \(40t^2\). A site touching only consistent triangles keeps the earlier two-neighbor test. This gives exact sampling for arbitrary frustrated density when every site touching such a triangle passes its local test, including the fully frustrated alternating-type family. With all private preferences compatible the minimum is \(f\), so that fully frustrated family is outside the native gap promise. The exact geometric sampler above also covers the separated instances with only two compatible sites and true NO minima. [Complete private-state update and native lift](../experiments/thermal_triangle_states_on_euler_orders.py)

At positive activity, a proposal restricting every frustrated record to its three ground patterns misses positive mass. Uniformly over all other records the probability of its fourth, all-equal pattern is at least \(t^2/(3+t^2)\), since the two-one private matrix products have entrywise smaller weights. Consequently the target probability that all \(f\) records avoid that fourth pattern is at most \((1-t^2/(3+t^2))^f\). This accounts for the fourth pattern even on layouts with \(3^f\) minimizing assignments. [Native word, bridge, radii and partition checks](../experiments/check_separated_frustrated_triangle_records.py)
