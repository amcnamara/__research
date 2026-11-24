# How much prepared memory can change the detector bound?

A detector controller could record what happened during the search and use that information later. We gave it an arbitrary finite hidden register. We then asked how the initial state of that register changes the chance of discovering the perfect installation. [Detector source](detector-placement.md) · [Earlier bound with the visible state alone](detector-locality.md)

## The hidden register

Write $S$ for the installation and $a$ for the hidden state. Let $w(S)$ be the unnormalized Gibbs weight for the visible missed-pulse energy at any fixed inverse temperature $\beta\geq0$, and let $\pi(a)$ be a normalized reference law for the hidden register. Require each update to preserve the joint weights $w(S)\pi(a)$. It may move, read, or rewrite the entire hidden register in one step. It may change up to $r$ visible sites, anywhere in the installation. These are assumptions on the joint dynamics. The hidden and visible states may become correlated.

The visible part starts with the beacon and uniformly random variable signs. Write $\mu_0(S)$ for this law. Suppose the initial *joint* probability obeys $\mu(S,a)\leq D\,\mu_0(S)\pi(a)$. The factor $D$ measures how much more concentrated preparation can make a particular state than its reference probability allows. The logarithm of the least such factor is the classical max-relative entropy, with the logarithm base specifying the units. [Joint model and first-hit bound](../PhysicalPnp/DetectorPlacementEnvironment.lean) · [Datta on max-relative entropy](https://arxiv.org/abs/0803.2770)

For a unique perfect installation $z$, let $B_r(z)$ contain the other layouts within $r$ site flips of $z$. After $t$ updates,

$$
 \Pr[\text{visit }z\text{ by }t]\leq
 \frac{D\,t\,|B_r(z)|}{2^n}.
$$

The argument counts the full set of possible predecessors of the target. Above each visible predecessor are all hidden states. Their reference weights sum to one, so the hidden register’s size disappears from this sum. If it starts independently in its reference distribution, $D=1$ works for **any** finite size. For a uniform reference on $b$ binary cells, arbitrary preparation, even conditional on the visible signs, gives $D\leq 2^b$. Preparing a particular clean word attains that concentration factor. [Cancellation and arbitrary hidden transitions](../PhysicalPnp/DetectorPlacementEnvironment.lean) · [Normalized preparations and finite resource bounds](../PhysicalPnp/DetectorPlacementWorkspace.lean)

## A numerical threshold

Give a unique-solution input 100 variables. The detector has 202 physical sites. An update can change any two visible sites, as well as any hidden sites. There are $202+\binom{202}{2}=20{,}503$ other visible layouts capable of reaching the target in one update. With a million updates and a desired success probability of at least one half, a controller with a uniform reference over $b$ bits must satisfy

$$
 2^b \cdot 1{,}000{,}000 \cdot 20{,}503 \geq 2^{99}.
$$

The smallest integer $b$ meeting this necessary condition is **65**. At most 64 hidden bits make the desired performance impossible under the stated conditions. Whether a particular controller with 65 bits can reach the target depends on its dynamics. [Checked 100-variable bound](../PhysicalPnp/DetectorPlacementWorkspace.lean)

There is an asymptotic comparison on the actual raw files. Fix a polynomial clock in file length $L$, a visible radius $r$, and a constant required success probability. For this family with $n$ decoded variables the hidden controller needs at least $n-O(\log L)$ bits under the uniform-reference assumption. With at most half as many hidden bits as variables, success falls below every prescribed positive tolerance for sufficiently long files. The bounds are uniform over finite temperatures, admissible joint schedules and conditional hidden preparations, including correlations with the visible signs. On those very inputs the public reader produces the witness within $10^9(L+1)^7$ indexed operations. [Explicit bit deficit and raw witness comparison](../PhysicalPnp/DetectorPlacementEnvironmentRaw.lean)

## What an area bound adds

Suppose that a physical region storing the controller’s $H$ distinguishable states satisfies $\ln H\leq A/(4\ell_P^2)$. With a uniform hidden reference, an achieved probability $p>0$ requires

$$
 A\geq 4\ell_P^2\big[n\ln 2+\ln p-\ln(t\,|B_r(z)|)\big].
$$

This is a conditional area requirement for the hidden controller in this experiment. Its applicability to a physical region depends on the conditions of the entropy bound. The visible sensors and the source have their own storage costs. For a polynomial time budget and fixed update radius the required number of prepared bits can grow nearly linearly with the input’s variable count. Linear memory fits within polynomial computation. The remaining complexity question is whether a uniform algorithm can use its available resources to discover the unknown layout on every source. [Conditional area theorem](../PhysicalPnp/DetectorPlacementWorkspace.lean) · [Physical area assumptions and ordinary machine simulation](area-simulation.md) · [Bousso’s review of holographic bounds](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.74.825)

## What clean memory can actually do

There is a constructive control when the target signs are supplied. At inverse temperature zero, a reversible controller with $n$ initially zero hidden bits can install the supplied signs from *every* random starting sign word. For each variable it writes the target sign into the corresponding hidden cell by XOR and then exchanges that cell with the visible sign. The final step replaces the beacon with the anchor. The original random sign word is now in the hidden register. There are exactly $2n+1$ reversible stages, each changing at most two visible sites. The gates extend by the identity outside this chart to the full layout-and-register space. Their actual transition kernels preserve the budgeted uniform equilibrium law at zero inverse temperature. Starting from thermal visible signs and clean hidden bits, the verified probability of visiting the target is one. The computation uses the target signs as program data. Finding those signs for an arbitrary input is the SAT step. [Reversible control and normalized joint schedule](../PhysicalPnp/DetectorPlacementReversible.lean) · [Executable checks](../scripts/CheckDetectorPlacement.lean) · [Bennett on logical reversibility](https://www.cs.princeton.edu/courses/archive/fall06/cos576/papers/bennett73.html)
