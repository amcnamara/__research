# How much boundary does a running tape need?

A uniform tape computation can obey a horizon-shaped storage budget on **every finite region** of a cubic lattice. The result applies equally to deterministic computation and to verification with a supplied witness. The amount of information per face has a sharp threshold for this particular encoding. [Construction and class equivalences](../PhysicalPnp/AreaSimulation.lean)

## Count the possible observations

Let each site on the $x$-axis carry one of $q$ symbols. Every site off the axis has the same permanently fixed state. Draw any finite region $R$, allowing holes and disconnected pieces. If it contains $k$ axis sites, exactly $q^k$ joint records can be observed in it. All $k$ symbols can vary independently, and any assignment to them extends to a whole tape. This counts arbitrary tape rows. The set reachable by a particular program at a particular time can be smaller. [Exact restriction count](../PhysicalPnp/AreaSimulation.lean)

Each of the $k$ axis sites pays for four distinct boundary faces. From the site, look in each of the two transverse directions and their opposites. The last region cell along that ray has an exposed outward face, even if the ray passes through gaps. Its $x$ coordinate identifies the originating axis site. Its outward normal identifies the ray. Thus the $B$ exposed faces satisfy $B\ge 4k$. A straight rod of $k\ge1$ consecutive sites has exactly $4k+2$ faces, including its two end caps. [Ray injection and rod count](../PhysicalPnp/AreaSimulation.lean)

Give each face physical area $a$, and let $\ell_P^2>0$ denote the Planck area in the same units. The largest entropy of a uniform distribution over the distinguishable records, in units of $k_B$, is $\ln(q^k)$. The following equivalence is exact for this lattice family.

$$
\left[\forall R,\quad \ln(q^{k(R)})\leq \frac{B(R)\,a}{4\ell_P^2}\right]
\quad\Longleftrightarrow\quad
a\geq \ell_P^2\ln q .
$$

Four boundary faces per mutable site give sufficiency. Arbitrarily long rods make the fixed contribution of their two end caps negligible and give necessity. [Sharp calibration](../PhysicalPnp/AreaSimulation.lean)

## Execute the same computation

Every cubic site uses the same finite update rule. It examines its center and two $x$ neighbors. Three present values undergo the original tape-line update. An absent value produces the fixed state. Starting with a tape row on the axis, one three-dimensional tick is exactly one tick of the original line. Projection recovers the entire row at every time. The local loader, observer, witness length and polynomial deadline carry over unchanged from the one-dimensional device. [Forward and reverse projections](../PhysicalPnp/AreaSimulation.lean) · [Tape–line comparison](../PhysicalPnp/ConeLoaderComparison.lean)

The face area is fixed once per finite device, independently of input length, witness, region and time. The family has room for arbitrarily long wires with a fixed geometry and repeatable blank background. Within this model the deterministic languages are exactly P, and the languages decided by existence of a bounded certificate are exactly NP. Thus imposing this static entropy inequality is compatible with either answer about equality. A restriction on an entire time history, a fixed total universe, energy or physical preparation would be an additional assumption. [Area-restricted language classes](../PhysicalPnp/AreaSimulation.lean)

The factor $1/4$ comes from semiclassical black-hole horizon thermodynamics. Bousso’s covariant conjecture concerns entropy on null light-sheets, and a quantum proof with weak gravitational backreaction treats free fields. Here the area refers to exposed squares of a spatial lattice and the entropy counts distinguishable information in an allowed record. Applying the same numerical inequality to this model is a mathematical experiment with a proposed resource constraint. [Bekenstein on black-hole entropy](https://doi.org/10.1103/PhysRevD.7.2333) · [Hawking on horizon thermodynamics](https://doi.org/10.1007/BF02345020) · [Bousso’s covariant conjecture](https://arxiv.org/abs/hep-th/9905177) · [Quantum light-sheet bound](https://arxiv.org/abs/1404.5635)

## A four-track planar thermometer meets the same type of cap

For a finite three-dimensional region, project its sites onto the xy plane. Every occupied column contributes a distinct top and bottom boundary face. If there are J columns, there are at least 2J exposed faces. With mutable state confined to the plane and q possible states per physical square, all joint records in the region come from at most $q^J$ possibilities. Giving each face area at least $2\ell_P^2\ln q$ suffices for the prescribed area cap on every region. This sufficiency statement counts even arbitrary assignments of the planar memory. [Projection and capacity proof](../PhysicalPnp/PlanarCapacity.lean)

The rectangular spin network has at most four independent Boolean tracks in each square. Its actual state maps injectively to xy positions and four fixed binary slots, and a state can be recovered by reading those slots. Hence the same face area $2\ell_P^2\ln16$ works for records on every grid size and every finite region of the surrounding three-dimensional lattice. The local interaction settings are supplied by the input description. The theorem here counts spin records for those fixed settings. A finite extra configuration alphabet of local control states can be included by using its combined cardinality for q in the general inequality. The rule is a postulated bound on distinguishable spatial records. [Faithful placement and entropy inequality](../PhysicalPnp/PlanarRecords.lean) · [Square-grid tracks and their updates](planar-spin-grid.md)
