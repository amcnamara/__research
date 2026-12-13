# An extra Pfaffian term on two measured four-element SAT products

Working record for family 001. December 13 UTC. [Reproducible two-site check](../experiments/check_four_element_planes_of_a_measured_sat_pair.py)

## Isolation survives

In each block take two elements \(x,y\) of \(\mathbb F_4\). Its two output bits are those of \(xy\), perturbed by arbitrary binary affine forms of all blocks. Add one binary affine observation. The [unmeasured Schur witness](quadratic-pair-dichotomy.md) is granted. [Binary line products](isolating-a-measured-word-in-coupled-binary-sat-pairs.md) suggest measuring the parities of solutions in products of affine field lines.

There are five directions and four translates per direction. On each such plane the product is binary affine since the only apparent nonlinearity in a slope parameter \(t\) is a multiple of \(t^2\). Write \(g\) for the contribution of a chosen block to the entire output, and \(d(z)=g(w+z)+g(w)\) at an arbitrary local word \(w\). For each of the five directions evaluate \(d\) on a binary basis to get columns \(A,B\). Then
\[
               \sum_{\text{directions}} A\wedge B=e_i\wedge e_j
\]
for the two product rows \(i,j\). Indeed the minor in positions \(p,q\) of one plane is the sum of \(d_p(z)d_q(z)\) on its three nonzero points, by additivity there. The directions partition all nonzero points. Over four bits the sum detects the top square-free coefficient, unchanged by adding linear terms to either quadratic. Only the two local product rows can contribute. The two-bit product is \(11\) on exactly three local inputs because its value is nonzero. That gives odd parity as required.

Multiply the identities over sites through a global solution. The base determinant has odd sum, so some product of translated planes has a unique base solution meeting the observation. This proves the formal one-choice-per-site parity polynomial detects feasibility. A translated plane avoiding zero cannot be written as a binary sum of origin-plane indicators. The latter are constant on the three nonzero points of any direction, whereas a translate meets each nonparallel direction once.

## The proposed aggregation fails

[Ishikawa and Wakayama, Theorem 3.2, equations (18)–(19)](https://arxiv.org/pdf/math/0312358#page=10) express a Pfaffian as a minor sum. Its first equality is polynomial over the integers, by taking indeterminate skew entries initially over the rationals and clearing the identity there. It therefore specializes to alternating matrices in characteristic two, including singular choices. Put a skew pair with weight \(t\) on the columns of each plane. The minor sum takes both columns together. It does **not** require exactly one plane from each site.

For two sites use \(z^2=z+1\), basis \(1,z\), and the system
\[
                  xy=0,\qquad x+uv=1,\qquad [u]_0=h.
\]
At the first site give weight one to the two origin slopes \(y=x,zx\). At the second give weight one to \(v=u\). All other weights vanish. Pack the two products in low-to-high order and put the observed bit last. With parameters \(1,z\), the three ordered column pairs are \(A=(5,11), B=(6,9), C=(20,12)\). The right side is \(r=4+16h\). As in the binary case the parity for each choice is the determinant with final column \(31\mathbin{\mathrm{xor}}r\) plus the repeated-column terms. Augment the five rows by a sixth and pair this constant column with the last unit vector so the Pfaffian must use it.

At \(h=0\) the exact census is

| Planes | Solutions on parameters | Determinant | Nonzero repeated-column minors |
|---|---:|---:|---:|
| \(A,C\) | 0 | 1 | 5 |
| \(B,C\) | 0 | 0 | 4 |
| \(A,B\) | 1 | 1 | 0 |

Thus even computing every legal correction exactly and using the unrestricted Pfaffian only for the determinant gives one instead of zero. Setting the second site's coefficient to zero preserves that spurious term. At \(h=1\) the two legal boxes each have one root, the invalid choice gives zero, and both sums give zero. There is no offset uncertainty on these origin planes.

The [checker](../experiments/check_four_element_planes_of_a_measured_sat_pair.py) verifies the identity on both sites at all 16 translates, all 800 plane products and signs against direct enumeration, and the six-row Pfaffian by the [earlier field recursion](../experiments/terminal_pfaffian_minors.py). On 50 signed triples the [older width-two method](linear-coupling-between-recovered-quadratic-sat-factors.md) returns and verifies 25 original words. Eleven have \(h=0\), fourteen have \(h=1\). The two chosen boxes overlap in just one accepted word at \(h=1\). Both global signs are feasible. The failure concerns evaluation at the specified weights, so it retires the unrestricted specialization. It gives no lower bound for finding a measured word by another method. A replacement must suppress same-site selections while retaining enough weight choices to detect every nonzero legal polynomial.
