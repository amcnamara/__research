# Quadratic guard products for the complete native gap

Every unsatisfiable ordinary source has a two-premise semantic refutation of either full five-row print with \(O(s)\) lines whose product factors have Boolean degree at most two over \(\mathbb F_2\). Its total displayed circuit size is \(O(s^2)\). On the growing single-corner gap the same printers require exponentially many distinct products when all factors are affine. Thus the least constant bottom degree allowing polynomial-size **semantic** sum-of-products refutations on these native negatives is exactly two, using the external rank theorem for the lower bound. [Semantic affine lower bound](separated-raw-and-private-polynomials-on-the-five-row-gap.md) · [Fixed-degree syntactic resolution lower bound](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## Which actual input equations suffice

Use polynomial equations \(f=0\), with each clause supplying its Boolean falsity polynomial. At one literal port let \(l\) denote its signed Boolean truth, and \(a,b\) the incoming and outgoing physical path bits. The first two literal guards are \((a,\neg b,l)\) and \((\neg a,b,l)\), in disjunctive clause notation. Their falsity polynomials sum in characteristic two to

\[
            (1+l)\big((1+a)b+a(1+b)\big)=(1+l)(a+b).
\]

This is the obligation that an inactive literal cannot change the physical path bit. For the shared anchor \(A\) and end \(E\), summing the four closing row failures over the two polarities of the actual pad gives \((1+A)(1+E)+AE=1+A+E\). All these additions follow from the printed equations by two-premise linear combinations. The possible extra rows of the decorated printer have no role in the derivation. No variables are pinned or eliminated. Let \(q_1,\ldots,q_{4s}\) be the three port obligations and the closing obligation for every source clause. [Exact printed order](../experiments/check_sat_loss_at_five_row_junctions.py)

If one source clause is false, its three guards force a constant path while its closure requires different endpoints. Conversely, whenever every clause passes, use a path which changes at one true literal in every block. Thus there is an assignment making every \(q_i\) zero precisely when the source is satisfiable. More quantitatively, for fixed raw word and fixed anchor, a block with \(h>0\) true literals has \(2^{h-1}\) possible paths, one for each odd subset of those \(h\) transition sites. A block with \(h=0\) has none. The other seven bare or ten decorated private bits per block are free in this system of quadratic obligations. These counts concern the derived quadratics. Each satisfying source also has a completion satisfying all printed clauses by the original full-printer section. [True physical section](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## The semantic proof and its verification cost

Set \(P_0=0\) and represent

\[
             P_j=1+\prod_{i=1}^j(1+q_i).
\]

From \(P_{j-1}=0\) and \(q_j=0\) infer \(P_j=0\). This is a sound two-premise inference on every Boolean assignment, since both hypotheses state that their respective obligations pass. The initial clauses and the intermediate sums of their failures are sums of products of affine factors. Each \(P_j\) is the sum of a constant and one top product of quadratics. The inferences require \(O(s)\) lines and distinct top products. Writing each prefix afresh uses \(O(s^2)\) gates and wires. For an unsatisfiable source the final product is identically zero, so \(P_{4s}=1\) in the Boolean quotient. One final semantic inference yields \(1=0\).

The entire candidate sequence can be printed in polynomial time on every input. Its last inference is valid exactly on an unsatisfiable source. Checking whether this particular single product of sparse quadratic factors is identically zero is coNP-complete. The construction reduces ordinary proper 3-UNSAT, and a nonzero evaluation is a polynomially checkable witness for the complementary event. The polynomial number of semantic lines therefore coexists with the exponential bound for the syntactic system on these very same native inputs. On an arbitrary width-three raw CNF the same prefix proof works with the individual cubic clause failures. [Semantic system and generic width-three upper bound, Section 6.3](https://eccc.weizmann.ac.il/report/2026/316/)

Equivalently one may scan the quadratics with a binary search DAG whose passing state is the common zero set of all obligations seen so far. On the first failed guard, the incoming and outgoing values specify which directed clause failed. On a failed closure the endpoint and pad specify the failed printed row. These completions require only a constant number of further bit queries at each exit. The final all-passing state is empty precisely for a negative input. Charging a polynomial-time proof of this last emptiness would impose an additional obligation on this semantic model.

## Reproduction

    python3 -B experiments/check_quadratic_guard_products_in_five_row_refutations.py

The checker reads both actual numbered prints and reconstructs 384 quadratic or closing identities across all signs and port orders. It checks 7,680 printed premises, 48,128 two-premise prefix steps and 320 exact joint extension fibers on positive and negative inputs. Exhaustive enumeration of 147,456 assignments to the complete one-block name lists recovers all 32 conditional extension counts, including the free helper multiplicities. [Checker and certificate compiler](../experiments/check_quadratic_guard_products_in_five_row_refutations.py)
