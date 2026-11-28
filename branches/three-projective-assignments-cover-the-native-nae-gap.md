# Three projective assignments cover every local pattern of a gap-hard NAE source

There is a linear-size reduction from bounded-occurrence gap NAE to a signed NAE instance supplied with **three** full-support \(\mathbb F_9\) codewords. In each assignment, the three native site vectors in every clause have distinct projective directions over \(\mathbb F_3\); the signed clause sum is nonzero, and precisely one linear projection is admissible up to overall sign. Across the three assignments the unique local patterns give **all three possible minority positions on every clause**. The printed scopes are distinct, and each site occurs at most five times.

This gives an exact threshold for the task of gluing rowwise choices from supplied assignments with unique local patterns. With two assignments, each row admits at most two complementary pairs of Boolean patterns. These form a binary affine space, so global compatibility and witness recovery are polynomial by elimination. With three, even perfect compatibility versus disagreement on a fixed fraction of rows is NP-hard. Here the three-assignment menu agrees exactly with the original Boolean predicate at every row and every word. Compatible words may choose their assignment and projection separately for each row. The theorem does not assume a common projection for a whole assignment. [Binary gluing algorithm](gluing-local-projections-of-ternary-codewords.md) · [Single-assignment gap and occurrence accounting](rainbow-projective-directions-on-a-complete-nae-image.md)

## A signed equality gadget with three realizations

Identify \(\mathbb F_9\) additively with \(\mathbb F_3^2\), with basis \(a,b\). A nonzero functional avoiding the three inputs and the output of a clause gives Boolean signs on its native sites. If the three signed inputs have distinct directions and their sum is the negative of one input, exactly one of the four projective lines is unoccupied. This is the required kernel, giving exactly two admissible functionals differing by sign. The input opposite to the sum is the minority literal, since a passing scalar ternary sum in \(\mathbb F_3\) equals the majority sign.

For two Boolean endpoints \(P,Q\), use fresh sites \(S,W\) and the three ordered clauses
\[
          (S,P,-W),\qquad (S,W,-Q),\qquad (S,Q,-P).
\]
For either sign of \(S\), the failed rows count transitions from \(S\) to \(-S\) on the directed cycle of Boolean values \(P,W,Q,P\). A constant cycle loses zero; a nonconstant three-cycle loses exactly one. The minimum loss with endpoints fixed is thus \(\mathbf1[P\ne Q]\). A perfect assignment extends any common endpoint value by taking \(W=P\) and choosing either \(S\).

For the first vector assignment use
\[
           (S,P,W,Q)=(a,-b,-a-b,-a+b).
\]
The four sites occupy the four distinct directions. The three signed sums are \(-a,a+b,-b\); each equals the negative of the literal at positions \(1,2,3\) respectively, numbering the three positions of a row from one. Cyclically rotate the values at \(P,W,Q\) for the next two assignments, keeping \(S\) fixed. This rotates the ordered rows, giving minority positions \((2,3,1)\) and \((3,1,2)\). Thus every row of the gadget has exactly one local pattern up to sign in each assignment, and all three together cover its six Boolean passing triples.

In each of the three templates the two endpoint vectors are independent. Consequently a template works for *any* prescribed ordered independent pair of endpoint vectors, by applying the unique invertible linear transformation carrying its canonical pair to that pair. This transports every signed sum, its direction and all local functional restrictions. Each assignment may use a different transformation on each gadget. Adjacent gadgets agree because their shared endpoint values are prescribed first.

## Constructing all three assignments on the complete image

Start with \(m\ge1\) signed proper NAE triples of maximum occurrence \(D\ge2\). Use a fresh occurrence clone for every literal, retaining its printed sign. In each work row set the **signed** occurrence vectors to \(a,b,a+b\) in the first assignment and to their two cyclic rotations in the next assignments. Multiply by the original literal sign to obtain the actual vector on each unsigned clone. Each sum is \(-(a+b)\), so the local minority is the port carrying \(a+b\), which visits all three positions.

For each original site make a cycle through its occurrence clones when it occurs at least three times, a single link when it occurs twice, and no link otherwise. Subdivide each link once with a fresh site. In each assignment choose its vector on any projective line different from the one or two lines occupied by that link's endpoint vectors. At least two of the four lines are available, also for equal and antiparallel endpoint values. Both new segments now have independent endpoint vectors in all three assignments. Install the signed equality gadget above on each segment using its three transported templates. This specifies globally all site vectors, with every clause output computed from its actual signed inputs. All site and output values are nonzero on both SAT answers.

There are at most \(3m\) original links, \(6m\) segments and \(19m\) printed clauses. Each occurrence clone appears in one work row and in at most two rows per incident segment. Each subdividing site appears in four segment rows, and \(S,W\) in three and two. Each work scope uses its own three occurrence clones. Each gadget scope includes its private \(S\), and its three scopes differ in which other pair they contain. This verifies the five-occurrence bound and distinctness of all scopes.

With clone signs fixed the exact minimum over the new auxiliary sites is the work-clause loss plus the number of broken original links. Any satisfying old word lifts perfectly. Conversely, rounding the clones of each original site to their majority moves at most \(D/2\) occurrences per broken original link in total: a nonconstant group has at least one broken link and at most \(D/2\) minority occurrences. Each moved occurrence can increase the work-clause loss by at most one. If all original words lose at least \(gm\) clauses, every printed word loses at least \(2gm/D\), a fraction at least \(2g/(19D)\). Applying the construction to the existing complete bounded-occurrence gap reduction proves the three-assignment hardness claim. [Source reduction](contextual-plane-relaxation.md) · [Exact template, routing and gap controls](../experiments/three_projective_assignments_cover_the_native_nae_gap.py)

## Each site can keep the same ray in all three assignments

The three global assignments can share the projective direction of **every native site**. They then differ only through the three signs on each fixed ray. All bounds, distinct scopes and full coverage above hold for the same transformation of the Boolean instance.

Fix one representative per projective ray. The three signs of a site relative to its representative give a phase type in \(\{\pm1\}^3/\{\pm(1,1,1)\}\), where the quotient identifies simultaneous reversal. There are four types. In an original work row keep the three signed port rays represented by \(a,b,a+b\). In assignments one through three use the signed values
\[
                 (a,-b,a+b),\quad (-a,b,a+b),\quad (a,b,a+b).
\]
Their sums are \(-a,-b,-(a+b)\) respectively, so their minority ports are \(1,2,3\). Multiplying each site's values by its literal sign restores unsigned site vectors and preserves its phase type.

For the equality segment use the fixed representatives \((a,b,a+b,a-b)\) at \((S,P,W,Q)\) and the following signs. The final column gives the one-based minority positions of its three rows in order.

| Template | \(S\) | \(P\) | \(W\) | \(Q\) | Minority positions |
| --- | --- | --- | --- | --- | --- |
| 1 | \(+\) | \(-\) | \(-\) | \(-\) | \(1,2,3\) |
| 2 | \(+\) | \(-\) | \(+\) | \(+\) | \(2,3,1\) |
| 3 | \(+\) | \(+\) | \(-\) | \(+\) | \(3,1,2\) |

Direct substitution gives the displayed positions. Each target segment requires two endpoints whose rays and phase types differ. Write their prescribed values as \(\alpha_j u,\beta_j v\) for assignments \(j=1,2,3\), where \(u,v\) are independent ray representatives. The triple of relative signs \((\alpha_j\beta_j)_j\) is nonconstant. The templates' ratios \(Q/P\) are \((+,-,+)\), and every nonconstant sign triple is a permutation of these up to overall sign. Choose a permutation \(\pi\) and correction \(\eta\in\{\pm1\}\) such that \(\alpha_j\beta_j=\eta(Q/P)_{\pi(j)}\). Apply one common invertible linear map sending \(b\) to \(u\) and \(a-b\) to \(\eta v\). In assignment \(j\) take template \(\pi(j)\) and multiply all four of its transformed sites by \(\alpha_j/P_{\pi(j)}\), with \(P_{\pi(j)}\) denoting the sign in the table. This matches both prescribed endpoint vectors. The rays at \(S,W\) are independent of \(j\), and each row still realizes all three minorities.

The subdividing site for each old link can always be given a ray outside both endpoint rays and a phase type outside both endpoint types. These two choices are independent, each with at least two options, and make both incident segments eligible. This includes opposite, identical and otherwise coincident endpoint data. All three lifts consequently have the same proper four-coloring by site rays. In every row the output repeats its minority literal's ray, so the **output's** ray varies among the three distinct native rays across assignments.

Four global native rays are necessary for a gap-hard image with this per-row geometry. If all native sites used just three rays, every row in any one lift would use those three; its output also lies on one of them. A single linear functional with the fourth line as kernel would then take only nonzero values on every site and output, deterministically giving a perfect word on that input. The four-ray construction attains this threshold with a common native ray assignment supplied.

Multiplying the three site signs across assignments also puts the printed literal signs into a canonical form determined by the four colors. The separate [fixed four-relation reduction and pinned-class algorithms](one-free-and-two-pinned-classes-of-native-clauses.md) develop that consequence.
