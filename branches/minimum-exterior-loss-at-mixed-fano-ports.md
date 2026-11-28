# Completing arbitrary physical port words on signed Fano packets

Fix a Boolean word on every nonexterior site of a recognized signed Fano-minus-line chain. The port copies of a logical class may disagree. Each exterior site is private or shared by two packets with either relative sign. At any sharing width, a polynomial-time algorithm returns the minimum number of failed native NAE rows over all exterior fillings and a word attaining it. Thus a proposed body word can be scored exactly, including proposals that deliberately break a class. The old orientation decoder required a coherent port triple in every packet. [Packet recognition and coherent orientation](shared-exteriors-of-fano-nae-packets.md) · [Isolated mixed-packet inventory](a-strict-gram-obstruction-on-a-linear-nae-core.md#recognition-contraction-and-the-exact-packet-weights)

## The two local costs

Undo the packet's signed gauge. Write \(p_1,p_2,p_3\) for its port signs and \(x_1,\ldots,x_4\) for the exterior signs. Each port labels a perfect matching on the four exteriors. The three matchings partition the six pairs. A failed row on signs \(p,x,y\) has indicator \((1+px+py+xy)/4\). With \(S=\sum_i p_i\) and \(B=\sum_j x_j\), each port couples once to every exterior and every exterior pair occurs once. Summing gives the exact loss
\[
       L=1+B^2/8+SB/4.
\]
Let \(d\) count exterior signs equal to the majority port sign (exceptions to the opposite default). Then \(B=\operatorname{sign}(S)(2d-4)\). For \(d=0,1,2,3,4\) the loss is \((0,0,1,3,6)\) when the ports agree and \((2,1,1,2,4)\) when they are mixed. Both lists have nondecreasing first differences. In particular the first exception *helps* a mixed packet. The isolated six-row histogram alone does not say which shared choices can realize its low-loss words.

## A matching returns the exterior word

Use the recognizer's coherent port profile and exterior defaults. If the supplied port triple differs from that profile at two or three positions, complement the four defaults to obtain the majority frame. Each exterior incidence has a compulsory vertex (a stub). In each packet join its four stubs to four optional slots. An edge to slot \(j\) costs \(L(j)-L(j-1)\). Assigning a stub to a slot marks an exception. The following edges have cost zero.

* A private stub may meet its own optional leaf to keep its default.
* For a shared site with equal defaults, connect the stubs. If they use this edge, both keep their defaults. Otherwise both take slots.
* For a shared site with opposite defaults, connect both stubs to a new compulsory middle vertex. Exactly one stub meets it. The other takes a slot.

Every physical exterior word gives a matching covering all compulsory vertices, and every covering matching recovers one consistent word. For \(d\) exceptional stubs the cheapest assignment uses the first \(d\) slots. The matching cost plus the sum of the packet constants \(L(0)\) is exactly the optimized packet loss. Add the fixed body-row loss and score the full word directly. For \(P\) packets, a bonus \(24P+1\) per covered compulsory vertex dominates the range of all marginal-cost sums, since at most \(4P\) slots contribute and each marginal has absolute value at most three. A maximum-weight matching with weight equal to coverage bonus minus cost therefore implements both objectives with linear graph size and polynomial bit complexity. [Related internal slot construction](weighted-matching-for-pinned-balanced-blocks.md) · [Edmonds' weighted matching algorithm](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p125_A1b.pdf)

Equivalently, count exceptions by a separable convex cost on the degrees of a selected subgraph. Equal defaults give an ordinary selectable edge, opposite defaults give a subdivided edge with a compulsory degree-one middle vertex, and private bits give optional leaf edges. An exact-one constraint can be imposed by a sufficiently large convex absolute-deviation penalty. Enumerating the edge cardinality lets the prescribed-size minconvex factor theorem solve this formulation. The project-specific step is the reduction of the signed native rows at arbitrary port words. [Apollonio and Sebő, *Minconvex Factors of Prescribed Size in Graphs*](https://doi.org/10.1137/060651136)

## What remains to generate

For a polynomial list of body proposals, use matching on each and keep the lowest literal loss. For example, relative to a perfect reference, let \(H\) count nonpacket rows touched by changed body bits and \(E\) count changed port incidences, once per port per packet. Retaining the reference exterior can lose at most \(H+2E\) rows because each port meets exactly two packet rows. The optimized completion does at least as well. A guaranteed proposal within the calibrated loss budget would therefore give search on the covered family. The production of that proposal still contains the hard source constraints. The procedure optimizes native loss for a fixed body word. It does not give the number or the Gibbs probabilities of its completions.

For the finite-temperature conditional on the same supplied body, a half-edge chain gives pointwise relative sampling and randomized relative counting with arbitrary exterior pins. The convex cost and packet signs enter a nonnegative winding decomposition. Each individual packet has cut rank three, which excludes its exact representation as a planar matchgate in any invertible two-state port bases. [Thermal proof and sampler](thermal-sampling-of-signed-fano-exteriors.md)

The executable uses the signed printed-row recognizer. An independent oracle enumerates the actual shared bits, then minimizes the six literal rows over the remaining private bits in each packet. On six signed, relabeled chains with two through four blocks it agrees on all 24 fixed-body optima, including 1,338 mixed packet occurrences. [Decoder and native enumeration](../experiments/mixed_fano_port_completion.py)
