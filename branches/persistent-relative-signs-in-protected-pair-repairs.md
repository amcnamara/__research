# Persistent relative signs in protected-pair repairs

For any fixed incidence girth there are connected linear tripartite sources of degree \(D=6144\), on \(N=3n\) sites and \(m=Dn\) ordinary clauses, with both constant words perfect. Start at a fair word. In each round independently choose one uniform opposed literal pair in every currently mixed row, then allow arbitrary flips of the resulting connected components. For every history-dependent policy the probability of passing the strict \(3m/32\) verifier within \(H\) rounds is at most
\[
 p_H=2e^{-N/128}+2e^{-n/24576}+H e^{-2n}.
\]
This includes \(\lfloor m/(128D)\rfloor\) additional informed site edits at reporting time. Every polynomial horizon, and even \(H\le e^{(2-\xi)n}\) for fixed \(\xi>0\), has exponentially small passage on **one fixed growing family**. At either cold native printer, \(T\) trials and any source-preserving microscopic completion therefore cost at least \((1-2^{-18m})^2/(T p_H)\) in full reverse second moment. A coordinatewise switch hides the two constants as any prescribed complementary pair and preserves these statements. [One-round family and native passage bound](repairing-ordinary-clauses-by-flipping-protected-components.md)

The obstruction is a set of named sites that can be computed in linear time from the initial signed word. On the chosen sources, every initial word \(x\) with each bit value on at least \(7N/16\) sites has a set \(C(x)\) of more than \(255N/256\) sites. Along every trajectory whose individual jumps change at most \(N/512\) sites up to a global complement, the restriction to this same set is always \(x|_C\) or \(\bar x|_C\). Computing it uses only the orientations of the initially mixed rows. The statement allows the component optimizer to know the witnesses and the entire previous trajectory.

## The deterministic certificate

In every initially mixed row direct its unique singleton literal \(v\) to the other two sites \(a,b\). Every legal transition preserves all presently mixed rows. Consequently if \(y\) is ever reported, all initially mixed rows are mixed at both \(y\) and \(\bar y\). A difference support \(S=\{i:y_i\ne x_i\}\) necessarily satisfies
\[
               v\in S\ \Longrightarrow\ \{a,b\}\cap S\ne\varnothing       \tag{1}
\]
on every directed row. Flipping the singleton alone would have made its three truths equal.

Repeatedly remove a vertex that heads fewer than 48 rows whose two targets are still present. This produces the largest induced set \(C\) with at least 48 such rows at every vertex. A queue and two target incidences per row implement the procedure in linear time. Suppose also that every nonempty \(W\) of size at most \(N/512\) meets fewer than \(48|W|\) rows in at least two sites. For any attainable \(y\), if \(W=S\cap C\) is nonempty, (1) forces at least \(48|W|\) distinct rows to touch \(W\) twice. Each head in \(W\) has that many internally supported rows per vertex and a row has only one head. Hence \(W\) must be larger than \(N/512\).

Induct along a trajectory. As long as the preceding word or its complement agrees with \(x\) on \(C\), a jump of size at most \(N/512\) modulo complement has a new representative differing on at most \(N/512\) sites of \(C\). Applying (1) forces agreement on all of \(C\). This gives a fixed set across histories of arbitrary length. Peeling essential constraint variables is related to earlier work on frozen coordinates in random Boolean constraint satisfaction problems. Here the rows come from the initially mixed part of a ternary source, and the expansion estimates below apply simultaneously to all balanced seeds in the fixed-degree family. [Molloy and Restrepo, SODA 2013](https://epubs.siam.org/doi/10.1137/1.9781611973105.95)

## Two properties of the original tripartite ensemble

Use \(D/24\) independent degree-24 layers on three classes of \(n\) sites. Each class randomly permutes its stubs into the layer's \(24n\) row slots. Independently forbid one of the six mixed raw corners in each row. Take \(n\) through multiples of 512. The one-round theorem supplies, with probability tending to one, a signing and scope property under which every current seed has probability at most \(e^{-2n}\) of a protected graph lacking a component larger than \((1-1/512)N\). Connectivity holds with probability tending to one and each fixed girth event has probability bounded below. We establish two more high-probability properties and intersect all of them. [Configuration and girth calculation](blind-parity-bases-on-sources-where-every-witness-is-near-parity.md#scopes-with-long-dependencies) · [Uniform one-step cut estimate](repairing-ordinary-clauses-by-flipping-protected-components.md#linear-inputs-at-arbitrary-prescribed-girth)

First fix a balanced \(x\) as above and a set \(B\) of exactly \(rN\) sites, \(r=1/256\). Count rows with their head in \(B\) and both targets outside. For this count initially use independent row endpoints in each class. Conditioning every layer and class on its four totals for the joint labels \((x_i,1_{i\in B})\) gives the required stub model at a polynomial price. Indeed each multinomial mean count is a mode of probability at least the reciprocal of its polynomial number of possible count vectors, and the number of conditions is fixed in \(n\).

Given one specified endpoint in \(B\) of color \(x_i\), at least \(5n/16\) sites in the other two classes have its color. If their respective fractions are \(u,v\), the probability that at least one matches is \(1-(1-u)(1-v)\ge1-(27/32)^2=295/1024\). Requiring both endpoints outside \(B\) subtracts at most \(3r\), leaving more than \(1/4\). When these conditions hold, making \(i\) the initial singleton has probability \(1/3\). Its two possible false corners are the raw seed triple with \(i\) flipped and the complement of that triple. They are both mixed since another initial endpoint has the same color as \(i\). Summing the three disjoint choices of sole endpoint in \(B\) gives per-row success probability at least \(r/4\).

In the independent model the count \(X\) thus satisfies
\[
 \Pr(X\le48rN)\le 2^{48rN}{\mathbb E}2^{-X}
              \le \exp[48rN\log2-mr/8] .
\]
There are at most \(2^N(e/r)^{rN}\) choices of \(x,B\). Including the polynomial conditioning price still leaves failure probability \(e^{-(2/5-o(1))n}\) or smaller, since \(Dr/8=3\) and \(48rN/n=9/16\). If peeling removed \(rN\) sites, take the first \(rN\) as \(B\). Every removed head then has fewer than 48 rows pointing entirely outside \(B\), contradicting the bound \(X>48rN\). This proves \(|C|>255N/256\) simultaneously for every balanced seed.

Next fix any nonempty set \(W\) of size \(s=uN\le N/512\). For a specified list of \(\ell\) distinct rows, the probability they all meet \(W\) twice is at most \((3u^2)^\ell\) in the actual stub model. For each row specify a pair of participating classes. Within each class and layer, sampling stubs without replacement gives probability at most its occupied fraction raised to the number of required slots. Summing over the pair choices costs per row at most \(p_1p_2+p_1p_3+p_2p_3\le3u^2\), where \(p_i\) are the class fractions of \(W\). This direct bound also covers sets of constant size. A union bound over \(W\) and \(48s\) chosen rows costs at most
\[
       \left[\frac e{u}\left(\frac{e D u}{48}\right)^{48}\right]^s .
\]
The bracket increases in \(u\) and is below \(1/1000\) at \(1/512\). For \(s\le\sqrt n\) it is \(O(n^{-47/2})\); for larger \(s\) the geometric tail tends to zero. Summation proves the required small-set sparsity. These estimates and the old one-step event hold on the same connected sources of any prescribed fixed girth. Choosing girth greater than four enforces linearity.

## Passage time and the two cold printers

A large protected component permits at most \(N/512\) edits up to a complement, irrespective of the chosen flips. Conditional on any history, the chance of a larger step is at most \(e^{-2n}\). The balanced-seed condition fails with probability at most \(2e^{-N/128}\). Both the initial word and its complement have at least \(15m/128\) failed OR rows except with probability \(2e^{-n/24576}\), by the fair mean \(m/8\), bounded site effects \(D\) and bounded differences. On these good seeds, until a large step occurs, any report is within \(N/256\) sites of one of these initial orientations. Even after the stated final edits its loss is greater than or equal to
\[
        (15/128-3/256-1/128)m=25m/256>3m/32.
\]
Union over \(H\) fresh selections proves \(p_H\). On a good seed the expected waiting time for a pass is at least \(e^{2n}\) since the conditional probability of the first large jump on each surviving round is at most \(e^{-2n}\). The target has passing mass at least \(1-2^{-18m}\) on either native printer. Applying Cauchy–Schwarz to that same event proves the full-moment bound.

The supplied zero word can also be reached by uniform re-selection. Retain the initial word until the chosen pairs admit that target, then orient its components. The number of rounds is geometric with success \(2^{-h_x}\), where \(h_x\) counts initially mixed rows whose singleton differs from the singleton at zero. Each row has this property with probability \(1/2\) under a fair seed. Again each site affects at most \(D\) rows, so \(h_x/m\) concentrates exponentially at every fixed margin about \(1/2\). Choosing a common opposed pair deliberately from the start gives a witness in one round. On the six-corner packet tree the uniform rule itself has the different exact optimal loss \({\rm Bin}(k,(3/4)(15/16)^H)\), which crosses its verifier between rounds four and five. [Exact repair and availability laws](repairing-ordinary-clauses-by-flipping-protected-components.md#which-target-words-a-repair-can-reach)

## A finite signed core with an irreversible first change

The executable gives all 102,400 distinct linear Latin scopes on three classes of 320 and their signed mixed false corners, together with a balanced seed. Peeling leaves exactly 959 of the 960 names. Every surviving site heads at least 57 internal rows. Since any pair of sites lies in at most one row, at most \({s\choose 2}<57s\) rows can touch a set of \(1\le s\le114\) sites twice. Thus the named core is fixed through arbitrarily many jumps of at most 114 sites modulo complement. This is a finite linear example with incidence six-cycles. [Printed family and core algorithm](../experiments/persistent_cores_for_protected_pair_repairs.py)

The ordinary losses of the two initial orientations are 12,759 and 13,096. After toggling the unique outside site they are 12,707 and 13,044, all above the cutoff of 9,600. The outside site can first be toggled exactly when 216 independent pair choices avoid it. The toggle adds 104 mixed rows and the new 48-core contains every site. Under the 114-site jump cap the least attainable loss therefore stays at 12,759 until an opportunity of probability \(2^{-216}\) per round, after which it reaches 12,707. The unrestricted direct uniform-pair attempt at the constant witness from the initial seed has success exactly \(2^{-51054}\).

The checker compares the queue output to 3,072 candidate cores, verifies the double-touch inequality on 588 available targets, and checks 2,717 without-replacement bounds. It replays 614,400 signed row evaluations for the six finite reports, all 307,200 distinct scope pairs, and 58,080 named native rows sampled across the Latin source on both printers. [Rational constants, literal scores and conditional pair controls](../experiments/check_persistent_cores_for_protected_pair_repairs.py)
