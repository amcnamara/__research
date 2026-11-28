# SAT from two rounds of disjoint path observations

Fix the unsigned physical path with 24 outputs per edge at any original compiler strength and in any legal private order. One round of evidence consists of tables on disjoint sets of **edge parities**. Take a fixed round \(M\) asking just that the two parities on each consecutive pair of edges agree. The formula supplies a second round \(A\) of disjoint affine tables on at most three parities apiece. With all individual outputs and parents free, the conditional parity of the first edge encodes SAT with error below \(2^{-62m}\), where \(m\) is the number of old gap clauses after divisibility padding. Each round and their intersection have an explicit feasible word on both promises. The physical layout and the pairing at any length are independent of the input formula.

There is also a scoring boundary. Approximating \(\log_2\Pr(A\cap M)\) to additive \(K\) bits on a \(K\)-edge path is SAT-hard already in this class. When both rounds consist entirely of unary and binary tables, arbitrary allowed entries give a deterministic polynomial-time estimate to within \(K/200\) bits before numerical rounding. The first result counts incidences in **tables**. The three-way equality table used below has rank two when expanded into binary linear equations.

## The fixed matching and the formula round

Use the seven-syndrome encoding of a list of \(t\) ternary clauses on \(n\le3t\) occurring variables. Its equations have width at most three and each of the \(7t\) syndrome coordinates occurs in at most three equations. The \(4t\) local equations have odd right side. Another \(3t-n\) binary equations enforce the signed occurrence chains. Its feasible syndrome words are in bijection with all old assignments \(x\), with weight \(3t+4V(x)\), where \(V\) is the number of violated clauses. [Encoder, proof and source gap](sat-from-affine-observations-on-the-physical-xor-path.md#seven-syndromes-encode-one-clause)

For each syndrome coordinate \(i\), put six new edges on a single path, in the order
\[
       v_{i1},c_{i1},v_{i2},c_{i2},v_{i3},c_{i3}.
\]
The symbols denote their 24-output parities. The fixed round \(M\) requires \(v_{ij}=c_{ij}\) for every pair. In round \(A\), put one allowed-set table \(\{000,111\}\) on each triple of \(v\)'s. Assign each occurrence of coordinate \(i\) in an old equation to a distinct \(c_{ij}\), then impose that equation on its assigned copies. An unused \(c_{ij}\) has a free unary table if a complete partition is desired. All tables of \(A\) have disjoint scopes, including when the old list repeats literals. When the matching and the tables hold, all six copies agree. Reading one copy per coordinate is a bijection from the joint support to the old code. Copying six times gives
\[
                 K=42t,\qquad |z_{\rm new}(x)|=18t+24V(x).
\]
Uniform replication matters because each copy is a physical edge with its own odds of odd parity. A witness for compatibility follows by encoding the all-zero old assignment. Replicating a variable and enforcing equality is the standard normal realization of a factor graph. Here the fixed adjacent matching and the equal multiplicities preserve the quantitative gap in the physical measure. [Forney, normal realizations and partition functions](https://people.csail.mit.edu/andyd/CIOG_slides/forney_talk_ciog2011.pdf)

## Physical likelihood and fixed-edge readout

For a new path of length \(K\), let \(G(j)\) be the reference probability of one specified syndrome of weight \(j\), using the mixture of the two homogeneous selector charts at that length. Each chart's odds \(q_b\) of an odd edge are at most \(2^{-89}\). Every syndrome event has unnormalized physical mass between its reference mass and \(F\) times its reference mass in common units, where \(F<2^{K/200}\). Thus \(G(j+u)\le 2^{-89u}G(j)\). Normalizing costs a factor of at most \(F\) in each direction. In a conditional upper bound, compare the upper unnormalized mass of the numerator to a lower unnormalized term of the denominator. [Uniform comparison over layouts and events](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Take \(t=m\) old clauses of the perfect-completeness E3-SAT gap with NO loss at least \(m/16\). On YES the joint evidence probability is at least \(B/F\), where \(B=G(18m)>0\) is computable on the new path. The reference mass of the feasible words with \(V\ge m/16\) is at most \(2^{3m}2^{-89(24m/16)}B\). Their conditional physical mass on YES is at most \(2^{-130m}\), since \(\log_2 F<42m/200\). On NO the same bound gives \(\Pr(A\cap M)\le2^{-130m}B\). Comparing a \(K\)-bit additive estimate to \(\log_2 B-65m\) distinguishes the two promises with strict slack for rounding. Any generator on YES with polynomial reverse second moment for the joint syndrome also suffices by drawing and literally checking the old clause loss. [Håstad, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

For one fixed response, first duplicate the old list to make \(m\) a multiple of 32 and apply the established switch construction. It introduces \(r=m/32\) copies of the triple \((y,y,y)\) and two guarded triples per old clause, using one private helper each. The first syndrome bit is the singleton \(1-y\) for the first switch triple. On YES \(y=1\) attains loss zero whereas \(y=0\) has minimum \(r\). On NO \(y=0\) attains \(r\) and \(y=1\) has minimum at least \(2r\). There are at most \(4m+1\) old, helper and switch variables altogether. In the six-copy realization \(v_{11}\), the parity of the first physical edge, still equals \(1-y\). Every assignment of the wrong switch costs at least \(24r\) additional odd edges against one assignment of the right switch. Consequently
\[
 \Pr(\text{wrong first parity}\mid A\cap M)
 \le 2^{42(2m+r)/200}\,2^{4m+1-89\cdot24r}<2^{-62m}
 \qquad(m\ge32).
\]
An efficient quantum procedure with additive \(1/4\) accuracy on this marginal on both promises would put SAT in BQP. Under the external premise \(P=BQP\) it would give \(P=NP\). The reduction supplies the observations and the readout; a uniform efficient inference algorithm on the joint evidence remains open. [Guard construction](sat-from-affine-observations-on-the-physical-xor-path.md#one-fixed-edge-reads-the-sat-answer)

## Cost of conditioning in either order by rejection

Use any list of \(t\) clauses as above, including the guarded lists. Write \(s\le3t-n\) for the number of odd binary occurrence links. In each chart the zero syndrome belongs to \(M\). The least weight in \(A\) alone is \(4t+s\). Indeed its \(v\) triples can all be zero and every disjoint odd check on the \(c\)'s needs exactly one one. The \(2^n\) joint words all have weight at least \(18t\). Compare their combined reference mass to one of these minimum-weight words in each chart. After restoring all physical interactions,
\[
 \Pr(A\mid M)\le F\,2^n(2^{-89})^{18t}<2^{-1598t},
 \qquad
 \Pr(M\mid A)\le F\,2^n(2^{-89})^{14t-s}<2^{-978t}.
\]
The two bounds hold on either promise and all layouts. Thus even exact draws under either single round have exponentially small chance of satisfying the other by rejection. They also have exponentially large importance cost for the joint conditional, since that cost for an exact incoming law equals the reciprocal of the acceptance probability. A procedure that modifies the emitted syndromes can change this conclusion.

## Binary tables in both rounds

With at most two coordinates per table, the union of both rounds is a graph of maximum degree two, counting multiplicity. Fold unary tables into site weights, intersect repeated pair tables, and process each isolated vertex, path or cycle separately. In each homogeneous chart sum the two-state transfer along each component, closing a cycle by conditioning on its first bit. Multiply the component sums and combine the two chart masses. This gives the exact rational reference probability \(G(E)\) of arbitrary binary-table evidence \(E\) in polynomial bit time. Empty support is detected exactly. Applying the physical envelope gives \(\lvert\log_2\Pr(E)-\log_2 G(E)\rvert<K/200\) on nonempty support.

Applying the same transfer with the first bit fixed to either value gives its reference conditional odds. The physical conditional odds differ by a factor in \([1/F,F]\), since each unnormalized numerator and denominator is within a factor \(F\) of the common-scale reference. Zero and forced bits are exact. In particular, when the physical bit is promised to favor one value by odds greater than \(2^{K/200}\), the reference comparison recovers that value deterministically. For moderate odds this estimate alone can allow marginals on both sides of \(1/2\). The binary result is a coarse likelihood and promised decision algorithm.

## Verification

Run `python3 -B experiments/check_two_layers_of_path_observations.py`. The checker constructs both layers, exhausts their joint support on short examples, compares both orders of conditioning, and decodes the first edge on guarded YES and NO fixtures. On the guarded 32-clause examples it uses 2,730 path edges and 65,520 named output positions. [Construction and exact controls](../experiments/check_two_layers_of_path_observations.py)

Run `python3 -B experiments/scoring_two_binary_observation_layers.py` for the binary-table transfer. Its scorer accepts the two lists of tables, chart weights and odd probabilities, and optional pins. The controls compare 1,293 exact scores against enumeration on 324 layer pairs, including parallel constraints, cycles and isolated sites. [Transfer scorer and checks](../experiments/scoring_two_binary_observation_layers.py)
