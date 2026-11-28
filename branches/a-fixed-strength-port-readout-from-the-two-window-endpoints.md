# A fixed-strength readout from the two physical port endpoints

On the proper doubled SAT image, the two endpoints of the computable short port window suffice for an **unconditional-in-the-ports** decision observable. With linear growth and fixed degree, add a bounded-degree equality expander on the window ports and fixed soft pins on the other first-copy ports. Leave both central arrays, the entire second copy, all original selectors and their private variables free. At every originally admissible choice of compiler strengths and on every legal original ring layout, the designated ordinary window port reports the SAT decision with error at most
\[
                  32\lambda+4\,2^{-\kappa K/64} .                       \tag{1}
\]
Reading the expander majority instead has error at most \(4\,2^{-\kappa K/64}\). Here \(K\) is the **window length**, \(\lambda=(2559/2560)^a\), \(\kappa=\log_2(1/\lambda)\ge21504\), and \(\kappa K\ge3N\) for \(N\) original selectors and sufficiently large inputs. All probabilities refer to the normalized augmented law. A sample of its single port to constant total variation accuracy on both promises would decide SAT with bounded error. Constructing that sampler remains open.

There are two fixed-alphabet realizations. Fresh private ternary pairs attached by raw Boolean controls preserve the original residual physical law **exactly** at every specified port word. In a single positive ternary ring one can insert all new pairs at one ordinary connector using the original spacer and the original \(341,342\) private entries. The resulting finite change to the old residual is explicitly priced in (1). One local rejection test also restores the exact old residual at constant expected cost given draws of that augmented ring. The construction changes the port prior and adds the specified controls. It uses the two endpoint weights of the geometric window. It makes no claim of reproducing the full distribution of its intermediate masks. [Geometric window ensemble](a-geometric-field-on-the-short-port-window.md) · [Printed mask constructor and physical odds](a-short-window-of-native-port-queries.md)

## What finite contacts can impose on a raw port

Let \(L\) be the total number of first-copy ports, \(p_0,p_K\) the endpoint masks, \(u_1,\ldots,u_K\) the distinct ports flipped from zero to one, and \(Z(x)\) the unnormalized original physical mass at the complete first-copy port mask \(x\). All remaining original sites are summed. The published inequalities give
\[
 \lambda^{2d(x,y)}\le Z(x)/Z(y)\le\lambda^{-2d(x,y)},\qquad
 \frac{Z(p_K)}{Z(p_0)}
 \begin{cases}
    \le(4\lambda)^K &\text{on NO},\\
    \ge 2^{-113\kappa K/128}&\text{on YES}.
 \end{cases}                                                           \tag{2}
\]
Here \(d(x,y)\) counts port disagreements and \(N\ge L\). Only comparisons on the computed window enter the two endpoint bounds. The first inequality holds also completely off the window. The proper ternary and fixed-occurrence assumptions are those of the short-window constructor. Its finite-size exceptions can be decided directly. [Derivation of the three bounds](a-short-window-of-native-port-queries.md)

Suppose a port touches at most \(d_*\) additional positive factors, each with entry span at most \(B_*\). A one-port flip at fixed new auxiliary spins then changes their product by at most \(B_*^{d_*}\) in either direction. Summation preserves this comparison. Combined with (2), both bit values have conditional probability at least \(e=(1+\lambda^{-2}B_*^{d_*})^{-1}>0\) after arbitrary other raw pins. In particular the odds for an adjacent ascent \(01\) versus \(00\), with the first port and the entire remaining raw exterior fixed, are at least \(\lambda^2 B_*^{-d_*}\). This also applies to arbitrarily large auxiliary networks touching the port through those contacts. For local factors also reading old microscopic sites, the same argument freezes all spins first and uses the bounded number and fixed span of the original incident factors in the definition of \(e\).

On \(\lfloor K/2\rfloor\) disjoint consecutive pairs, each conditional probability of \(01\) is at least \(e^2\), even after previous pairs are observed. The chance of a legal nested raw mask is at most \((1-e^2)^{\lfloor K/2\rfloor}\). The hard geometric law has legal-mask probability one, and its size-dependent positive version has legal-mask probability at least \(1-\lambda^L\). Thus either full raw array has total variation distance tending to one from any bounded-contact finite-energy realization on the same \(K\) unencoded bits. A single finite-energy site's error also has a positive floor. For distinct logical bits decoded by nonconstant functions on disjoint blocks of at most \(t\) sites with uniform one-site floor \(e\), pinning a pattern giving each specified output gives \(01\) probability at least \(e^{2t}\). Constant probability of a completely legal decoded array requires \(t\ge(\log K-O(1))/(2\log(1/e))\). This quantifies why the one-port decision question permits a different implementation.

## A fixed-alphabet endpoint prior

Build the same explicit degree-eight selector expander used by the compiler on \(m=\lceil\sqrt K\rceil^2\le4K\) sites. Use the actual window ports as its first \(K\) spins and \(m-K\) new Boolean spins as padding. Write \(h_*\) for the original uniform edge expansion bound. The original selector equality multiplicity \(J\) has \(Jh_*\ge6\). Put a positive field \(F\) on each of the real \(K\) window ports with
\[
                  15\kappa/16-1\le\log_2 F\le15\kappa/16 .
\]
Use two signed Boolean implications per expander edge, both repeated \(J\) times. On each outside first-copy port use three copies of the unit clause favoring its fixed endpoint value. There are no hard pins. Every added control is unary or binary. The expander is in addition to the existing selector graph, whose clauses and roles keep their original counts.

For a native realization use \(a\) fresh private pairs per equality implication occurrence and per outside unit occurrence. Add \(t=\lfloor15a/16\rfloor\) private pairs controlled by the positive literal of each real window port. An isolated private pair has left field \((1,2,2)\), right field uniform, and isolated sums \(z_0=15A+3,\ z_1=15A+5,\ A=341\). After summing these new spins, equal neighbors cost one, unequal neighbors cost \(\lambda^J\), and each incorrect outside pin costs \(\lambda^3\). The field is
\[
                    F=(z_1/z_0)^t=(2560/2559)^t .
\]
Its exponent meets the specified interval since \(\kappa/a<1\). A direct Boolean factor implementation can also use exactly \(2^{\lfloor15\kappa/16\rfloor}\) for the field. The unnormalized augmented weight is \(Z(x)\) times these extra factors, with the added padding spins still explicit. Given the original port mask \(x\), the conditional of every original variable is exactly the original physical conditional. The finite tables, the maximum number of added contacts at a raw site \(2aJ\cdot8+3a+t\), and the spacer length are all independent of input size. Total additional size is \(O(L)\) at the fixed strengths. [Private tables and expansion constants](interior-selector-marginal.md)

## Placing the additional controls on the original ternary ring

Take any ordinary original connector, keeping the exceptional demand on its original connector. Cut the ordinary connector and insert the entire ordered segment of new private pairs, with ordinary spacers of the original length between them and at both boundaries. Any internal order of the indicated new labels works. Only this one old connection is replaced. Use the normalized connector \(B(v,u)\in[b_-,b_+]\) after summing its internal spins and dropping common constants. Write \(\rho=b_+/b_-\). Let \(V(c)\) be the partition of the new open segment with endpoint spins summed freely at its word of controls \(c\), including all its internal spacers. The effective Boolean weight of a mask and padding assignment lies between
\[
       \frac{b_-^2}{b_+}\,Z(x)V(c)
       \quad\text{and}\quad
       \frac{b_+^2}{b_-}\,Z(x)V(c),                                    \tag{3}
\]
up to one common scale. At fixed old endpoints \(v,u\) and new endpoints \(s,t'\), divide \(B(v,s)B(t',u)\) by the deleted \(B(v,u)\). The indicated two bounds are pointwise. Integrating gives (3), including across arbitrary old free-copy correlations. The span of this additional factor is \(\rho^3\). This statement sums the microscopic spins internal to the replaced connector.

Given a draw of the enlarged ring, after integrating the two boundary connector interiors, accept its endpoint tuple with probability
\[
                  \frac{b_-^2}{b_+}\frac{B(v,u)}{B(v,s)B(t',u)}
                     \ \in[\rho^{-3},1].
\]
On acceptance the density factors into the original physical ring times the new open segment, conditioned together on the raw controls. Generate the missing old connector's interior by its finite-state conditional transfer. This gives exactly the original full residual given the sampled original port word, with expected at most \(\rho^3\) input draws. The augmented quantum or classical draw itself is the unresolved operation.

When the new control list changes at \(d'\) individual pairs, removing at most \(2d'\) incident bridges of the open segment bounds the change to its isolated-normalizer ratio by \(\rho^{\pm2d'}\). This includes changes at its free ends. Consequently each removed false equality or outside-pin clause costs at most \(\lambda\rho^{2a}\le2\lambda\) when comparing the old, violated weight to the corrected one. The field factor per changed window port lies between \(F_- = F\rho^{-2t}\ge F/2\) and \(F_+=F\rho^{2t}\le2F\) for an increase from zero to one. The bounds multiply through arbitrary combinations, by counting just the individual private controls that changed. In particular an equality implication which stays true in both configurations incurs no deletion cost. These comparisons apply also to the detached realization using \(\rho=1\) for the added pairs.

## Physical endpoint odds and the designated bit

Write \(W_b\) for the mass with the entire new expander uniformly \(b\) and every outside pin correct. Equation (3) and the field bounds compare \(W_1/W_0\) to \(Z(p_K)/Z(p_0)\) times a factor between \(\rho^{-3} F_-^K\) and \(\rho^3 F_+^K\). On NO, \(4\lambda F_+\le2^{3-\kappa/16}\le2^{-\kappa/32}\). On YES, \(F_-2^{-113\kappa/128}\ge2^{7\kappa/128-2}\ge2^{\kappa/32}\). Hence the **wrong** endpoint mass divided by the correct one is at most \(\rho^3 2^{-\kappa K/32}\) on either promise. This comparison uses ordinary physical endpoint weights with the other SAT copy free.

Let \(S\) be the minority expander sites under majority \(b\), choosing a deterministic tie rule, and \(D\) the set of outside port errors. Starting from this word, reset to its endpoint. The old mass can increase the defect-to-endpoint ratio by at most \(\lambda^{-2(|S|+|D|)}\). The field costs at most \(2F\) per minority site in either direction, every expander boundary edge has one failed implication, and outside pin errors contribute three failed clauses apiece. By (3) the weight at these defects is at most
\[
  \rho^3 W_b
    [\lambda^{-2}(2F)(2\lambda)^{Jh_*}]^{|S|}
    [\lambda^{-2}(2\lambda)^3]^{|D|}
     \ \le\ \rho^3 W_b\,\epsilon^{|S|+|D|},\qquad \epsilon=8\lambda .
\]
Here \(F\le\lambda^{-1}\) and \(Jh_*\ge6\) give a first bracket at most \(128\lambda^3\). If \(Z_b^\mathrm{aug}\) is the total majority-\(b\) mass then
\[
           W_b\le Z_b^\mathrm{aug}
                    \le \rho^3 W_b(1+\epsilon)^{m+L-K}.
\]
Since \(m+L-K\le4L\), \(L\le N\le\kappa K/3\) and \(\epsilon\) is smaller than \(2^{-12}\), the log-base-two overhead of the last power is at most \(\kappa K/128\). The original spacer bound gives \(\rho^3<2\). Thus the wrong majority has probability at most \(4\,2^{-\kappa K/64}\).

For an individual port \(u_i\), take the connected component containing it if it is in the minority. Flipping that component to the majority preserves the sector, all outside pins, and the original clamped-weight bound with at most one changed raw port per flipped site. All its boundary edges agree after the flip. At a specified component of size \(j\) the defect-removal map is injective and the weight ratio is at most \(\rho^3\epsilon^j\). A deterministic depth-first traversal counts at most \(8^{2(j-1)}\) connected sets of size \(j\) containing the designated site. The conditional probability of a minority at that port is therefore at most \(\rho^3\epsilon/(1-64\epsilon)\le32\lambda\). Taking \(i=\lceil K/128\rceil\) proves (1) for the very port designated by the geometric-window construction. This argument also proves it for any chosen real window port.

The construction has a constant-gap readout with bounded positive contacts, an exponentially accurate decoded majority, and a finite single-site error consistent with the conditional probability floor. The single-ring version uses fresh raw-controlled private edges on a specified augmentation. The original doubled frontend by itself has a separate one-port result with explicit conditional pins. [Original pinned sibling observable](one-deterministic-sibling-port-on-the-complete-image.md)

The exact cold endpoint is executable on the elementary packet layout. Even joint invariant changes of all old variables have exponentially small polynomial-time escape probability when each move changes at most \(17/18\) of the padded window. A physical global update with successful hot entrance would also produce a verifiable word in the free copy. [Cold endpoint dynamics and complete-spin checks](escaping-the-cold-augmented-port-window.md)

The checker sums 4,096 full raw words of a small doubled physical triple into eight open ternary endpoint tables. It verifies both majority partition bounds with those actual clamped masses, ten rooted defect removals, 192 single-ring comparisons and the exact acceptance identity at all 81 four-endpoint tuples. Seven finite hidden chains test the single-contact odds bound. The small native ring exercises the weight identities at weak parameters. Inequality (1) uses the original separation constants. [Executable controls](../experiments/fixed_strength_port_window.py)
