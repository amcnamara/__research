# Windowed marked orientations on the native alternating-head cycle

On the repeated OR cycle with even $k$ heads from the [native phase-circuit construction](alternating-heads-in-native-phase-circuits.md), take any integer window $4\le L\le k$, $b=\lfloor L/2\rfloor$, and $m=\lceil k/b\rceil$. A product input with its anchor fixed and a translation-equivariant circuit of **$464L+3$ native cost layers** give a head proposal satisfying the pointwise bound
\[
 Q_X(x)\ \ge\ (4e)^{-m} P_X(x)\qquad\text{for every head word }x.
\]
No head edits are needed. Exact target conditional completion gives full reverse importance moment $C(P,Q)\le(4e)^m$. A success flag computed from measured registers also gives an exact full native draw in at most $(4e)^m$ expected trials. This includes both five-row printers at their original penalty. The bit cost per trial is polynomial. The certificate covers all even wall patterns, including the rarest ones.

Consequently a window of order $k/\log k$ yields polynomial full cost in a single run. Polynomially many runs suffice for bounded cost at this depth, and rejection until success takes expected polynomial time. For a fixed or dephased anchor, order $k/\log k$ is also necessary for polynomial cost, even with polynomially many trials and changes to $k/8$ heads. Bounded cost from a **single** candidate has the larger depth order $k$ for this anchor model. A coherent anchor retains the previously proved square-root lower bound. The stronger lower bound for a fixed or dephased anchor uses independence along each frozen anchor history.

## Reading the first arrival reversibly

Write $D_i$ for the desired exclusive-or across the directed edge from head $i$ to head $i+1$. Independently prepare $\Pr(D_i=0)=\theta/(1+\theta)$, where $\theta$ is the integrated native wall odds. The target head law is obtained by conditioning $D$ to have even parity and choosing one of its two orientations fairly. Because $k$ is even, this parity event has probability at least $1/2$. To generate orientation seeds, independently mark the sites with probability $1/b$ and give each site a fair value $V_i$. Registers $M_i,V_i$ can be pure local qubits with the indicated computational-basis probabilities. The logical circuit permutes basis states and therefore gives the same measured law as independent coins.

At every site initialize the output $B_i$ and a three-bit counter to zero. For $L$ rounds perform the following reversible operations, uniformly around the ring.

1. If the counter is zero and $M_i=1$, add $V_i$ into $B_i$ modulo two. Then add $M_i$ to the counter modulo eight.
2. Add $D_i$ into $V_i$ modulo two. Shift the arrays $M,V$ one site to the right. Keep the counters, outputs and differences at their sites.

A head visits the initial marks in its backward window, from nearest to farthest. If its window contains one to eight marks, its output is the value of the nearest mark, transported along the intervening differences. When the eighth mark increments the counter back to zero there are no further arrivals from that window. After the last round swap the outputs into the designated head sites.

For the probability estimate only, partition the cycle into $m$ intervals of lengths $s=\lfloor k/m\rfloor$ or $\lceil k/m\rceil$. They satisfy $b/2\le s\le b$: since $k\ge2b$, $k/m\ge2b/3$, and $\lfloor 2b/3\rfloor\ge b/2$ for integers $b\ge2$. If each interval has one mark, every $L$-window contains a mark. A window missing all full intervals could cover at most $2(b-1)$ consecutive sites. The window also meets at most six intervals, since all except the two endpoints are fully contained and have length at least $b/2$. For $L=2b+1$ the two endpoints already contribute at least two sites if distinct. The bound applies across the seam, with a full-cycle window meeting at most three intervals when $L=k$.

Each independent one-mark event has probability $(s/b)(1-1/b)^{s-1}\ge1/(2e)$. Given these events, any even $D$ has two consistent head words. Its $m$ fair marks agree with one of these words with probability $2^{1-m}$; conditional on agreement the choice of word is fair. Transport then writes that word into every head. The product of these probabilities with the even-parity probability is at least $(4e)^{-m}$, independent of the orientation and, after the parity conditioning, independent of $D$. This proves pointwise domination. The partition was used to lower bound the probability of success. The circuit and its success test use no designated site.

For exact rejection, require every window to contain one to eight marks, the measured heads to have differences $D$, and every final marked value to agree with its current head. The first test can use the shifted mark array because all windows are tested. For a mask passing the first test, there is at least one mark. Given even $D$, the whole test succeeds exactly when all initially marked values agree with a single global orientation. Indeed, agreement makes every transported mark equal to the correct head wherever it arrives. Conversely each initially marked site writes its own value at the first step and no later mark overwrites it, so consistent final heads imply agreement of the initial seeds. A mask with $h$ marks therefore succeeds with probability $2^{1-h}$ for **every** even $D$. Odd $D$ always fails. The successful head law is exactly $P_X$. Sample the independent source pads and the microscopic variables by the existing conditional sampler. Its normalized target score is known. With a fixed cap of $T$ independent trials and any fallback, selection of the first success dominates $[1-(1-(4e)^{-m})^T]P_X$.

## Using only the printed native rows

Use the first path vertex of each of seven outgoing clauses for $M,V,D,B,c_0,c_1,c_2$. Even at $k=4$ the existing print has eight outgoing clauses per head, and for every one these path vertices have selectable rows at both head endpoints. The one clean head at a site suffices for parity scratch. A $\pi$ phase on its selected row, corrected by a one-site $Z$ on the leaf for positive source literals, is a controlled $Z$ between that leaf and head. Local Hadamards realize either CNOT direction. All sites use the same role and phase with the natural right-end or left-end matching. Set the common anchor and second path bits to zero and leave unused row angles zero.

To flip a target leaf controlled by other leaves, apply a Hadamard to it, implement the conjunction phase on the $h$ participating leaves, and undo the Hadamard. The signed parity identity
\[
 2^{h-1}\prod_{j=1}^h x_j=
 \sum_{\emptyset\ne S\subseteq[h]}(-1)^{|S|-1}
                 \bigoplus_{j\in S}x_j
\]
implements the phase by one-site angles $\pm\pi/2^{h-1}$. Charge singleton parities directly. Compute each larger parity on the clean head, apply its phase, and uncompute. This uses $h2^h-2h$ row pulses. For one control, three CNOTs through the head suffice. Negate each counter bit around the output flip to test for zero.

The output flip costs 372 pulses ($h=6$). Increment the counter from high bit to low bit with respective controls $(M,c_0,c_1),(M,c_0),(M)$, at costs $56+18+3$. The difference update costs three. Shifting $M$ and $V$ costs twelve pulses by swapping each register with its right head and then each head with its outgoing leaf. The head is clean after each shift. Swapping the output into the head costs three final pulses. The code emits all native-row and one-site operations and implements the heralded sampler. [Executable circuit and exact draw](../experiments/windowed_native_orientation_circuit.py) · [Window and parity controls](../experiments/check_windowed_marked_heads.py) · [Printed-row and phase controls](../experiments/check_windowed_native_gates.py)

## Matching depth bounds with a fixed or dephased anchor

Assume the product inputs, gates and readout of each conditional candidate respect translation by one head, as in the original circuit theorem. For $p$ native cost layers, put $a=\lfloor k/(p+1)\rfloor$. The earlier independent-cone bound for a single frozen history gives probability at most $2^{1-a[1-H_2(\epsilon)]}$ of lying within $\epsilon k$ informed edits of the two alternating words, for any fixed $\epsilon<1/2$. Averaging over an incoherent mixture of histories preserves this bound. The target mass on those two words tends to one, so the full moment for $T$ candidates is at least $(1-o(1))2^{a[1-H_2(\epsilon)]-1}/T$. If $p=o(k/\log k)$ this exceeds every polynomial for polynomial $T$. For $p=o(k)$ and $T=1$ it diverges. The window construction gives the corresponding upper depth orders for both costs. With a coherent anchor, summing interfering histories uses an extra factor exponential in $p$ in the available lower estimate; the window construction also belongs to that larger model. [Coherent depth bound and the linear-depth upper comparator](alternating-heads-in-native-phase-circuits.md)

All results concern this connected, explicitly satisfiable cycle. The exact sampler with a success flag has the known full target score. The pointwise bound for a single unconditioned candidate does not require computing its normalized score.
