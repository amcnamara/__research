# When a shorter question finds a real error on the same clock

**CLOCK remains open.** Consider a proposed permanent interval of the [waiting verifier](one-fixed-verifier-that-waits-for-an-actual-error.md#exactly-where-progress-could-stop). A program that survives this test must **reject** every member of some explicit large families. For every sufficiently large size it must also defeat every short indexed proof of even one of those rejections. Here a proof can use relations between live bits without producing their values. I do not know how to force such a proof for a general ordinary program.

The operation gained is to check a proposed rejection with one call to the **opposing program itself**, at a smaller input length. The call comes with no correctness promise. Either a valid certificate works, or that call gives an actual discrepancy. In particular, an erroneous auxiliary answer can be the only error among the inputs used. An ordinary parity program below realizes both outcomes.

## What has to fit

Fix an interval starting at $a$ with index $i$, program $p$, header $h$ and exponent $k$. Write

```math
E=i+8,\qquad C=Ek,\qquad
N=m^E,\qquad X(y)=h0^{N-|h|-m}y,\quad |y|=m.
```

Apply $X$ at **the length of its own argument**, including on shorter calls. On these inputs the truth bit is $`U(y)`$ and the prediction is $`D_h(X(y))`$, with timeout rejection after $`(N+2)^k`$ steps. All the inputs we will compare have length at least $a$. We work with the frozen predicate. The argument from the [original schedule](one-fixed-verifier-that-waits-for-an-actual-error.md#advance-only-after-finding-a-real-disagreement) is needed only at the end.

Fix any rational $`0\lt\delta\lt 1/C`$ and let $`b=\lfloor m^\delta\rfloor`$. The budget $b$ is in bits of description. All constants in the two programs below can depend on the already specified column. They are ordinary input codes to the same universal verifier. Nothing is added to that verifier or to its exponent six.

Choose a fixed nondeterministic program $G$ which gets a string $z$ containing a copy of its program text, a binary value $m$, format parameters and optional data. Give it $`t=m-|\widehat G|-|\widehat z|`$ steps by using

```math
y=\widehat G\,\widehat z\,1^t .
```

Here $`\widehat v=1^{|v|}0v`$. We supply the genuine text in $z$ when choosing our inputs. This needs no calculation of a fixed point. The payload described to $G$ includes the second occurrence of the text. The constant can be large. In particular $G$ may have $p$ compiled into it, with separate work tapes and a counter. For all large $m$ the encodings below have $`t=m-o(m)`$.

The following two modes suffice.

* **One word.** All of $z$ is fixed by the program texts and binary parameters of total length $`O(\log m)`$. It is possible to choose one allowed set of parameters, then study the actual computation on that word alone.
* **A family.** Include two consecutive copies of a string of $`8b^2`$ free bits. This still costs $`o(m)`$ since $`C\ge8`$. Check equality. With the other parameters fixed, $G$ treats the data as variables shared between the two copies, and never uses their values in its decision. Thus its existential answer is common to the entire family. We may restrict the proof to one member specified by an additional small circuit giving its bits, or prove rejection for the whole family. In the latter case take the all-zero member for the conclusion.

## Local proofs on the actual input

Use a tableau for the ordinary program on the **full** $`X(y)`$. It is enough to describe the following proof format.

1. Give Boolean names to the state, head marks, symbols and read symbols through the last clocked transition. Halting states persist. Use one name for the final acceptance bit. The initial tape, the equation at each marked read, the finite control and the update of a cell from its neighbors and the common read and state bits give local Boolean equations. Tape ranges out to the input length plus the whole time bound suffice. The zero gap is explicit. A cell index in the payload can be classified from the binary parameters by arithmetic on $`O(\log m)`$ bits. A free cell refers to the appropriate data bit. If we selected a member, the equation for that data bit uses its generating circuit. All equations hold on the genuine run and determine it by induction. Arbitrary oracle-answer bits have no corresponding ordinary local equations.
2. A line can assert such an equation, a tautology, or any Boolean consequence of at most a fixed number of earlier lines. Use at least three premises where needed. Each assertion is a small Boolean circuit on named bits. Any failed implication has a finite assignment to just the named bits on those lines. The last assertion must say that the actual acceptance bit is zero.
3. A binary circuit describes the lines by their indices. The total description, including any data selector, is at most $b$ bits. An explicit index width, output format, last index, and earlier-line pointers are included. Use fixed-width fields and ignore unused slots after checking the syntax. Widths are at most $b$. The number of lines can be exponential in the description size. Local correctness implies rejection by induction on the line index under the genuine execution. This needs no efficient way of computing the valuation.

A program $F$ accepts exactly if the proposed description has a defect. It can guess one index, evaluate the line circuit there and on its indicated parents, check syntax, the last assertion, a purported equation or a failed Boolean implication. It also checks global format conditions and the input description. On a malformed description it can report failure directly. All fields used to regenerate the target input are supplied by $G$, independently of the guess.

For clarity on the time charge, a bounded-fan-in circuit with explicit backward wires can be evaluated nondeterministically in quasilinear time in its encoding on a fixed multitape machine. Guess the value written at each gate and the values on its input wires. Check the gate tables and sort copies of the records by the source wire identifier. Each read must agree with the unique defining value. Check equal names in the putative counterassignment the same way. Merges on successive pairs of runs use a fixed number of tapes and a logarithmic number of passes. Each field is explicit or generated with a polylogarithmic overhead per bit. The local indices and the arithmetic for a tableau equation use polynomial time in $`\log m`$. An acyclic circuit has only its real evaluation satisfying these checks. Thus the entire test fits, with room for its input, into a payload

```math
v=\widehat F\,\widehat w\,1^{t'},\qquad
r=|v|=O\big((b+\log m)\log^d(m+2)\big)
```

for some fixed $d$. Take a common sufficiently large such $r$ growing with $m$, using the spare positions for $`1^{t'}`$. Here $w$ includes the proof, the binary parameters and the texts needed to address the main word. It does not contain the long data or the entire main word. $F$ need only evaluate a constant number of indexed lines. In particular it need never execute $p$ or simulate $G$.

The program $G$ guesses a description and accepts precisely on **rejection** by $p$ on $`X(v)`$. Its tape writing and the full clocked call, including a binary step counter, take

```math
O\big((r^E+2)^k\log(m+2)\big)
   =m^{\delta C+o(1)}=o(m).
```

It can also check the repeated data and its parameters in $`O((b^2+1)\log^{O(1)}(m+2))=o(m)`$. This fits the unary allowance. At either scale the [outer verifier](one-fixed-verifier-that-waits-for-an-actual-error.md#local-acceptance-on-a-frozen-interval) still performs its own linear-time test in the respective **padded** length. The inequalities $`a\le r^E\lt m^E`$ and the header room hold for all sufficiently large $m$.

## Extracting the error

Let $`z_*`$ range over the main family, write $`M(z_*)`$ for its full words and $`L(c)`$ for the shorter word generated from a candidate $c$. With $V$ denoting frozen truth, the preceding construction gives

```math
\begin{aligned}
V(M(z_*))=1 &\ \Longleftrightarrow\ \exists c\quad D_h(L(c))=0,\\[0pt]
V(L(c))=0 &\ \Longrightarrow\ D_h(M(z(c)))=0
\end{aligned}
```

for the member $`z(c)`$ chosen by a correct proof. The second implication concerns the **program's output**. It follows from local proof soundness without assuming the program solves anything.

* Given a valid proof $c$, run the one lower test. A positive prediction there is a false positive. Otherwise $G$ has an accepting branch and the selected main input is a false negative. This identifies a real error without searching for a witness to the opposite prediction.
* If any main prediction is positive, either that input is already wrong or $G$ has an accepting guess. For such a guess, a real defect is a mistake at its lower input. Without a defect, the first case applies. Locating a guess by exhaustive search is allowed for the observer, and has no place in the verifier clock.

Consequently, in a permanent interval every main member is rejected and there is **no** valid proof within budget. The bounded observer eventually detects any discrepancy at a fixed length if the interval persists. We do not infer that earlier short intervals were long enough to reach these tests.

The idea of checking a circuit for a computation history by searching for an erroneous position is established. See [Williams, CSL 2015, section 2.1, page 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol041-csl2015/LIPIcs.CSL.2015.14/LIPIcs.CSL.2015.14.pdf#page=6). [Krajíček, Implicit proofs, Definition 1.1](https://www2.karlin.mff.cuni.cz/~krajicek/implicit.pdf) couples a line generator with an explicit proof of its correctness. Here the smaller call to the same opponent replaces the correctness proof. The alternative to correctness in this application is an actual error on the **same frozen column**. Neither source ensures a short proof on the particular inputs. Priority beyond these comparisons is open.

## A live accumulator on which giving the values costs more

Use an ordinary one-pass program with $`k=1`$. It XORs the input bits into a state bit and decides by this bit at the first blank. The $`N+1`$ steps fit. It accepts on one parity and rejects on the other. We may use its transition equations directly. Equivalently introduce one line per step for the deterministic head position, followed by the bit update. These head assertions follow from the initial location and the next-cell shift. One may use a read-only input tape in the ordinary tableau, or derive cell persistence from the read-only transitions. The running state needs one parity bit before reaching the first blank. The final blank freezes the answer.

Use the repeated-data mode with $`R=8b^2`$ free bits and an adjustable bit in $z$ that makes the full input even. Include an independent mode bit specifying the parity of every lower word. One ignored bit in $w$ suffices to realize this choice. Compute it on the actual encoding, including $h$ and the unary time. Its value has no effect on the genuine defect test. The program $G$ computes this bit without knowing the lower prediction. The two modes and the main correcting bit have fixed positions and lengths.

Write $`s_j`$ for parity after $j$ steps and $`d_0`$ for the number of cells before the first copy. All prefix bits up to $`d_0`$ are specified, including long constant runs. Their parities are computable at a supplied index in time polynomial in $`\log m`$ by counting the segments. Let $`c=s_{d_0}`$. For $`0\le j\le R`$ use the assertions

```math
s_{d_0+j}\oplus s_{d_0+R+j}\oplus s_{d_0+R}=c .
```

At zero this is the known prefix parity. Combine the previous assertion with the two step equations reading the same data bit. At $R$ the duplicated terms cancel again, leaving the parity after both copies. Finish the fixed suffix in the same fashion as the prefix. This derivation uses the same rules even if no data bit is known. Interleave equation lines before their uses. All indices, names and assertions in this schedule are generated by arithmetic and comparisons on $`O(\log m)`$ bits using the fixed pieces, without a scan of the gap or of the free bits. Ordinary Boolean circuits of size polynomial in $`\log m`$ implement this calculation, including the conversion from a line index to its region and pointers. They fit $b$ eventually.

With even lower words, the program rejects the valid lower question. Every main word is then a real error. With odd lower words every main prediction is correct, since no guessed proof passes. The valid proof gives a **shorter** false positive. Both outcomes occur for the same program on its actual column.

Here is a cost comparison on exactly the repeated data. A forward calculation that records a separate value for every necessary state bit has to carry the whole accumulator chain. The XOR update with a given input is a bijection on the old bit. Without a relation between different updates, dropping a predecessor leaves both values possible. Even granting an index of $b$ advice bits depending arbitrarily on the data and $b$ adaptive probes of raw input cells per requested history bit, at most a fraction

```math
2^{-\lceil b/2\rceil}
```

of the data strings can give a correct history to a fixed such decoder. To see this, fix an advice string and ask for the $`2b`$ prefix parities at the ends of successive blocks of $`4b`$ bits in the first copy. They determine all the block parities. A transcript reads at most $`2b^2`$ different data bits even if it uses the second copy. At most $`\lfloor b/2\rfloor`$ blocks are completely read. On each transcript the unread bits remain independent and fair under uniform data, since we fixed the advice **before** taking the probability and did not condition on its being appropriate. Thus the remaining block parities are independent fair bits. Sum this bound over the $`2^b`$ possible advice strings. This argument also covers a circuit description supplied as the advice with a fixed simulator and indexed reads.

Grant the prefix-parity lower bound of [Gál and Miltersen, Theorem 3](https://dodona.be/nl/exercises/241382809/media/gal2003.pdf#page=8). The explicit transcript estimate is included to compare the fraction of words admitting a value description with the same words covered by one proof of a relation. This is a pointwise comparison. The simple all-zero data member alone would already make a bad parity predictor easy to expose. There is no lower bound here on a verifier choosing its favorite input.

## Limits and reproducible checks

The non-oracle step is using **all** the local axioms as a faithful specification of the program. For a private transition bit the claimed value cannot be certified by reading an ordinary fixed gate table. Even the simulation of an arbitrary long oracle address in the lower defect question would have to pay for writing that address. The [private accumulator](one-verifier-against-every-padded-polynomial-clock.md#why-replaying-a-trace-fails) survives. No payload rate was prescribed before the choice of an oracle.

The immediate failure mode of this method is concrete. On the compressed bit interface all main predictions can be zero and all candidates can have genuine defects, with each lower prediction correct. All equations of the interface then hold. This is a consistent **bit pattern**. We have no ordinary decider for $U$ realizing it. To rule it out one needs a valid proof on some actual rejected input or a different reason why a predictor must err. Counting the number of different short programs cannot supply the required proof.

* [Lean extraction](../lean/FrozenColumnDefect.lean) at `d7ed76a28` proves `rejection` from the local consequence rule, `locate` for a supplied proof and `force` for either trigger, including multiple tests and a selected member different from the first positive prediction. Clean Lean 4.19 with trust zero reported only standard axioms. The machine encoding, timing, rule implementation and parity comparison are handwritten.
* [Executable checks](../experiments/check_smaller_defects_on_the_frozen_column.py) at `1ef400747` enumerate $`71{,}643`$ compatible joint response patterns, including $867$ with no trigger and no disagreement. Among the triggered cases, $`6{,}054`$ have errors only below. The short program tags give $`1{,}112`$ encoded main words with $`30{,}224`$ checks of selected lines and deliberate mutations. There are eight examples of each error location. A reduced exponent permits a complete $`6{,}400`$-cell comparison on each of $16$ data words. The adaptive transcript counts at one and two advice bits are $`128/256`$ and $`1073741824/4294967296`$ summed over advice, with possible overlaps. The $192$ arithmetic checks use a sample polylogarithmic overhead. These are separate controls. The tags stand for programs, and the small examples do not claim to fit a literal compiled lower simulation into the miniature main time.

```sh
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/FrozenColumnDefect.lean
python3 -B experiments/check_smaller_defects_on_the_frozen_column.py
```
