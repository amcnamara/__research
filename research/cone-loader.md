# Preparing the observer from ordinary input

A tape machine can evaluate a local device from the raw layout $x$ followed by the input delimiter. Give the compiler a timer that starts from that same layout and halts with its head at coordinate $t$. If the timer first halts after $m$ transitions, the compiled machine returns the device’s reading after $1+m+2+(t+1)(t+2)$ transitions. The timer can use its entire work tape, erase its input and return either Boolean value. Only its head coordinate supplies the deadline. [`compiler` and `raw_observer`](../PhysicalPnp/ConeLoader.lean)

## Using a folded tape

A physical square at position $j>0$ carries independent simulation slots for virtual positions $-j$ and $+j$. Before either slot is written, the negative side loads a blank mark and the positive side loads the original input mark at $j$. The machine marks the origin during its first transition and retains the original input mark whenever it writes a timer symbol. These two fields let the loader distinguish the special origin from ordinary sites and the input delimiter from a blank. Tape folding is a standard finite-track construction. The instruction table and coordinate-crossing identities here give its exact cost for this observer. [Folded slot and movement proofs](../PhysicalPnp/ConeLoaderFold.lean) · [Hopcroft and Ullman, section 6.5](https://www.cs.mun.ca/courses/cs4741/hopcroft-book.pdf)

When the timer finishes at $t$, the head moves one square right. It writes the sweep delimiter on the positive simulation slot at $t+1$, moves back, and starts on the negative simulation slot at $t$. That position represents $-t$. The next sweep sees precisely the virtual interval from $-t$ through $+t$. The origin rule handles $t=0$, when the two endpoints coincide. The finite transition table computes each untouched input label on its first read. A later write changes only the selected side of the folded square. Each virtual sweep transition takes one physical machine transition. [`virtual_write` and `folded_move`](../PhysicalPnp/ConeLoaderFold.lean) · [Sweep clock](tape-sweep.md)

All extra work symbols belong to one fixed finite alphabet. If the timer has $a$ work symbols and the sweep has $k$, the compiler numbers $8(4+a)(5+k)^2$ possible stored cell records. This accounts for both saved slots as well as the input, origin and timer tracks. The generic finite-table compiler interprets native input marks and proves step-for-step agreement with the repository’s numbered tape machine. [Cell numbering](../PhysicalPnp/ConeLoaderFold.lean) · [Finite-table implementation](../PhysicalPnp/ConeLoaderTable.lean)

## A clock that destroys its input

The calibration timer scans right, erases every bit and the delimiter, and halts at $|x|+1$. Theorem `eraser_result` proves its head position, halt value and every erased symbol. In the composite machine the observer still sees the original bits. Substituting this timer gives a concrete polynomial-time decider for every fixed local device observed at $|x|+1$. [Eraser and clocked decision proofs](../PhysicalPnp/ConeLoader.lean)

Across all 128 quiescent Boolean radius-one rules, both the erasing timer and a zero-deadline timer gave the expected answers on every word of lengths zero through four. This control inverted the origin bit, interpreted the delimiter as true, and loaded blank squares as false. All 7,936 executions still had live control on the preceding step. One small example uses a rule that keeps each site's state. The timer erases the initial true bit, then the observer recovers its original value.

```lean
import PhysicalPnp.ConeLoader
open PhysicalPnp PhysicalPnp.ConeLoader

def keepCenter : LocalDevice where
  State := Bool
  load _ mark := match mark with | .bit b => b | _ => false
  tick _ middle _ := middle
  read := id
  quiescent := rfl

#eval let M := compiler eraserClock keepCenter finTwoEquiv.symm
      decide ((M.run (M.initial [true,false] []) 26).control = .halt true)
```

For a general polynomial deadline $p$, a timer with running-time bound $b(n)$ gives the decider clock $1+b(n)+2+(p(n)+1)(p(n)+2)$. The polynomial timer implements bounded loops on the same tape, using the delimiter to find the public input length. Each polynomial and local device determine one finite machine for all input lengths. Together the constructions give $\mathrm{LocalP}=\mathrm P$ in the repository’s model. [Polynomial timers](../PhysicalPnp/UnaryClock.lean) · [Class comparison](../PhysicalPnp/ConeLoaderComparison.lean)


## Supplying a certificate

For verification, the raw tape contains $x$, the delimiter, and a binary word $w$. The timer still depends only on $|x|$. The folded simulation preserves each certificate bit along with the public data. At the deadline it agrees with the local verification rule on that exact pair, even if the certificate extends far beyond the observer's causal cone. The local NP definition quantifies over certificates with the same polynomial length bound as the tape definition. Conversely, the earlier relay construction turns any ordinary polynomial-time tape verifier into a local verifier. The two directions give $\mathrm{LocalNP}=\mathrm{NP}$ with the same yes-instances and the same bounded witness semantics. [Paired compiler and verification definitions](../PhysicalPnp/ConeLoaderVerifier.lean) · [Class comparison](../PhysicalPnp/ConeLoaderComparison.lean)

An additional 13,440 executions compared the folded tape machine with the local verifier across all 128 quiescent Boolean rules, public words through length three, and certificates through length two. A copy-right rule at deadline $|x|+1$ could distinguish an empty certificate from one beginning in zero. With public input $10$ and a loader that marks precisely zero bits, the certificate words $\epsilon,0,1,01$ produced false, true, false, true.

Consequently P = NP is equivalent to equality of the two local classes. Its negation is equivalent to an NP language for which every fixed finite one-dimensional device and every polynomial deadline fails on at least one ordinary input. A separation would require exhibiting a language with that lower bound. [Exact lower-bound statement](../PhysicalPnp/ConeLoaderComparison.lean)
