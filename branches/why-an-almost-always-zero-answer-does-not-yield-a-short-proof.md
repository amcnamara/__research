# Why a zero truth table need not give a short proof on the actual program

**Unconditional comparison on ordinary CLOCK inputs.** On the [adaptive signed test](reading-the-actual-input-at-every-line-of-a-clock-proof.md) an ordinary opponent can have the following properties simultaneously, for every sufficiently large raw length.

* The true main answers are **all zero**. Every selected shorter answer is correct.
* The probability of **any** error on a uniform mask is exponentially small in the description budget $b$. A deterministic choice of the mask finds a genuine false positive in polynomial time.
* The fraction of masks on which any short proof excludes even a single signed pattern of the actual predictions is exponentially small in $b$, including when all the predictions are correct. One proof can read new input bits on every line.

Replacing this opponent by one which simply returns zero on the main questions preserves their whole truth table. There is now a common proof for **every** mask and a genuine error on a shorter question. No complexity collapse is assumed in either case. The header and hence the physical column change with the opponent. Both examples concern the indicated test inputs. Neither program solves the whole frozen predicate.

## The two actual programs

Use the binary map $g$, proof access, time charges, $L$ mask bits and $b$ proposal bits of the [preceding test](reading-the-actual-input-at-every-line-of-a-clock-proof.md#actual-inputs-and-timing). Make the following layout choices.

1. Use $`n=\lfloor b/8\rfloor`$ labels in place of $`\lfloor\sqrt b\rfloor`$. Label fields have a common width. The cost to name a run is $`O(\log b)`$, the same as before. Reserve the first proposal bit as the enable bit. Write the pattern next, with pairs $00$, $01$, $10$ for star, zero, one respectively. A zero enable bit or any $11$ pair disables the offer. There is room for an indexed proof in the remaining $`b-1-2n`$ bits. In particular a constant program and $`\log^{O(1)}m`$ bits for its layout fit.
2. On an enabled pattern use the same completion $`v(c)`$ as in the [two-level test](which-signed-response-patterns-a-frozen-program-must-hide.md#same-inputs-and-proof-budget). Fill stars with zero and use the first star, when present, to enforce even parity. Return the zero vector on disabled patterns. A completion is nonzero precisely when the pattern is enabled and requires some one. This test reads just the pattern fields, independently of the remaining proof syntax.
3. Use the doubled main mask and $10$ delimiter as before. Supply $b$, the read budget $w$, $n$ and the label in the fixed main metadata. Start the auxiliary program's inner data by $01$. This is distinct from either possible initial main pair. The main machine still submits just $`c=g(x)`$ for validation at mask $x$ and emits its completion only on rejection of the shorter question. A disabled offer has zero completion regardless of the shorter prediction. Include the corresponding shorter input in the comparison even if it is skipped.

The **first opponent** strips its own two header fields, skips the zeros to a nonempty encoded program, then uses the two self-delimiting fields to find the first pair in the inner data. On a shorter question it always returns one. On a main question it decodes the supplied metadata and computes $`c=g(x)`$ by the public matrix algorithm. It returns the bit of $`v(c)`$ at the requested label. It never reads a proof from outside the physical input. In particular, it does not know whether any proposed inference is correct.

These operations require only a fixed deterministic program. They take a constant number of scans of the padded gap and at most $`L^3\log^{O(1)}m=o(m)`$ further operations on the specified family, by the previous construction. Take clock exponent two. After specifying this program, at each occurrence with $`C=2(i+8)`$ choose the positive exponents of $b$ and $w$ with $`(\delta+\eta)C\lt1`$ as before. The program simply uses the printed parameters. Both raw lengths grow, and the header, unary instructions and full shorter clock all fit. The labels and tests use the original fixed $U$ and ordinary transition equations for this very program.

The **second opponent** uses the same initial parsing and returns one precisely at the shorter tag, skipping all main computation. Take the same clock exponent and repeat the construction for its own header.

## Where the error is

For the first opponent, the answer vector to the actual main executions at $x$ is exactly $`v(g(x))`$. Every selected proposal has a defect. Otherwise it would exclude that vector despite the vector satisfying all its specified bits. The argument is local proof soundness on the actual runs, including timeout. Hence every selected shorter answer really is one. The entire main truth table is zero by the definition of the main program.

The selector has full row rank. Its $b$ output bits are uniform for uniform $x$. Counting the enabled patterns and subtracting those with no specified one gives the exact fraction of faulty masks,

```math
\frac{3^n-2^n}{2\cdot4^n}.
```

This is optimal among responses that answer one below and meet every enabled selected pattern above. Every enabled pattern requiring one forces an error for any such policy. This comparison imposes **no** lower bound on a program that actually uses information about the proof.

To find an error deterministically choose the enabled fully specified pattern $`(1,0,\ldots,0)`$, set the remaining fields to zero, and solve $`g(x)=c`$ by binary elimination. Use that mask with the first label. Even an ill-formed proof field suffices. Building the full physical input at length $`m^{i+8}`$ and verifying the program's reply are polynomial for this fixed occurrence. The search does not need random trials at the displayed rate.

For the second opponent every main prediction and every main truth is zero. Its initial tag scan gives one proof excluding a one on the first label, for all masks. The tag is read as equality of the first two physical bits. The line generator can query the corresponding one raw mask bit to print both input facts. Scanning the gap and the fixed unary fields, propagating the marked head and then the rejecting halt use the [explicit schedules](which-signed-response-patterns-a-frozen-program-must-hide.md#deriving-even-parity-without-evaluating-the-solver). Unread symbols need no premise. The text and binary time counters give $`\log^{O(1)}m`$ bits of description and at most a constant number of probes per line. Use this real proof as $c$. At every solution of $`g(x)=c`$ the shorter question is a false positive. This gives at least $`2^{L-b}`$ faulty masks, and again elimination locates one.

## Why almost all correct zeros can still lack short exclusions

For the first program fix **any** proposal $c$, including unselected ones. The [validity restriction and rank calculation](reading-the-actual-input-at-every-line-of-a-clock-proof.md#the-simultaneous-count) still use $`p=1/(20W)`$ and $`W=4w+1`$. On a good restriction every accepting leaf for validity would retain all $b$ selector outputs. In particular some mask there would select $c$. This is impossible by the selected defect argument. Thus no good restriction has an accepting leaf. The probability that any proposal is valid at a uniform mask is at most

```math
2^b\exp(-pL/64)+2^b4^{-\lceil pL/32\rceil}
\ \le\ 2^{1-pL/128}.
```

There is **no** charge for the faulty masks in this application. Even on those masks the selected proposal cannot be valid. Since $`pL/128\ge 12b`$ and the correct masks have probability at least one half, conditioning on agreement changes this upper bound by at most a factor two.

This defeats an inference from an extremely simple main truth function and overwhelming agreement to a short proof on many actual inputs. The surrogate guarantees still permit the rare false positives explicitly located above. The unresolved operation for CLOCK is to force at least one such error or an actual lower error for an unrestricted program. There is no assumption that every opponent responds by completing a pattern.

## Checks

[Four Lean statements](../lean/RareFrozenResponse.lean) at `3352728d4` prove the selected defect and exact error event, the absence of a full valid face hitting the code, the restricted optimality and the effect of the constant-zero switch. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reported no axioms. The program implementation, probability bounds and uniform construction of the conflicting proof are hand arguments.

The [finite comparison](../experiments/check_rare_errors_on_both_frozen_questions.py) passed in a clean signed archive at `4c5a9e1e6`. On 4,096 masks it found 640 upper and zero lower errors for the first program versus zero upper and 94 lower errors for the second. In a small proof catalogue 126 and 4,096 masks respectively admitted an exclusion. That miniature comparison uses short tags, a reduced padding exponent, eight selector bits, two labels, and a catalogue consisting of a constant return or gate evaluation on cited values. It is separate from the asymptotic probability bound. All 9,840 patterns through eight labels had the minimum possible error under the stated strategy. On the larger binary selector, changing position one in zero-based numbering in an otherwise zero mask of length $`1{,}311{,}744`$ located the intended syndrome. The actual tag readers processed $`7{,}870{,}523`$ and $`6{,}558{,}776`$ raw bits there without materializing the long external padding.
