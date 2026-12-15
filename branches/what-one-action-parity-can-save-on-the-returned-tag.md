# What one action parity can save on the returned tag

Use the [external helper on the restored exchange](the-price-of-reading-an-external-cubic-reference.md#the-true-reference-of-the-restored-swap) in either direction at mask 641. All feedback goes first. The product of forward dimensions is six. Keep arbitrary prior pure entanglement, all work, and the untouched exterior $`E_0`$ purifying the two parties. Charge a delivery of $M$ to a party holding $Z$ at $`I(E_0:M\mid Z)/2`$ bits. Require correct mass $`1/2`$, zero wrong answers and optimal total forward charge $`7/4`$ bits.

Allow the helper after feedback to depend on **one nonzero parity** of the five-bit active action at fixed control and refined payload, as specified below. Then the reverse charge satisfies
```math
 C_r\ge 2/5.
```
If the nonzero eigenvalues of the physical marginal just after feedback have largest-to-smallest ratio $`\kappa\lt5`$ at each fixed control, then
```math
                            C_r\ge1/2 . \qquad (1)
```
The [full tag return](the-price-of-reading-an-external-cubic-reference.md#one-feedback-qubit) attains (1) with a flat marginal on its support and a maximally entangled prior. The ratio includes all physical work and resources at this cut. An unused nonuniform resource can enlarge the ratio. The first bound has no spectral assumption.

The [earlier half-bit argument](when-returning-the-cubic-tag-costs-half-a-bit.md) assumes complete independence from the active action. Here the two active helper states can be different and need not commute with each other or the blank. The remaining interval for unrestricted spectra is $`[0.4,0.5]`$. These bounds address only the diagnostic with external access to the receiver references. No helper is supplied in the line problem.

## Three actual helper states

Grant the [refined flags and equality argument](when-returning-the-cubic-tag-costs-half-a-bit.md#the-refined-flags). The physical control $h$ and Bell phase $i$ are independent fair bits. The blank occurs at $`a=h\oplus i=0`$ and the active letter $x$ is uniform on 32 values at $`a=1`$. The output has to be the blank or exactly $x$, respectively. At a fixed $h$ the mixed payload orientation splits into sixteen equiprobable Bell vectors, indexed by Paulis. Compare each with the unique pure orientation. Equivalently draw an independent uniform Pauli $P$ also on the pure branch and ignore it there. These refinements are only for analyzing the actual purification.

Keep an extra physical copy of $h$ as in that argument. Both directions' fees can only decrease by conditioning and the helper state is unchanged. Combine the transfers in each direction, deferring the helper's processing of the returns. Write $B$ for the physical side after feedback. At fixed $`h,P`$, take the paired post-feedback kets
```math
                  b,\qquad f_x=Z D_x b ,
                  \qquad D_x|y\rangle=(-1)^{x^\top y}|y\rangle
```
from [the physical sign comparison](when-returning-the-cubic-tag-costs-half-a-bit.md#a-pair-of-helper-states), with $`Z,D_x`$ commuting helper involutions. In particular $Z$ includes the actual local cubic factor, tag, appropriate pad and chosen Pauli. The marginal $`\theta`$ on $B$ is the same throughout and depends only on $h$. If the control was not originally kept, the ratio hypothesis is on the physical system at fixed $h$, unchanged by adding its fixed copy.

Fix a subgroup $H$ of 16 translations in the action group. The hypothesis is that the helper density on $`f_x`$ depends only on the coset of $H$. The proof allows the choice of subgroup at each fixed comparison. Write $`\sigma`$ for the helper density on $b$ and $`\sigma_c`$ for one of the two active densities. With $`x_c`$ a representative and $`U_c=ZD_{x_c}`$,
```math
          \sigma_c=U_c\sigma U_c^\dagger,\qquad
          [D_v,\sigma]=[D_v,\sigma_c]=0\quad(v\in H).
```
Commutation for the blank follows by conjugating from the active state. No invariance under translation to the other coset is assumed.

Optimal forward cost still forces the retained helper channel $F$ to preserve the full refined Holevo information. Indeed the physical gain is at least $`7/2`$ unhalved, and the retained helper loss adds to that gain on the conditional pure ensemble. Thus by [Hayden, Jozsa, Petz and Winter v2, Theorem 3 and (9)](https://arxiv.org/pdf/quant-ph/0304007v2#page=4) there is a recovery fixing every actual helper density after $F$. We will apply [their Theorem 10 and appendix proof](https://arxiv.org/pdf/quant-ph/0304007v2#page=7) to a **pair** at a time. The recovery need not fix the translate of the blank by a parity-changing character.

## How much of the blank is shared?

Use the minimal sufficient algebra $`\mathcal A`$ of the pair $`\sigma,\sigma_c`$ on its joint support. As in [the two-block comparison](when-returning-the-cubic-tag-costs-half-a-bit.md#two-different-roles-for-the-active-block), this is the intersection of the adjoint fixed algebras of the channels preserving the pair. Its blocks are $`\mathcal B(J_j)\otimes I_{Q_j}`$. In each positive-weight block the densities factor as a state on $`J_j`$ times the common state $`\omega_j`$ on $`Q_j`$. The involution $`U_c`$ normalizes the algebra and permutes its blocks. Every $`D_v`$ with $`v\in H`$ acts only on the $`Q_j`$ factors.

Let $P$ in this section denote the central projection onto the union of the blocks having positive weight in **both** densities. It is invariant under $`U_c`$ since that involution exchanges the pair. Put
```math
                   p=\mathrm{Tr}(P\sigma)=\mathrm{Tr}(P\sigma_c).
```
By the Schmidt decomposition of $b$ there is a physical projection $E$ with $`E b=P b`$ since $P$ commutes with $`\sigma`$. It commutes with $`\theta`$ and has weight $p$. It implements the same filter $P$ on the coset $`x_c+H`$, since $P$ commutes with $`U_c D_v`$. We can take $E$ inside the support of $`\theta`$.

Consider 16 artificial blanks $`b_v=D_v b`$, $`v\in H`$, as well as the 32 real active kets. All have marginal $`\theta`$. Let the output states refer to $`BM`$ just after the common forward encoding and delivery.

* All active outputs have orthogonal supports. Every blank translate has support orthogonal to **all** the active outputs. Indeed $`D_v b`$ is obtained from $b$ by a receiver unitary since $`D_v`$ preserves $`\sigma`$. The same unitary takes $`f_x`$ to $`f_{x+v}`$ for every $x$, and it commutes with the encoding. Translate back and use exact decoding.
* The physical central projection for each pair block splits the blank outputs into orthogonal pieces. The outputs are block diagonal since the compressed sending channel to $M$ kills cross-block terms. This follows by dilating the recovery after $F$. Its isometry intertwines every matrix in $`\mathcal A`$, including the central projections, while the actual $M$ is retained as part of the environment. Thus it also acts as identity on the $`J_j`$ factor within each block. The same statements apply to the chosen active coset, with the block assignments permuted by $`U_c`$.
* On each shared block all 16 blank outputs are mutually orthogonal. In that block choose a Schmidt basis on $`J_j`$ for the conditional blank. Different positive directions are distinguished by orthogonal physical Schmidt registers. For each direction the remaining ket purifies $`\omega_j`$. Compare it with any positive direction of the active state in that block. One physical unitary takes the two purifications of $`\omega_j`$ into one another, and works for every translate since $`D_v`$ acts only on $`Q_j`$. Sending ignores the chosen $`J_j`$ direction. The active translates are perfectly distinguishable even after that filtering by the intertwining identity. Hence so are these blank translates. This argument can use a different comparison unitary for each block and direction, since the physical Schmidt records are orthogonal.

Thus a single measurement reads all 32 active letters, all 16 translated blanks on the shared part and one specified blank on the rest. In particular it reads the original blank perfectly. Apply [the pinching bound for arbitrary initial correlations](the-price-of-reading-an-external-cubic-reference.md#which-guessing-bound-applies) to the uniform list of 48. Its total success summed over the inputs is at most 36. Therefore
```math
                           33+15p\le36,\qquad p\le 1/5 . \qquad (2)
```

For the equal-prior binary pair the central measurement distinguishes the two possibilities except on the shared part, giving Holevo information at least $`1-p`$. Give the blank a fictitious fair coset choice independent of activation and condition this calculation on that choice. The chain rule for the full refined variable, including $h$, Pauli choice, coset and activation, lower bounds its Holevo information at the helper by the average binary information. The helper had zero information about these flags initially. Processing the exterior only to measure the flags gives $`2C_r\ge1-1/5`$. No physical prior or reference is changed.

## How much room remains for the other parity?

Suppose $`p\gt0`$. Put $`r=\mathrm{rank}(E)`$, and use $`\widehat E=E\otimes I_M`$. The 16 shared blank outputs and the 16 chosen active outputs restricted to $`\widehat E`$ have mutually orthogonal supports there. These are subspaces of their respective full supports by block diagonality. Each has physical marginal $`E\theta E`$ before normalization, with rank $r$. Tracing out $M$ multiplies rank by at most six. Thus in $`\widehat E`$ the remaining space has dimension $f$ with
```math
                       6 f\le 36r-32r=4r .
```
The other 16 active outputs $`\omega_x`$ live on pairwise orthogonal subspaces $`S_x`$. Their projections to $`\widehat E`$ land in this remaining space. No assertion of orthogonality **after** projecting them is needed.

Work on the support of $`\theta`$ and put $`L=\theta^{-1/2}\otimes I_M`$. Each $`\omega_x\le6\,\theta\otimes I_M`$ by pinching and its physical marginal is $`\theta`$. Denoting an orthogonal projection by $`\Pi`$, we obtain
```math
 r=\mathrm{Tr}(\widehat E L\omega_x L)
       \le 6\,\mathrm{Tr}(\widehat E\Pi_{LS_x}) .
```
Let $`t_{xi}`$ be the squared cosines with $`\widehat E`$, the nonzero eigenvalues of the compression of $`\widehat E`$ to $`S_x`$, padded with zeros to $f$ entries. Their sum over $`x,i`$ is at most $f$ because the original spaces are orthogonal. Whitening multiplies the ratio of the squared projected and perpendicular norms by at most $`\kappa`$, since $L$ commutes with $`\widehat E`$. For any nonzero vector in $`S_x`$ with projected fraction $t$, its image has fraction at most
```math
                     g(t)=\frac{\kappa t}{1+(\kappa-1)t}.
```
Mapping test subspaces bijectively by $L$ in the Rayleigh quotient min-max formula shows that each ordered squared cosine after whitening is at most $`g(t_{xi})`$. The count of nonzero entries is unchanged. Since $g$ is increasing and concave, $`f\gt0`$ and
```math
      16r\le 6\sum_{x,i}g(t_{xi})
                \le 6\cdot16 f\,g(1/16)
                \le 4\cdot16r\frac{\kappa}{\kappa+15}.
```
Thus $`\kappa\ge5`$. Below five both pair comparisons have zero shared weight. The preceding information argument proves (1). [Lean checks](../lean/WhiteningTheOtherParity.lean) verify the reverse charge, the tangent at $`1/16`$ and the finite threshold given these rank and overlap inequalities.

The tangent alone is tight. In $`\mathbb C^{16}\otimes\mathbb C^2`$ use 16 Walsh directions tensored with the full second space. Project onto the first coordinate times the second space, and multiply this range by $`\sqrt5`$. Each squared cosine moves from $`1/16`$ to $`1/4`$. This saturates the angular calculation for $`r=3,f=2`$. It supplies no code at equality.

## Partial disclosures on the printed signs

[The experiment](../experiments/whitening_the_other_parity_after_a_tag_return.py) uses all 31 nonzero parity vectors $v$, both orientations, both spare values and both controls. Rephase the physical tag by $h$, and replace the computational tag coordinate $k$ by $`k'`$ satisfying
```math
                  (-1)^{k'}=(-1)^k D(y,z)
```
on both halves of the paired word, where $D$ is the printed local cubic phase and $z$ the spare. The permutation used on the helper is independent of $h$. Pair word coordinates $`y,y+v`$, and apply Walsh transforms on the tag and the bit choosing the member of this pair at both ends. The two Fourier records then differ by
```math
               j=(a,a\,x^\top v).
```
This is verified also on the artificial idle translates for each translation in the kernel. The remaining paired coordinates carry only phases and have the same local marginal on every branch. The pad is left alone.

Keep the physical Fourier record $t$ and send a pure qubit program $`w_t`$. Given $j$ the helper's Fourier record $`s=t+j`$ is uniform. Write $`p_j=1/2,1/4,1/4`$ in order $`00,10,11`$. The exact reverse fee is
```math
           \frac18\sum_{s} H\left(\sum_j p_j |w_{s+j}\rangle\langle w_{s+j}|\right).
```
Indeed the physical side keeps the record and its conditional program is pure on tracing the opposite Fourier coordinate. Its sender conditional entropy is zero. The helper gains the displayed mixture entropy averaged over $s$. The untouched payload, word and pad marginals factor out of these entropy differences.

If the program depends only on the second bit of $t$ with overlap $c$, the blank and even states coincide. The sharp program costs $`0.405639062`$ bits, and $`c=0.8`$ costs $`0.188143096`$. Both fail (2). A four-program example has minimum pair commutator norm $`0.05956955`$, costs $`0.361548748`$ and has flat physical marginal. It also fails.

Mix the program of overlap $`c\lt1`$ with the exact tag program depending on the first bit of $t$, using a pure shared flag with probabilities $`1/8,7/8`$, retained at both ends. Each local density is block diagonal in the flag. At $`c=0.8`$ the reverse fee becomes $`0.461017887`$, with $`\kappa=7`$. Even here recovery for the **three actual states** exposes a contradiction. Their support projections $`P_0,P_e,P_o`$ for blank, even and odd belong to the three-state sufficient algebra, as is immediate from its state decomposition on the combined support. The projection $`P_0 P_e`$ selects the parity branch on blank and even. On odd,
```math
                   \frac{P_o-P_o P_e P_o}{1-c^2}
```
selects the same branch. Indeed the squared overlap with even is one on the full tag branch and $`c^2`$ on the other. These projections implement on each actual input the same physical flag selection. By intertwining, perfect decoding would survive that selection. The conditional blank and even helper states coincide and the translated 48-list argument applies with $`p=1`$, impossible. Keeping a shared switch in this way cannot hide a failing component.

The program checks 253952 Fourier blocks, the two actual reverse entropy differences, 1024 ordered squared cosines and the original 8192 full-return cases. The prior comparison included preservation of sufficient algebras, assisted zero-error discrimination and nonunitary dense coding. We grant the linked recovery, pinching and original readout calculations. The new restriction comes from the **unused** forward dimensions needed by the opposite parity, even though its filtered states may overlap. Interleaving, positive error and forward slack remain separate.
