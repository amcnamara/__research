# Sparse extensions preserve deterministic promise quantum simulation

Let \(B\) be a classical oracle. Suppose every promise problem in \(\mathrm{PromiseBQP}^B\) has a total deterministic polynomial-time separator with access to \(B\). For every polynomially sparse classical oracle \(G\), every problem in \(\mathrm{PromiseBQP}^{B\oplus G}\) then has a deterministic polynomial-time separator with access to \(B\oplus G\). Here \(B\oplus G\) is a tagged join and the quantum computation may query its tags coherently. The conclusion preserves the **promise-level** hypothesis under arbitrary sparse extensions.

The relevant finite algorithm needs only approximate probabilities of measurements on the known reference circuit. In particular it keeps the sharp sparse membership-read costs for a state or a specified measurement. This removes exact ranking of exponentially many quantum weights from the uniform construction. [Finite proxy bounds and their sharpness](deterministic-proxies-for-a-sparse-quantum-oracle.md)

## Two observable prefix masses

Consider a specified reference circuit that substitutes a list \(D\subseteq G\) for the sparse tag. Encode the possible true-query addresses in \(\ell\) bits, including any length information. Let \(q\ge1\) be the number of oracle gates and let \(s\) bound the number of nonzero addresses in range. For a state approximation use the forward weights. For the Euclidean error of the vector of ordinary output probabilities, also use the adjoints of the measured output projectors. With \(w_x\) as in the finite theorem, put
\[
    W_0=q,\quad T=\epsilon^2/(4q)\quad\text{for the state};\qquad
    W_0=2q,\quad T=\epsilon/(2+8q)\quad\text{for the output probabilities}.
\]
The total weight is at most \(W_0\). In either case \(\sum_{x\in G\setminus D}w_x\le T\) suffices.

For any address prefix \(p\), a polynomial-size \(B\)-oracle reference experiment measures its total weight divided by a known number at most \(4q\). Use \(\bar q\), the least power of two at least \(q\), choose a uniform time slot \(j<\bar q\), and count a dummy slot \(j\ge q\) as zero. For forward weights, run to just before query \(j\), then measure whether the sparse query tag and the address prefix match. The probability is \(\bar q^{-1}\sum_{x\succeq p,j}\|P_x f_j\|^2\).

For the adjoints, first run the reference circuit to completion on the same input. Measure its specified output in the computational basis, retaining the unmeasured system. Reverse the reference suffix to just after query \(j\) and then measure the address predicate. Averaging over the output \(t\) weights the unnormalized branch \(V_j^\dagger\Pi_t v\) exactly by its squared norm. This realizes \(\bar q^{-1}\sum_{x\succeq p,j,t}\|P_x V_j^\dagger\Pi_t v\|^2\) without any postselection. A fair choice of forward or adjoint experiment gives denominator \(2\bar q\) for their sum. Controlled gates and inverse known-oracle calls have polynomial implementations.

The hypothesis supplies deterministic estimates for every one of these circuit probabilities at any inverse-polynomial additive error. Indeed the usual circuit-threshold promise with an inverse-polynomial gap is in \(\mathrm{PromiseBQP}^B\) by repetition. Form a grid of thresholds at one quarter the target tolerance, use its total P separator on all grid positions, and take the largest accepted threshold or zero. The answers outside the gap force the result into the desired interval regardless of the separator's choices inside the gap. The grid construction is deterministic on every circuit. A unary inverse tolerance makes this one uniform promise problem.

## A lower approximation to the sorted weights

Set \(\delta=T/(8s)\) for \(s>0\). Estimate the unnormalized weight of the root and recursively its binary prefixes to additive error \(\delta\). Prune any prefix whose estimate is at most \(2\delta\). Each such prefix has actual mass at most \(3\delta\). Each extended prefix has true mass greater than \(\delta\), so at most \(W_0/\delta\) per level can be extended. At a retained leaf set \(\widehat w_x=\widetilde w_x-\delta\), and set every other approximate leaf weight to zero. Then
\[
        0\le\widehat w_x\le w_x,\qquad 0\le w_x-\widehat w_x\le3\delta
\]
at every address. Only polynomially many positive lower weights are stored. Previously queried zero sites can be dropped from the list. [Approximate-prefix and restart algorithms](../experiments/prefix_masses_for_sparse_quantum_simulation.py)

In each epoch apply the prefix-density restart rule to these lower weights with multiplier \(L=\lceil2W_0/T\rceil\). It suffices to inspect their positive support. On its final pass the rule gives \(\sum_{x\in G\setminus D}\widehat w_x\le W_0/L\). The sum of the errors on the at most \(s\) remaining ones is at most \(3s\delta\). Their total true weight is less than \(T\). The returned list can therefore be used as an oracle-free replacement for the sparse tag in the reference circuit. The number of reads to the true sparse oracle is at most \(2Ls\), and at most \(s+1\) polynomial-time prefix enumerations are needed. Zero possible ones or zero actual queries require no discovery.

This proves the promise-class inclusion. For a given input, a fixed polynomial time bound on the quantum verifier bounds the address length. A per-length sparsity bound gives a polynomial \(s\) after summing over those lengths. A fixed bound for the chosen sparse oracle may be built into the simulator. Approximate the acceptance probability of the returned reference circuit once more using the base separator. For example approximation error \(1/32\) in the reference and \(1/32\) in the final probability evaluation preserve a \(1/3\)-versus-\(2/3\) decision gap. The result is a total deterministic algorithm on all input strings.

The base premise can equivalently be stated as deterministic additive evaluation of every \(B\)-oracle quantum circuit at inverse-polynomial precision. The threshold argument gives that evaluator from separators, and a fixed constant accuracy supplies separators by thresholding. Taking \(B=\mathrm{TQBF}\) satisfies the premise. A polynomial-space path simulation evaluates a finite Hadamard/Toffoli circuit with coherent TQBF gates, computing each TQBF answer in polynomial space on the path. The gate set suffices for bounded-error quantum computation, and deterministic polynomial space equals \(\mathrm P^{\mathrm{TQBF}}\). [Shi, universality of real gates](https://arxiv.org/abs/quant-ph/0205115) · [Aharonov, Hadamard and Toffoli universality](https://arxiv.org/abs/quant-ph/0301040)

## A uniform quantum learner using classical queries to the sparse tag

There is also a bounded-error procedure without the deterministic base premise. It has coherent access to \(B\) and may evaluate the known list \(D\) inside its reference circuit. In either of the prefix experiments, measure and return the entire address, taking dummy times or other tags as null. For normalization \(W=\bar q\) or \(2\bar q\), the probability of sampling an additional true one is exactly \(\sum_{x\in G\setminus D}w_x/W\). Check an observed address by an ordinary classical query. Add a verified new one and restart.

If \(n=\lceil(W/T)\ln((s+1)/\zeta)\rceil\) independent draws in an epoch reveal no new one, stop with its reference. Conditional on the preceding transcript, an epoch with discrepancy mass greater than \(T\) has probability at most \(\exp(-nT/W)\) of stopping. A union bound over at most \(s+1\) epochs gives a valid final reference with probability at least \(1-\zeta\). This uses at most \((s+1)n\) draws, with polynomial circuit overhead per draw. It does not select a distinguished reference list, a property used by the total-language conclusions for canonical estimates.

## Reproduction

    python3 -B experiments/check_prefix_masses_for_sparse_quantum_simulation.py

The checker measures the actual forward and dephased reverse experiments, injects errors of both signs at prefix thresholds, tests recovery with exponentially many implicitly absent leaves, and checks stopping probabilities under adaptive discoveries. [Finite controls](../experiments/check_prefix_masses_for_sparse_quantum_simulation.py)
