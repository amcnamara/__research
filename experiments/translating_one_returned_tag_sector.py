"""Exact incoming charge on the restored exchange with the tag returned first.

Only the last comparison uses a right-turned orthogonal tag. The partial
returns retain a purification of every prepared qubit at the receiver.
"""
from math import log2, sqrt
import numpy as np
from transferring_the_word_reference_of_a_completed_exchange import (
    endpoint, feedback, real, phases, sender_code, close, adj, C, ent)


def H(R):
    return ent(np.linalg.eigvalsh(R))


def ordered_blocks():
    # On actual signs after h rephasing, test the physical tag jointly
    # with helper reference, also if the pad carries the old phase.
    F = np.array([[1., 1.], [1., -1.]])/sqrt(2)
    for h in range(2):
        for i in range(2):
            phase = np.diag([1., (-1)**i])/sqrt(2)
            raw = F@np.diag([1., (-1)**h])@phase@F
            close(raw, np.eye(2)[np.arange(2)^(h^i)]/sqrt(2))
            # Before tracing the physical pad, either sign yields the
            # same helper density. The payload check is in endpoint().
            close(phase@adj(phase), np.eye(2)/2)


def rho(P):
    return adj(P)@P


def program(P):
    # Rows are retained, columns sent. P[t] purifies the t-dependent program.
    # A y-controlled unitary changes their common computational frame.
    N = len(P[0])
    Q = np.array([rho(A) for A in P])
    A = (Q[0]+Q[1])/2
    chi = H(A)-(H(Q[0])+H(Q[1]))/2
    for y in range(32):
        z = np.exp(.13j*(1+y))
        U = np.array([[z, 1.], [-1., z.conjugate()]])/sqrt(2)
        W = P@U
        after = np.zeros((2*N, 2, 2), dtype=complex)
        # For each a retain t, its local environment, the return qubit
        # and the opposite tag s. Build the full mixture on all four.
        def vector(a):
            D = np.zeros_like(after)
            for t in range(2):
                D[N*t:N*(t+1), :, t^a] = W[t]/sqrt(2)
            return D
        v = np.stack([vector(a) for a in range(2)])/sqrt(2)
        def entropy(axes):
            # v also purifies the mixture in the first coordinate.
            ix = tuple(axes)+tuple(i for i in range(4) if i not in axes)
            Z = v.transpose(ix).reshape(np.prod([v.shape[i] for i in axes]), -1)
            return H(Z@adj(Z))
        reverse = (entropy([1, 2])-entropy([1])+entropy([2, 3])-entropy([3]))/2
        close(reverse, chi/2)
        # The sender can restore the common basis using the y reference.
        close(W@adj(U), P)
        for a in range(2):
            Qs = vector(a).transpose(2, 0, 1)
            close(2*np.array([rho(T) for T in Qs]), np.array([rho(W[s^a]) for s in range(2)]))
    print("Program commutator %.9f, reverse %.9f" %
          (np.linalg.norm(Q[0]@Q[1]-Q[1]@Q[0]), reverse))
    return reverse


def orbit(d):
    # Keeping s at the helper gives sector s. Physical t is s xor a.
    # Common-block comparison fixes s but changes t. Pairing the blank
    # with the flipped block fixes t and hence the receiver marginal.
    r = d if d != 12 else 6
    W = sender_code(64 if d == 8 else 32, r)
    if d == 12:
        W = np.stack([np.concatenate((W, 0*W),axis=1),
                      np.concatenate((0*W, W),axis=1)])
    elif d == 8:
        W = W.reshape(2, 32, d, r)
    else:
        W = np.stack([W, W])
    p = np.r_[np.full(32, 1/64), .5]
    nchecks = 0
    fees, blank = [], []
    for side,z,h,signs in phases():
        for t in range(2):
            # Distinguish 32 active from 32 translated idle states.
            v = np.vstack((signs[:32, :32], C))
            s = np.r_[np.full(32, 1^t), np.full(32, t)]
            out = (v[:, :, None, None]*W[s]/sqrt(32)).reshape(64, 32*d, r)
            close(np.einsum('ijr,ijs->irs', out.conj(), out), np.eye(r)/r)
            # Trace delivery. All 64 inputs have the same receiver law.
            R = out.reshape(64, 32, -1)
            close(R@adj(R), np.eye(32)/32)
            D = out.transpose(1, 0, 2).reshape(32*d, 64*r)
            gram = adj(D)@D
            overlap = r*(abs(gram.reshape(64, r, 64, r))**2).sum(axis=(1, 3))
            close(overlap[:32, :32], np.eye(32))
            close(overlap[32:, 32:], np.eye(32))
            # Pull back idle tests through t-flip and local word rephasing.
            # Here the helper sector s stays fixed even in the d=8 control.
            code = W[t]
            b = C[:, :, None, None]*code
            g = signs[:32, :32, None, None]*code
            close(b*signs[0, :32, None, None], g)
            close(v[:32, None]*C[None], v[np.bitwise_xor.outer(np.arange(32), np.arange(32))])
            actual = D[:, :33*r]*np.repeat(np.sqrt(p), r)
            # Retained helper entropy on this map loses 5−log r bits.
            fee = (H(actual@adj(actual))-5 + 5-log2(r))/2
            fees.append(fee)
            blank.append(overlap[32, :32].sum())
            if d == 12:
                close(overlap, np.eye(64))
                close(fee, 1.75)
            else:
                close(overlap[32:, :32].sum(1), 1.)
                close(overlap[32:, :32].max(), 1/16)
            nchecks += 1
    print("Dimension", d, "sectors", nchecks, "incoming", round(min(fees),9),
          "blank projected active", round(max(blank),9))


if __name__ == "__main__":
    endpoint()
    ordered_blocks()
    for c in [0, .2, .8, .999]:
        p = np.array([[[1., 0.]], [[c, sqrt(1-c*c)]]])
        close(program(p), ent(np.array([.5+c/2, .5-c/2]))/2)
    def root(A):
        s, U = np.linalg.eigh(A)
        return (U*np.sqrt(s))@adj(U)
    m = np.stack([root([[.71, 0.], [0., .29]]),
                  root([[.5, .36j], [-.36j, .5]])])
    r = program(m)
    assert 0 < r < .5
    orbit(6)
    orbit(7)
    orbit(8)  # Tag retained at helper, unlike the one-way code.
    orbit(12)
    feedback()
    real()
