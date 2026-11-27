"""Finite controls for arithmetic certificates and two-sided transcript replay."""

from functools import lru_cache
from itertools import product
from math import isqrt


NONE, INVALID = "nonmember", "invalid"


@lru_cache(None)
def prime(n):
    # Only small finite controls use trial division. The asymptotic verifier uses AKS.
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


@lru_cache(None)
def factors(n):
    result = []
    for p in range(2, n+1):
        if n % p:
            continue
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        result.append((p, exponent))
    return tuple(result)


@lru_cache(None)
def factor_ok(n, candidate):
    if not isinstance(candidate, tuple) or n < 1:
        return False
    previous, value = 1, 1
    for p, exponent in candidate:
        if not previous < p <= n or not prime(p) or not 1 <= exponent <= n.bit_length():
            return False
        previous = p
        value *= p**exponent
        if value > n:
            return False
    return value == n


def multiplicative_partitions(n, minimum=2):
    if n == 1:
        yield ()
    for base in range(minimum, n+1):
        rest, exponent = n, 0
        while rest % base == 0:
            rest //= base
            exponent += 1
            for suffix in multiplicative_partitions(rest, base+1):
                yield ((base, exponent),)+suffix


@lru_cache(None)
def order_ok(p, g, f, d):
    return (factor_ok(p-1, f) and 1 <= d < p and (p-1) % d == 0 and pow(g, d, p) == 1
            and all(d % ell or pow(g, d//ell, p) != 1 for ell, _ in f))


def log_ok(p, g, h, answer, certificate):
    if not prime(p) or not 1 <= g < p or not 1 <= h < p:
        return (answer, certificate) == (INVALID, ())
    if len(certificate) != 2:
        return False
    f, d = certificate
    if not order_ok(p, g, f, d):
        return False
    if answer == NONE:
        return pow(h, d, p) != 1
    return isinstance(answer, int) and 0 <= answer < d and pow(g, answer, p) == h


def arithmetic_checks():
    partitions = pairs = nonmembers = invalid = 0
    for n in range(1, 101):
        candidates = set(multiplicative_partitions(n)) | {(), ((n, 1),), factors(n)[::-1]}
        if factors(n):
            candidates.add(factors(n)+factors(n)[:1])
        assert [c for c in candidates if factor_ok(n, c)] == [factors(n)]
        partitions += len(candidates)
    for p in range(2, 24):
        if not prime(p):
            assert log_ok(p, 1, 1, INVALID, ()) and not log_ok(p, 1, 1, 0, ((), 1))
            invalid += 1
            continue
        for g in range(1, p):
            powers, z = [], 1
            while z not in powers:
                powers.append(z)
                z = z*g % p
            for h in range(1, p):
                expected = powers.index(h) if h in powers else NONE
                nonmembers += expected == NONE
                accepted = []
                answers = [NONE, INVALID]+list(range(-1, p+1))
                for d, ans in product(range(1, p), answers):
                    cert = (factors(p-1), d)
                    if log_ok(p, g, h, ans, cert):
                        accepted.append((ans, cert))
                    pairs += 1
                assert accepted == [(expected, (factors(p-1), len(powers)))]
            assert log_ok(p, g, 0, INVALID, ())
            invalid += 1
    return partitions, pairs, nonmembers, invalid


def true_log_reply(p, g, h):
    order = next(d for d in range(1, p) if pow(g, d, p) == 1)
    matches = [x for x in range(order) if pow(g, x, p) == h]
    return (matches[0] if matches else NONE), (factors(p-1), order)


def replay(p, g, h, bit, transcript):
    # The third query is present only on the membership branch, and depends on x.
    if len(transcript) < 2:
        return None
    (fs, cert), (x, proof) = transcript[:2]
    if cert != () or not factor_ok(p-1, fs) or not log_ok(p, g, h, x, proof):
        return None
    if x == NONE:
        return False if len(transcript) == 2 else None
    if len(transcript) != 3:
        return None
    extra, cert = transcript[2]
    if cert != () or not factor_ok(x+1, extra):
        return None
    return (x & 1) == bit


def transcript_checks():
    transcripts = public_tapes = 0
    for p, g in ((2, 1), (5, 2), (7, 2), (13, 3)):
        for h, bit in product(range(1, p), range(2)):
            x, cert = true_log_reply(p, g, h)
            truth = any(pow(g, y, p) == h and (y & 1) == bit for y in range(cert[1]))
            transcript = [(factors(p-1), ()), (x, cert)]
            if x != NONE:
                transcript.append((factors(x+1), ()))
            # Finite mutations include missing and extra replies, wrong factoring,
            # and a fake nonmembership branch that changes the adaptive stopping point.
            candidates = {tuple(transcript), tuple(transcript[:-1]),
                          tuple(transcript+[((), ())]), tuple([((), (0,))]+transcript[1:]),
                          (transcript[0], (NONE, cert))}
            for fake in range(p):
                candidates.add((transcript[0], (fake, cert), (factors(fake+1), ())))
            accepted = [replay(p, g, h, bit, t) for t in candidates]
            assert [a for a in accepted if a is not None] == [truth]
            transcripts += len(candidates)
            # Each public tape runs the solver only on heads; Merlin must certify
            # failure on all heads. No certificate choices can change an ideal answer.
            refutations = 0
            for tapes in product((0, 1), repeat=3):
                refutations += not any(run and truth for run in tapes)
                public_tapes += 1
            assert refutations == (1 if truth else 8)
    # Merely total, efficiently verifiable alternatives let a false refuter
    # reject a positive formula by choosing the sentinel.
    validator = lambda answer: answer == NONE or answer in (1, 3)
    assert validator(NONE) and validator(1)
    return transcripts, public_tapes


if __name__ == "__main__":
    parts, pairs, nonmembers, invalid = arithmetic_checks()
    transcripts, tapes = transcript_checks()
    print(f"Verified {parts} factor candidates and {pairs} arithmetic answer/certificate pairs, "
          f"including {nonmembers} subgroup nonmembers and {invalid} malformed-domain controls.")
    print(f"Verified {transcripts} adaptive transcript candidates and {tapes} public-tape triples.")
