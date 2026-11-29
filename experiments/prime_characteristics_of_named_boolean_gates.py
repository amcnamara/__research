"""Certify composed Boolean degrees on named gates using a finite menu of primes."""

from dataclasses import dataclass
from math import gcd, isqrt, prod
from composed_degree_of_shared_boolean_gates import evaluate_gates, raw_names


@dataclass
class DegreeObstruction:
    gate: int
    prime: int
    base: int
    vary: int
    difference: int


@dataclass
class GateMenuAudit:
    universal: bool
    obstruction: DegreeObstruction | None
    integer_images: tuple | None


def _coefficients(arity, table):
    values = [(table >> assignment) & 1 for assignment in range(1 << arity)]
    for i in range(arity):
        bit = 1 << i
        for assignment in range(len(values)):
            if assignment & bit:
                values[assignment] -= values[assignment ^ bit]
    return {mask: value for mask, value in enumerate(values) if value}


def _prepare(raw_sites, gates):
    result = []
    for gate, (ports, table) in enumerate(gates, raw_sites):
        ports = tuple(ports)
        if any(not 0 <= parent < gate for parent in ports):
            raise ValueError("a gate can only use previously named bits")
        if table < 0 or table.bit_length() > 1 << len(ports):
            raise ValueError("truth table exceeds the declared arity")

        # Repeated ports represent the same bit. Eliminate inaccessible local rows.
        distinct = tuple(dict.fromkeys(ports))
        positions = [distinct.index(parent) for parent in ports]
        reachable = 0
        for assignment in range(1 << len(distinct)):
            index = sum(((assignment >> i) & 1) << j for j, i in enumerate(positions))
            reachable |= ((table >> index) & 1) << assignment

        polynomial = _coefficients(len(distinct), reachable)
        terms = [(tuple(distinct[j] for j in range(len(distinct)) if mask >> j & 1), value)
                 for mask, value in polynomial.items()]
        dependencies = {parent for parents, _ in terms for parent in parents}
        result.append((terms, len(dependencies)))
    return result


def _sufficient(terms, arity, modulus, degree):
    if arity < 2:
        return True
    if arity == 2:
        mixed = next(value for parents, value in terms if len(parents) == 2)
        return modulus // gcd(modulus, abs(mixed)) > 1 << (degree - 1)
    return modulus > 1 << degree


def _multiply(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            key = i | j
            result[key] = result.get(key, 0) + a * b
    return {key: value for key, value in result.items() if value}


def _image(terms, images, modulus):
    result = {}
    for parents, coefficient in terms:
        term = {0: coefficient}
        for parent in parents:
            term = _multiply(term, images[parent])
        for mask, value in term.items():
            result[mask] = result.get(mask, 0) + value
    if modulus:
        result = {mask: value % modulus for mask, value in result.items()}
    return {mask: value for mask, value in result.items() if value}


def _subsets(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def _value(raw_sites, gates, word):
    values = [(word >> i) & 1 for i in range(raw_sites)]
    return evaluate_gates(values, gates)[-1]


def _witness(name, mask, degree, prime, raw_sites, gates):
    # The offending coefficient is an alternating sum of these face differences.
    vary = 0
    for _ in range(degree + 1):
        bit = (mask ^ vary) & -(mask ^ vary)
        vary |= bit
    for base in _subsets(mask ^ vary):
        difference = sum((-1)**((vary ^ corner).bit_count()) *
                         _value(raw_sites, gates, base | corner) for corner in _subsets(vary))
        if difference % prime:
            return DegreeObstruction(name, prime, base, vary, difference)
    raise ArithmeticError("a nonzero coefficient must produce a rejecting Boolean face")


def audit_gate_menu(raw_sites, gates, degree, primes):
    """Return the first rejecting face or certify all named degrees in the requested fields.

    A universal pass includes canonical integer coefficients for every raw and computed
    name. A pass on a smaller menu certifies the requested characteristics alone.
    """
    if raw_sites < 0 or degree < 1:
        raise ValueError("expected a nonnegative input size and a positive degree cap")
    primes = tuple(primes)
    if (not primes or len(set(primes)) != len(primes) or
            any(p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)) for p in primes)):
        raise ValueError("expected distinct primes in a nonempty menu")
    gates = tuple((tuple(ports), table) for ports, table in gates)
    prepared = _prepare(raw_sites, gates)
    modulus = prod(primes)
    universal = (degree >= raw_sites or all(_sufficient(terms, arity, modulus, degree)
                                             for terms, arity in prepared))
    images = raw_names(raw_sites)
    for i, (terms, _) in enumerate(prepared):
        image = _image(terms, images, 0 if universal else modulus)
        for mask, value in image.items():
            if mask.bit_count() <= degree or value % modulus == 0:
                continue
            prime = next(p for p in primes if value % p)
            witness = _witness(raw_sites + i, mask, degree, prime, raw_sites, gates[:i+1])
            return GateMenuAudit(universal, witness, None)
        if universal and any(mask.bit_count() > degree for mask in image):
            raise ArithmeticError("the field menu should detect every first excess degree")
        images.append(image)
    return GateMenuAudit(universal, None, tuple(images) if universal else None)


def passing_characteristic_modulus(raw_sites, gates, degree):
    """Give all successful primes as the prime divisors of one integer (zero includes all).

    At each named gate the old modulus divides all discarded coefficients from earlier
    gates. Reducing it further therefore preserves every still-possible characteristic.
    """
    if raw_sites < 0 or degree < 1:
        raise ValueError("expected a nonnegative input size and a positive degree cap")
    prepared = _prepare(raw_sites, gates)
    modulus = 0
    images = raw_names(raw_sites)
    for terms, _ in prepared:
        image = _image(terms, images, modulus)
        for mask, value in image.items():
            if mask.bit_count() > degree:
                modulus = gcd(modulus, value)
        if modulus == 1:
            return 1
        if modulus:
            image = {mask: value % modulus for mask, value in image.items() if value % modulus}
        images.append(image)
    return modulus
