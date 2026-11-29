"""Recover fixed-host permanents from one noisy random binary inner product of a physical score."""

from collections import Counter

from average_and_pointwise_projective_support import registered_moduli, registered_prime
from counting_witnesses_from_prime_field_scores import integer_from_residues, padding_score
from prime_field_curve_lists import corrected_anchor_table, curve_list
from quantum_source_fingerprint import fwht
from random_scores_on_paired_permanent_prints import fixed_panel_core, frozen_extension, matrix_target
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def binary_spectrum(prime, bit_oracle):
    length = 1 << (prime-1).bit_length()
    return fwht([1-2*int(bit_oracle(h)) for h in range(length)])


def walsh_sample(prime, bit_oracle, rng):
    """Draw a candidate numerical label by exact integer squared Walsh weights."""
    spectrum = binary_spectrum(prime, bit_oracle)
    length = len(spectrum)
    draw = rng.randrange(length*length)
    for label, value in enumerate(spectrum):
        draw -= value*value
        if draw < 0:
            return label if label < prime else 0
    raise ArithmeticError("Walsh weights do not have total mass one")


def exterior_factor(prime, suffix, frozen_sites):
    """Canonical pairs give weight one or zero on each of the forced-zero sites."""
    if any(a == 0 for a, _ in suffix[:frozen_sites]):
        return 0
    return padding_score(prime, suffix[frozen_sites:])


def physical_hash_queries(core, active, triples, predict, rng, on_live, on_zero_pair, on_erasure):
    """Normalize raw inputs and query the complete registered print on live exterior draws."""
    rows, sites, join = frozen_extension(core, active, 1, triples)
    prime, total = registered_prime(sites), (sites+16)**3
    printed = ternary_padded_formula(rows, sites, total, join)

    def receive(raw):
        head, scale = [], 1
        for x, y in zip(raw[::2], raw[1::2], strict=True):
            if x:
                head.append((1, y*pow(x, -1, prime) % prime))
                scale = scale*x % prime
            elif y:
                head.append((0, 1))
                scale = scale*y % prime
            else:
                return on_zero_pair()
        suffix = [(1, x) if x < prime else (0, 1)
                  for x in (rng.randrange(prime+1) for _ in range(total-active))]
        outer = exterior_factor(prime, suffix, sites-active)
        if not outer:
            return on_erasure()
        activities = head+suffix
        restore = scale*pow(outer, -1, prime) % prime
        return on_live(prime, lambda h: predict(prime, printed, activities, h), restore)
    return receive


def physical_receiver(core, active, triples, predict, rng):
    """Simulate a weak numerical oracle on raw active field vectors with fresh hash experiments."""
    def sample(prime, bit_oracle, restore):
        return walsh_sample(prime, bit_oracle, rng)*restore % prime

    return physical_hash_queries(core, active, triples, predict, rng, sample, lambda: 0, lambda: 0)


def select_by_pins(target, prime, candidates, verifier):
    """Eliminate incompatible trials while retaining every honest candidate at the target."""
    target = tuple(target)
    cache = {}

    def value(i, x):
        key = i, x
        if key not in cache:
            cache[key] = candidates[i](x) % prime
        return cache[key]

    active = {i: value(i, target) for i in range(len(candidates))}
    while active:
        left = next(iter(active))
        right = next((i for i, y in active.items() if y != active[left]), None)
        if right is None:
            return active[left]
        point = target
        for slot in range(0, len(target), 2):
            zero = point[:slot]+(1, 0)+point[slot+2:]
            one = point[:slot]+(0, 1)+point[slot+2:]
            a, b = point[slot:slot+2]
            trial = {i: (value(i, zero), value(i, one)) for i in (left, right)}
            wrong = [i for i, (z, o) in trial.items() if value(i, point) != (a*z+b*o) % prime]
            if wrong:
                for i in wrong:
                    del active[i]
                break
            point = zero if trial[left][0] != trial[right][0] else one
            assert value(left, point) != value(right, point)
        else:
            expected = int(verifier(point[1::2]))
            for i in (left, right):
                if value(i, point) != expected:
                    del active[i]
    return None


def anchor_tournament(target, prime, received, verifier, rng, repeats, list_decoder=curve_list):
    """Share a table of curve restrictions across all candidate labels at each visited point."""
    degree = len(target)//2
    anchor = tuple(rng.randrange(prime) for _ in target)
    cache = {}

    def evaluate(label, point):
        if point not in cache:
            tables = [corrected_anchor_table(point, anchor, degree, prime, received, rng, list_decoder)
                      for _ in range(repeats)]
            consensus = {}
            for candidate in {y for table in tables for y in table}:
                votes = Counter(table.get(candidate, 0) for table in tables)
                consensus[candidate] = votes.most_common(1)[0][0]
            cache[point] = consensus
        return cache[point].get(label, 0)

    return select_by_pins(target, prime, [lambda x, y=y: evaluate(y, x) for y in range(prime)], verifier)


def hash_target_value(target, prime, received, verifier, rng):
    """Try all possible labels at one random anchor, with amplification before pin comparisons."""
    m = len(target)//2
    if len(target) != 2*m or not m or prime < (1 << 20)*(m+1):
        raise ValueError("the certified local list decoder requires a diluted registered field")
    calls = prime*(1+4*m)
    repeats = 2*(128*calls).bit_length()+1
    return anchor_tournament(target, prime, received, verifier, rng, repeats)


def hash_schedule(active, count_bits):
    minimum_size = (1 << 15)*(active+1)-16
    start = max(0, (minimum_size-active+2)//3)
    for offset, prime in registered_moduli(active+3*start, count_bits, stride=3):
        yield start+offset, prime


def permanent_from_hash_measurements(matrix, schedule_for, prepare_trial):
    """Use the fixed paired host, amplify each all-label trial, and reconstruct the integer."""
    side = len(matrix)
    if any(len(row) != side or any(v not in (0, 1) for v in row) for row in matrix):
        raise ValueError("expected a square zero-one matrix")
    if side < 2:
        return matrix[0][0] if side else 1
    core, size, reps = fixed_panel_core(side)
    target = tuple(c for pair in matrix_target(matrix, size, reps) for c in pair)

    def verifies(bits):
        return all(any(bits[abs(v)-1] == (v > 0) for v in row) for row in core)

    schedule = list(schedule_for(size, side**2))
    repeats = (12*len(schedule)).bit_length() | 1
    primes, residues = [], []
    for triples, prime in schedule:
        trial = prepare_trial(core, size, triples, prime, verifies)
        votes = Counter(trial(target) for _ in range(repeats))
        y, count = votes.most_common(1)[0]
        if y is None or 2*count <= repeats:
            return None
        primes.append(prime)
        residues.append(y)
    result = integer_from_residues(primes, residues)
    return result if result <= 1 << (side**2) else None


def permanent_from_random_hashes(matrix, predict, rng):
    """Every physical call asks for exactly one bit, with a publicly specified hash mask."""
    def prepare_trial(core, active, triples, prime, verifies):
        received = physical_receiver(core, active, triples, predict, rng)
        return lambda target: hash_target_value(target, prime, received, verifies, rng)

    return permanent_from_hash_measurements(matrix, hash_schedule, prepare_trial)
