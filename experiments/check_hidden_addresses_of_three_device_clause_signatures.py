"""Inspect the real hidden ports and independently enumerate the finite signature claims."""

import argparse
from itertools import combinations, permutations, product
from random import Random

from checked_lean_closure import checked_lean
from sequentially_reading_the_signatures_of_quantum_clause_lists import signature


SLOTS = tuple(product(range(3), repeat=3))
BASE = (0, 0, 1)
EIGHT = tuple(tuple((BASE[0] ^ flip, *BASE[1:]) for flip in selected)
              for selected in product((0, 1), repeat=3))


def projected(atoms, address):
    out = set()
    for atom in atoms:
        point = tuple(layer[j] for layer, j in zip(atom, address))
        out.symmetric_difference_update((point,))
    return frozenset(out)


def packed(atom):
    return sum(b << (3*j+k) for j, bits in enumerate(atom) for k, b in enumerate(bits))


def cube_controls():
    kernel = []
    for mask in range(256):
        if all(((mask >> x) ^ (mask >> (x ^ (1 << axis)))) & 1 == 0
               for x in range(8) for axis in range(3)):
            kernel.append(mask)
    assert kernel == [0, 255]
    short = [t for count in (1, 3) for t in combinations(EIGHT, count)]
    laws = {s: tuple(projected(s, addr) for addr in SLOTS) for s in short}
    encoded = {s: signature(map(packed, s)) for s in short}
    cases = 0
    for a, b in product(short, repeat=2):
        flags = [u != v for u, v in zip(laws[a], laws[b])]
        changed = encoded[a] ^ encoded[b]
        assert flags == [bool((changed >> (8*j)) & 255) for j in range(27)]
        assert not any(flags) or sum(flags) >= 3
        cases += 1
    cap_five = [t for t in SLOTS if projected(EIGHT[:3], t) != projected(EIGHT[3:], t)]
    assert cap_five == [(0, 0, 0)]
    return kernel, cases, cap_five


def literal_fixture():
    signs = [t for t in product((-1, 1), repeat=3) if t[1] < 0 or t[2] > 0][:5]
    rows = [tuple((j+1)*choice[j] for j in perm)
            for choice, perm in zip(signs, permutations(range(3)))]
    ports = {v: [(r, j) for r, row in enumerate(rows) for j, literal in enumerate(row)
                 if abs(literal) == v] for v in (1, 2, 3)}
    assert all(len(values) == 5 for values in ports.values())
    # The literal assignments are given on received names, then permuted into the printed slots.
    base = (BASE, BASE, BASE)
    alternate = tuple(((i, 0, 1), (j, 0, 1), BASE) for i, j in ((0, 1), (1, 0), (1, 1)))
    questions = tuple(product(range(5), repeat=3))
    answers = {}
    for q in questions:
        for flag, atoms in enumerate(((base,), alternate)):
            local = tuple(tuple(tuple(a[j][abs(literal)-1] for literal in rows[r])
                                for j, r in enumerate(q)) for a in atoms)
            assert all(any(bit == (literal > 0) for bit, literal in zip(assign, rows[r]))
                       for a in local for assign, r in zip(a, q))
            for slot in SLOTS:
                answers[q, flag, slot] = projected(local, slot)
    return rows, ports, questions, answers


def counted_port_game():
    rows, ports, questions, answers = literal_fixture()
    equal = rejected = compared = 0
    for q, slots in product(questions, SLOTS):
        variables = [abs(rows[r][j]) for r, j in zip(q, slots)]
        per = 0
        for trip in product(*(ports[v] for v in variables)):
            second = tuple(p[0] for p in trip)
            other_slots = tuple(p[1] for p in trip)
            same = q == second
            if same:
                assert slots == other_slots
                per += 1
            for flag in (0, 1):
                rejected += (answers[q, flag, slots] != answers[second, flag ^ same, other_slots])
                compared += 1
        assert per == 1
        equal += per
    assert equal == 27*125 and compared == 2*27*125**2
    assert rejected*1125 == compared
    return len(questions), equal, compared, rejected


def formal_controls(executable):
    rng = Random(619073)
    tests = []
    for _ in range(40):
        left, right = (rng.sample(EIGHT, rng.choice((1, 3))) for _ in range(2))
        actual = sum(projected(left, a) != projected(right, a) for a in SLOTS)
        words = [packed(w) for w in left+right]
        tests.append(f'#guard countOn addresses (hit (({words} : List Nat).map decodeAtom)) == {actual}')
    declarations = ('nonempty_zero_marginals_full', 'three_bad_addresses', 'same_question_quota',
                    'original_pair_count', 'averaged_original_pair', 'sharp_three')
    setup = '''
import ThreeDeviceSignatureSampling
open ThreeDevice
def bitsAt (w j : Nat) : Triple Bool := ⟨w.testBit j,w.testBit (j+1),w.testBit (j+2)⟩
def decodeAtom (w : Nat) : LocalAtom := ⟨bitsAt w 0,bitsAt w 3,bitsAt w 6⟩
'''
    with checked_lean(executable, 'ThreeDeviceSignatureSampling') as (version, modules, check):
        out = check(setup + '\n'.join(tests) + '\n' +
                    '\n'.join('#print axioms ThreeDevice.'+name for name in declarations))
        lines = [line for line in out.splitlines() if 'axioms' in line]
        assert len(lines) == len(declarations) and all('sorryAx' not in s and 'Classical.choice' not in s for s in lines)
        assert all('[propext, Quot.sound]' in s or '[propext]' in s or 'does not depend' in s for s in lines)
        return version, modules, len(tests), lines


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean', help='path to the pinned Lean compiler')
    args = parser.parse_args()
    print('Cube kernels, cap-three list pairs and cap-five differing addresses', cube_controls(), flush=True)
    print('Printed question tuples, unique repeat tickets, original trials and rejections',
          counted_port_game(), flush=True)
    if args.lean:
        print('Pinned version, modules, independent kernel comparisons and axioms',
              formal_controls(args.lean), flush=True)

