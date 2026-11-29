"""Literal star pulses, complete head marginals, and exact completed echo costs."""

from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import cos, pi, prod, sin, sqrt

from alternating_heads_in_native_phases import AlternatingHeadCycle, cycle_clauses
from check_sat_loss_at_five_row_junctions import print_native
from sparse_anchor_rotations_on_the_head_cycle import (
    completed_echo_cost, parity_echo_probability, path_amplification,
)


def single_gate(state, wire, gate):
    step = 1 << wire
    for start in range(0, len(state), 2*step):
        for j in range(start, start+step):
            a, b = state[j], state[j+step]
            state[j] = gate[0][0]*a + gate[0][1]*b
            state[j+step] = gate[1][0]*a + gate[1][1]*b


def x_angle(angle):
    c, s = cos(angle), 1j*sin(angle)
    return ((c,s),(s,c))


def native_phase(names, rows):
    """Compressed named basis with each omitted microscopic wire fixed to zero."""
    masks = []
    for row in rows:
        if any(v < 0 and -v not in names for v in row):
            continue
        positive = sum(1 << names.index(v) for v in row if v in names)
        negative = sum(1 << names.index(-v) for v in row if -v in names)
        masks.append((positive,negative))
    return tuple((-1) ** (sum(not (x&p) and x&n == n for p,n in masks) % 2)
                 for x in range(1 << len(names)))


def charge(state, phases):
    for i, sign in enumerate(phases):
        state[i] *= sign


def head_law(state, k):
    result = [0.]*(1 << k)
    for i, amplitude in enumerate(state):
        result[i % len(result)] += abs(amplitude)**2
    assert abs(sum(result)-1) < 2e-12
    return result


def path_controls():
    cases = 0
    for length in range(7):
        rotations = [(F(3,5),F(4,5)), (F(1),F(0)), (F(0),F(1))]*2
        for pair in ((F(3,5),F(4,5)), (F(0),F(1))):
            end = [F(0), F(0)]
            for history in product((0,1), repeat=length+1):
                end[history[-1]] += pair[history[0]]*prod(
                    rotations[j][history[j]^history[j+1]] for j in range(length))
            assert sum(v*v for v in end) == path_amplification(pair, rotations[:length])
            cases += 1
    return cases


def echo_controls():
    atoms = costs = 0
    for k in (4,6,8):
        copies = (k-1).bit_length()
        for decorated in (False,True):
            anchor, _, blocks = print_native(cycle_clauses(k), decorated)
            names = [*range(1,k+1), anchor]
            star = native_phase(names, [blocks[4*copies*i+2][1] for i in range(k)])
            for alpha in (0., .31, pi/4):
                state = [1/sqrt(len(star))]*len(star)
                charge(state, star)
                single_gate(state, k, x_angle(alpha))
                charge(state, star)
                theta = -((-1)**(k//2))*pi/(2*k)
                for i in range(k):
                    single_gate(state, i, x_angle(-theta/2))
                law = head_law(state, k)
                assert all(abs(p-parity_echo_probability(k,x,sin(2*alpha))) < 1e-13
                           for x,p in enumerate(law))
                atoms += len(law)
            cycle = AlternatingHeadCycle(k, decorated, F(2,5))
            for c in (F(0),F(1,3),F(24,25),F(127,128)):
                direct = sum(cycle.head_probability(tuple((x>>j)&1 for j in range(k)))**2
                             / parity_echo_probability(k,x,c) for x in range(1<<k))
                assert direct == completed_echo_cost(k, cycle.wall_odds, c)
                costs += 1
    return atoms, costs


def clifford_controls():
    checked = 0
    H = ((1/sqrt(2),1/sqrt(2)),(1/sqrt(2),-1/sqrt(2)))
    S = ((1,0),(0,1j))
    for k in (4,6):
        copies = (k-1).bit_length()
        for decorated in (False,True):
            anchor, _, blocks = print_native(cycle_clauses(k), decorated)
            selected = [blocks[4*copies*i+2] for i in range(k)]
            names = [*range(1,k+1), *(-row[0][1] for row in selected), anchor]
            star = native_phase(names,[blocks[4*copies*i+3][1] for i in range(k)])
            left = native_phase(names,[row[j] for row in selected for j in (0,1)])
            right = native_phase(names,[row[6+2*decorated] for row in selected])
            laws = []
            for moving in (False,True):
                state = [0j]*len(star)
                state[0] = 1
                for i in range(2*k):
                    single_gate(state, i, x_angle(.27 if i < k else -.39))
                if moving:
                    single_gate(state,2*k,H)
                for step, phase in enumerate((star,left,right,star,left,right,star)):
                    charge(state,phase)
                    if moving:
                        single_gate(state,2*k,x_angle(.31+.13*step))
                        single_gate(state,2*k,((1,0),(0,exp(.41j))))
                    for i in range(k):
                        single_gate(state,i,H if step % 3 else S)
                        single_gate(state,k+i,S if step % 3 else H)
                laws.append(head_law(state,k))
            for x in range(1 << k):
                y = x ^ ((1 << k)-1)
                assert abs((laws[0][x]+laws[0][y])-(laws[1][x]+laws[1][y])) < 5e-12
                checked += 1
    return checked


if __name__ == "__main__":
    print("exact path norms", path_controls())
    print("two actual star phases, head probabilities and exact full costs", echo_controls())
    print("arbitrary coherent anchor rotations on the printed Clifford schedule", clifford_controls())
