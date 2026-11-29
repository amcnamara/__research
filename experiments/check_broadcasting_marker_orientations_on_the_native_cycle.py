"""Independent sector identities, actual closing stars and complete native circuits."""

from collections import deque
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from alternating_heads_in_native_phases import AlternatingHeadCycle
from broadcasting_marker_orientations_on_the_native_cycle import MarkerBroadcastCycle
from native_marker_broadcast_gates import NativeTokenCompiler


def leader_word(k, leader, initial, differences):
    position = (leader & -leader).bit_length()-1
    bit = (initial >> position) & 1
    word = 0
    for step in range(k):
        site = (position+step)%k
        word |= bit << site
        bit ^= differences >> site & 1
    return word


def window_and_token_controls():
    p = MarkerBroadcastCycle(4,2)
    gates = tuple(p.gates())
    ids = (7,13,2,0)
    checks = 0
    for mask in range(16):
        for leader_site in range(4):
            leader = 1 << leader_site
            for d in range(16):
                if d.bit_count()%2:
                    continue
                for bit in (0,1):
                    state = p.initial(mask,leader,bit*leader,d,ids)
                    assert p.successful(mask,leader,d,ids)
                    p.evaluate(gates,state)
                    assert state["output"] == leader_word(4,leader,bit*leader,d)
                    assert not any(state[x] for x in (*p.scratch,*p.message_id,"sender","take",
                                                       "reached","sending_bit","value","present"))
                    checks += 1
    rng = Random(4621)
    large = MarkerBroadcastCycle(128,9)
    labels = rng.sample(range(1 << len(large.identifier)),128)
    for _ in range(12):
        leader = 1 << rng.randrange(128)
        cand = large.candidate_mask(rng)
        diff = rng.getrandbits(128)
        diff ^= diff.bit_count()%2
        values = rng.getrandbits(128)
        assert large.successful(cand,leader,diff,labels)
        state = large.initial(cand,leader,values,diff,labels)
        assert large.evaluate(large.gates(),state)["output"] == leader_word(128,leader,values,diff)
    assert large.window < large.k and large.hops < large.k
    assert not large.successful(0,1,0,labels)
    assert not large.successful((1<<128)-1,1,0,labels)
    assert not large.successful((1<<128)-1,3,0,labels)
    assert not p.successful(15,1,0,(0,0,0,0)) and not p.successful(15,1,1,ids)
    return checks, large.window, large.hops


def labeled_geometry_probability(program):
    k = program.k
    alphabet = 1 << len(program.identifier)
    ids = tuple(range(k))
    result = F(0)
    mark_p = F(1,program.spacing)
    for cand in range(1 << k):
        count = cand.bit_count()
        for i in range(k):
            leader = 1 << i
            if program.successful(cand,leader,0,ids):
                size = (cand|leader).bit_count()
                distinct = prod(F(alphabet-j,alphabet) for j in range(size))
                result += mark_p**count * (1-mark_p)**(k-count) * distinct
    return result * F(1,k) * F(k-1,k)**(k-1)


def native_inventory(program, decorated):
    comp = NativeTokenCompiler(program,decorated)
    rows_checked = 0
    for block in comp.blocks[:comp.stride]:
        private = {abs(v) for row in block for v in row if abs(v)>comp.anchor}
        adj = {v:set() for v in private}
        for row in block:
            for x,y in combinations((v for v in row if abs(v) in private),2):
                z, = (v for v in row if v not in (x,y))
                adj[abs(x)].add(abs(y))
                adj[abs(y)].add(abs(x))
                for u,v,w in product((0,1),repeat=3):
                    def fails(third):
                        return int(u == (x<0) and v == (y<0) and third == (z<0))
                    charge = fails(w) ^ fails(1-w) ^ (u*(y>0)) ^ (v*(x>0)) ^ ((x>0) and (y>0))
                    assert charge == u*v
                    rows_checked += 1
        start = abs(block[0][1])
        stack = deque([start])
        dist = {start:0}
        while stack:
            here = stack.popleft()
            for there in adj[here]-dist.keys():
                dist[there] = dist[here]+1
                stack.append(there)
        assert set(dist)==private and max(dist.values())<=12
    roles = {v for v in comp.reg.values()}
    assert len(roles) == 12*program.bits+22
    assert all(comp.block[v]>=3 for v in roles)
    for v in roles:
        assert len(set(comp.orbit[v])) == program.k
    return rows_checked


def rotate(v,power):
    a = [0]*4
    for j,c in enumerate(v):
        e = (j+power)%8
        a[e%4] = c if e<4 else -c
    return tuple(a)


def physical_word(comp, state):
    return sum(((word>>j)&1) << (v-1) for name,word in state.items() if word
               for j,v in enumerate(comp.orbit[comp.reg[name]]))


def native_basis(comp, gates, initial):
    """Integer amplitudes over Z[zeta_8] with a separate Hadamard denominator."""
    state = {initial:(1,0,0,0)}
    zero = (0,0,0,0)
    h_count = layers = rotations = 0
    row_masks = {}
    for op, *arg in gates:
        if op=="row":
            key = tuple(arg)
            if key not in row_masks:
                row_masks[key] = [(sum(1<<(v-1) for v in row if v>0),
                                   sum(1<<(-v-1) for v in row if v<0))
                                  for row in comp.addressed_rows(*arg)]
            rows = row_masks[key]
            for word,v in state.items():
                if sum(not (word&p) and word&n == n for p,n in rows)%2:
                    state[word] = tuple(-c for c in v)
            layers += 1
        elif op=="private_swap":
            x,y = arg
            assert comp.block[x]==comp.block[y]
            pairs = [(1<<(u-1),1<<(v-1)) for u,v in zip(comp.orbit[x],comp.orbit[y])]
            state = {word ^ sum(a|b for a,b in pairs if bool(word&a)!=bool(word&b)): v
                     for word,v in state.items()}
        else:
            orbit = comp.orbit[arg[0]]
            mask = sum(1<<(v-1) for v in orbit)
            if op=="x":
                state = {word^mask:v for word,v in state.items()}
            elif op=="phase":
                state = {word:rotate(v,(word&mask).bit_count()*arg[1]) for word,v in state.items()}
            else:
                assert op=="h"
                h_count += len(orbit)
                rotations += (arg[0]==comp.anchor)
                for v in orbit:
                    bit = 1<<(v-1)
                    updated = {}
                    for word, a in state.items():
                        for dest,sign in ((word&~bit,1),(word|bit,-1 if word&bit else 1)):
                            old = updated.get(dest,zero)
                            updated[dest] = tuple(x+sign*y for x,y in zip(old,a))
                    state = {word:a for word,a in updated.items() if a!=zero}
                if h_count>=32 and all(not(c%256) for a in state.values() for c in a):
                    state = {word:tuple(c//256 for c in a) for word,a in state.items()}
                    h_count -= 16
    assert h_count%2 == 0 and len(state) == 1
    word,amp = next(iter(state.items()))
    assert amp == (1 << (h_count//2),0,0,0)
    return word, layers, rotations


def native_circuits():
    rng = Random(19075)
    program = MarkerBroadcastCycle(4,2)
    reports = []
    for decorated in (False,True):
        compiler = NativeTokenCompiler(program,decorated)
        source = program.initial(10,1,5,15,(9,4,11,3))
        # Check representative primitives on general private data, including
        # nonzero receivers and a donor of either parity.
        controls = [("broadcast","candidate","segment"), ("shift","orient"),
                    ("ccx","leader","found","take"), ("cx","segment","value")]
        for trial in range(8):
            state = {name:rng.randrange(16) for name in program.names}
            op = controls[trial%len(controls)]
            image = program.evaluate([op], state.copy())
            actual, _, _ = native_basis(compiler,compiler.instruction(op),physical_word(compiler,state))
            assert actual == physical_word(compiler,image)
        image = program.evaluate(program.gates(),source.copy())
        heads = image["output"]
        image["output"] = 0
        predicted = physical_word(compiler,image) | heads
        actual, layers, rotations = native_basis(compiler,compiler.gates(),physical_word(compiler,source))
        assert actual == predicted and heads == 5
        assert (layers, rotations) == program.resource_bounds()[:2]
        reports.append((layers, rotations, native_inventory(program,decorated)))
    return reports


def full_draws():
    rng = Random(97251)
    draws = 0
    for k in (4,6):
        p = MarkerBroadcastCycle(k,3)
        geometry = labeled_geometry_probability(p)
        for decorated in (False,True):
            t = AlternatingHeadCycle(k,decorated)
            even = (1+((1-t.wall_odds)/(1+t.wall_odds))**k)/2
            assert geometry*even >= F(1,16)
            for exact in (False,True):
                sample = p.draw(t,rng,exact=exact)
                assert 0<t.probability(sample)<=1
                draws += 1
    return draws


if __name__ == "__main__":
    print("whole words on accepted geometries and a truncated 128-site circulation", window_and_token_controls(),flush=True)
    print("complete literal native circuits, branching rotations, private-row truth entries",native_circuits(),flush=True)
    print("complete original-strength draws and exact native scores",full_draws(),flush=True)
