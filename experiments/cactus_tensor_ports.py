"""Exact ranks of open positive 1-in-3 cycles and full-rank branch embeddings."""
from itertools import product

from one_in_three_matchgate_gauges import rank


def cycle_states(k):
    rows = []
    for bits in product((0,1),repeat=k):
        if all(bits[i]+bits[(i+1)%k]<=1 for i in range(k)):
            rows.append(tuple(u for i in range(k)
                              for u in (bits[i],1-bits[i]-bits[(i+1)%k])))
    return rows


def cut_rank(states,ports):
    rest = [i for i in range(len(states[0])) if i not in ports]
    x = sorted({tuple(s[i] for i in ports) for s in states})
    y = sorted({tuple(s[i] for i in rest) for s in states})
    pairs = {(tuple(s[i] for i in ports),tuple(s[i] for i in rest)) for s in states}
    return rank([[int((a,b) in pairs) for b in y] for a in x])


def main():
    singles = adjacent = joined = 0
    for k in range(2,10):
        rows = cycle_states(k)
        for j in range(2*k):
            assert cut_rank(rows,(j,))==2
            assert cut_rank(rows,(j,(j+1)%(2*k)))==3
            singles += 1
            adjacent += 1
    for a,b in product(range(2,5),repeat=2):
        xs,ys = cycle_states(a),cycle_states(b)
        # Join an exposed equality leg of one cycle to a clause leg of another.
        states = [x[1:]+y[:1]+y[2:] for x in xs for y in ys if x[0]==y[1]]
        assert len(states)==len(set(states))
        for j in range(len(states[0])):
            assert cut_rank(states,(j,)) == 2
        assert cut_rank(states,(1,2))==3
        joined += 1
    print(f"{singles} injective single cycle ports, {adjacent} rank-three adjacent cuts, "
          f"{joined} double-cycle contractions with every single port checked")


if __name__ == '__main__':
    main()
