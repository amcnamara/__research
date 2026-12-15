"""Keep the published recursion fixed. Replace only its chain selector."""
from collections import deque

from check_many_unlocated_deletions_on_two_linked_parity_paths import long, closure, pair
from bisecting_the_residual_implications_of_hidden_parity_gates import ChainReader
from checking_when_a_shortcut_in_a_hidden_parity_block_is_real import pins


class Direct(ChainReader):
    def node(self, fixed=0, value=0, audit=None):
        edges = set()
        def take(h, gates, f, v, kept, forced):
            edges.update(kept)
            if audit:
                audit(h, gates, f, v, kept, forced)
        s = super().node(fixed, value, take)
        if s.path:
            rep = {a:min(b for b in s.reach if s.reach[b] == k) for a,k in s.reach.items()}
            adj = {c:set() for c in rep.values()}
            for p,q in edges:
                adj[rep[p]].add(rep[q])
            dst = s.path[-1]
            queue = deque([(s.path[0],)])
            seen = set()
            while queue:
                path = queue.popleft()
                x = path[-1]
                if x == dst:
                    s.path = path
                    break
                if x not in seen:
                    seen.add(x)
                    queue.extend(path+(y,) for y in sorted(adj[x]-seen))
            else:
                raise AssertionError("no path")
        return s


def audit(job, X, c, good):
    f, v, halves = 1, 0, 0
    s = job.node(f,v)
    assert s.answer == 'CHAIN' and not s.ends & X[c]
    path = s.path
    while path:
        half = len(path)//2
        mid = path[half]
        x = 1 << (mid//2)
        open_at = []
        solved = False
        for b in (0,1):
            t = (mid & 1) ^ (1-b)
            assert not (x & f)
            w = v | (t*x)
            pin = pins(job.n,job.H,f|x,w)
            if pin:
                for l in (path[half:] if b else path[:half+1]):
                    for a,reach in s.reach.items():
                        if reach == s.reach[l]:
                            j = 1 << (a//2)
                            assert j & pin[0] and bool(j & pin[1]) == ((a&1) == b)
            verdict, result = job.trial(0, fixed=f|x, value=w)
            if verdict == 'YES':
                assert good and all(result & bit for bit in X)
                assert all(result & m != u for m,u in job.H)
                solved = True
            elif verdict == 'NO':
                assert not good or not t
            else:
                assert verdict == 'OPEN' and pin and not pin[0]&X[c]
                shorter = path[:half] if b else path[half+1:]
                assert any((1 << (l//2)) == X[c] for l in shorter)
                open_at.append((shorter,w))
        if solved:
            return halves
        if not open_at:
            assert not good
            return halves
        (path,v), = open_at
        f |= x
        halves += 1
    raise AssertionError("all steps exhausted")


def compare(m, c, good):
    base,X,h,z = long(m,c,good)
    rows = base.H+pair(X[c],0,h,X[0],0)+pair(X[c],1,h,X[-1],1)
    assert all((s&~X[c]&~(b^z)).bit_count() <= 1 for s,b in rows)
    assert closure(base.n,rows)[0] == set(rows)
    record = []
    for cls in (ChainReader,Direct):
        job = cls(base.n,sorted(rows))
        assert job.d == (7 if good else 9)
        s = job.node(h,0)
        assert len(s.path) == (m if cls == ChainReader else 3)
        if cls == Direct:
            assert (1<<(s.path[1]//2)) == X[c]
        n = audit(job,X,c,good)
        stats = {}
        verdict, word = job.trial(1,stats,fixed=h)
        assert verdict == ('YES' if good else 'NO')
        assert stats["halves"] == n
        record.append((len(s.path),stats['calls'],n))
    print("shortcut",m,c,verdict,*record)


def two_deletions(good):
    # Two independent branches, so charging all remaining deletions at each
    # OPEN response would be visible on the first branch. Each uses its own pin.
    base,X,h,z = long(31,3,True)
    second,Y,hh,zz = long(15,3,good)
    def augmented(base, seq, zero):
        return base.H+pair(seq[3],0,zero,seq[0],0)+pair(seq[3],1,zero,seq[-1],1)
    rows = augmented(base,X,h) + [(m<<base.n,b<<base.n)
                                 for m,b in augmented(second,Y,hh)]
    mark = h | (hh<<base.n)
    deleted = X[3] | (Y[3]<<base.n)
    low = z | (zz<<base.n)
    assert all((m&~deleted&~(b^low)).bit_count() <= 1 for m,b in rows)
    assert closure(base.n+second.n,rows)[0] == set(rows)
    for cls in (ChainReader,Direct):
        job = cls(base.n+second.n,sorted(rows))
        root = job.node(mark,0)
        assert not deleted & root.ends
        f, v = mark, 0
        path = root.path
        counts = []
        while path:
            mid = len(path)//2
            l = path[mid]
            i = 1 << (l//2)
            assert i in X
            episodes = []
            for b in [0,1]:
                w = v | (i*b)
                new = pins(job.n,job.H,f|i,w)
                status,_ = job.trial(1, fixed=f|i, value=w)
                if new:
                    paid = (deleted & new[0]).bit_count()
                    if b:
                        assert paid == int(status != 'OPEN')
                        counts.append((paid,status))
                    else:
                        assert status == 'NO'
                if status == "OPEN":
                    assert new and b and not deleted & new[0]
                    episodes.append(w)
            if not episodes:
                break
            v, = episodes
            f |= i
            path = path[:mid]
        stats = {}
        verdict,_ = job.trial(2, stats, fixed=mark)
        assert verdict == ('YES' if good else 'NO')
        assert counts == [(0,'OPEN')]*(2 if cls == ChainReader else 0)+[(1,verdict)]
        assert stats['steps'] == ((49 if good else 47) if cls == ChainReader else 5)
        print("two",cls.__name__,counts,stats['steps'],verdict)


if __name__ == "__main__":
    for good in (True,False):
        two_deletions(good)
        for m in (15,31,63,127):
            for c in (3,m-3):
                compare(m,c,good)
