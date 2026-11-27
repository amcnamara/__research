"""Exact controls for sign comparisons between two native right paths."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def spin_sum(values):
    return 1 if sum(values) >= 0 else -1


def features():
    return [(i,(i+1)%6) for i in range(6)] + [(6+i,6+(i+1)%6) for i in range(6)]


def touching(u,v):
    a,b = min(u,v),max(u,v)
    return a//6 == b//6 and (a == b or b-a in (1,5))


def fixture():
    pair = features()
    conflict_classes = []
    for r,s in product(range(6),range(6,12)):
        for batch in conflict_classes:
            if len(batch) < 2 and not any(
                any(touching(u,v) for u in pair[r] for v in pair[r0]) or
                any(touching(u,v) for u in pair[s] for v in pair[s0]) for r0,s0 in batch
            ):
                batch.append((r,s))
                break
        else:
            conflict_classes.append([(r,s)])
    rows,paths,comps = [],[],[]
    colors_by_site = defaultdict(set)
    for j,batch in enumerate(conflict_classes):
        for r,s in batch:
            u,v = pair[r]
            h,t = pair[s]
            path_indices = []
            for start,end,colors in [(u,h,(2*j,2*j+1)),(v,t,(2*j+1,2*j))]:
                mid = 12+len(paths)
                ix = len(rows)
                rows.extend([(colors[0],start,mid),(colors[1],mid,end)])
                paths.append((start,mid,end,j,ix))
                path_indices.append(ix)
                colors_by_site[start].add(colors[0])
                colors_by_site[end].add(colors[1])
                colors_by_site[mid].update(colors)
            comps.append((r,s,*path_indices))
    normals = [{('L',c),('R',u),('R',v)} for c,u,v in rows]
    assert all(len(x & y) <= 1 for x,y in combinations(normals,2))
    assert all(not (colors_by_site[u]&colors_by_site[v]) for u,v in pair)
    return rows,paths,comps


def spectral():
    # Positive-definite anchored minor certifies L - gap V on the complement
    # of its constant kernel, in exact rational arithmetic.
    def check(n, edges, w, b, gap):
        a = [[F(gap*b,n)-int(i == j)*gap*b for j in range(n)] for i in range(n)]
        for u,v in edges:
            a[u][u] += w
            a[v][v] += w
            a[u][v] -= w
            a[v][u] -= w
        assert all(sum(row) == 0 for row in a)
        for i in range(n-1):
            assert a[i][i] > 0
            for j in range(i+1,n-1):
                t = a[j][i]/a[i][i]
                for k in range(i+1,n-1):
                    a[j][k] -= t*a[i][k]
        return n-1
    return (check(6,features()[:6],6,12,F(1,4))
            + check(12,product(range(6),range(6,12)),1,6,F(1,2)))


def complete(rows, paths, comps, targets):
    mat = [[0]*6 for _ in range(6)]
    for r,s,i,j in comps:
        mat[r][s-6] = targets[i]*targets[i+1]*targets[j]*targets[j+1]
    # With <=1 bad signed comparison, a direct pivot-majority solver suffices
    # on the complete bipartite graph K6,6, up to its common orientation.
    f0 = [spin_sum(u*v for u,v in zip(row,mat[0])) for row in mat]
    f1 = [spin_sum(f0[i]*mat[i][j] for i in range(6)) for j in range(6)]
    best = len(rows)
    for orient,r0,r1 in product((1,-1),repeat=3):
        core = []
        for feature, root in [(f0,r0),(f1,r1)]:
            vs = [root]
            for sign in feature[:-1]:
                vs.append(orient*sign*vs[-1])
            if vs[-1]*root != orient*feature[-1]:
                break
            core.extend(vs)
        else:
            votes = defaultdict(list)
            y = core+[0]*len(paths)
            for u,mid,v,b,i in paths:
                votes[b].append(core[u]*core[v]*targets[i]*targets[i+1])
            a = []
            for b in range(len(votes)):
                a.extend((1,spin_sum(votes[b])))
            for u,mid,v,b,i in paths:
                c,_,_ = rows[i]
                y[mid] = core[u]*a[c]*targets[i]
            loss = sum(a[c]*y[u]*y[v] != t for (c,u,v),t in zip(rows,targets))
            best = min(best,loss)
    return best


def error_controls():
    rows,paths,comps = fixture()
    rng = Random(714)
    checks = completed = 0
    for _ in range(5):
        left = [rng.choice((1,-1)) for _ in range(1+max(c for c,u,v in rows))]
        right = [rng.choice((1,-1)) for _ in range(12+len(paths))]
        targets = [left[c]*right[u]*right[v] for c,u,v in rows]
        for flip in range(-1,len(rows)):
            noisy = targets[:]
            if flip >= 0:
                noisy[flip] *= -1
            for r,s,i,j in comps:
                u,v = features()[r]
                h,t = features()[s]
                sign = noisy[i]*noisy[i+1]*noisy[j]*noisy[j+1]
                wrong = right[u]*right[v]*right[h]*right[t] != sign
                assert wrong == (flip in (i,i+1,j,j+1))
                checks += 1
            assert complete(rows,paths,comps,noisy) <= int(flip >= 0)
            completed += 1
    return checks,completed


def anchor_control():
    # A raw star of color-canceling paths; the anchor is an untouched common
    # factor in both pair products. Empty walks start and end at that anchor.
    edges = [(0,1,0,1),(1,2,1,-1),(2,3,0,-1),(3,4,1,1)]
    count = 0
    for spins in product((1,-1),repeat=5):
        for a in product((1,-1),repeat=2):
            erroneous = sum(a[c]*spins[u]*spins[v] != s for u,v,c,s in edges)
            assert (erroneous%2) == (spins[0]*spins[4] != 1)
            count += 1
    return count


def cloud_controls():
    rows,_,_ = fixture()
    rng = Random(8191)
    tests = 0
    for _ in range(24):
        left = [[rng.choice((1,-1)) for _ in range(3)] for _ in range(1+max(c for c,u,v in rows))]
        right_count = 1 + max(max(u,v) for _,u,v in rows)
        right = [[rng.choice((1,-1)) for _ in range(3)] for _ in range(right_count)]
        lift_bad = minority = major_bad = 0
        denominator = 27*len(rows)
        for c,u,v in rows:
            base = rng.choice((1,-1))
            signs = [base if rng.randrange(6) else -base for _ in range(27)]
            collapsed = spin_sum(signs)
            minority += sum(s != collapsed for s in signs)
            major_bad += spin_sum(left[c])*spin_sum(right[u])*spin_sum(right[v]) != collapsed
            lift_bad += sum(a*b*d != s for (a,b,d),s in zip(product(left[c],right[u],right[v]),signs))
        assert F(major_bad,len(rows)) <= 2*F(lift_bad+minority,denominator)
        tests += 1
    return tests


def fitted_gauges():
    old = [(0,2,3),(0,4,5),(1,2,4),(1,3,5)]
    triples = list(product(range(2),repeat=3))
    choices = list(product(range(4),repeat=3))

    def error_word(local):
        return tuple(((u >> i) ^ (v >> j) ^ (w >> k)) & 1
                     for i,j,k in triples for u,v,w in [local])

    table = {w:error_word(w) for w in choices}

    def dist(x,y):
        return F(min((x^y).bit_count(),2-(x^y).bit_count()),2)

    rng = Random(27781)
    comparisons = recoveries = 0
    for k in range(48):
        # The clean variants have a hidden balanced gauge at every site; the
        # unadjusted per-block majority is exactly tied on pristine rows.
        reference = [rng.choice((1,2)) for _ in range(6)]
        data,views,ref_losses = [],defaultdict(list),[]
        for e,row in enumerate(old):
            ground = tuple(reference[v] for v in row)
            signs = list(table[ground])
            if k % 3 == 1 or (k % 3 == 2 and e < 2):
                for j in rng.sample(range(8),1 if k % 3 == 1 else 2):
                    signs[j] ^= 1
            ref_loss = F(sum(a != b for a,b in zip(signs,table[ground])),8)
            ranked = [(sum(a != b for a,b in zip(signs,value)), word)
                      for word,value in table.items()]
            _,best = min(ranked)
            for v,fitted in zip(row,best):
                assert dist(fitted,reference[v]) <= 2*ref_loss
                views[v].append(fitted)
                comparisons += 1
            data.append(signs)
            ref_losses.append(ref_loss)
        fitted = [min(views[v], key=lambda x:sum(dist(x,y) for y in views[v])) for v in range(6)]
        orientation = [int((x^y).bit_count() > 1) for x,y in zip(fitted,reference)]
        for v in range(6):
            assert len(views[v])*dist(fitted[v],reference[v]) <= 3*sum(dist(x,reference[v]) for x in views[v])
        minority = F(0)
        reference_chart = F(0)
        targets = []
        demodulated = []
        for row,signs in zip(old,data):
            adjusted = [a^b for a,b in zip(signs,table[tuple(fitted[v] for v in row)])]
            demodulated.append(adjusted)
            targets.append(int(sum(adjusted)>4))
            minority += F(min(sum(adjusted),8-sum(adjusted)),32)
            bit = sum(orientation[v] for v in row)%2
            reference_chart += F(sum(a != bit for a in adjusted),32)
        eps = sum(ref_losses) / len(old)
        assert minority <= reference_chart <= 19*eps
        def old_losses(mask):
            return sum(t != sum((mask >> v) & 1 for v in row)%2 for t,row in zip(targets,old))
        winner = min(range(64),key=old_losses)
        reconstructed = F(sum(a != sum((winner >> v)&1 for v in row)%2
                              for row,block in zip(old,demodulated) for a in block),32)
        physical = [x ^ (3 if (winner >> v) & 1 else 0) for v,x in enumerate(fitted)]
        direct = F(sum(a != b for row,block in zip(old,data)
                       for a,b in zip(block,table[tuple(physical[v] for v in row)])),32)
        assert direct == reconstructed <= 3*reference_chart
        if k%3 != 2:
            assert direct == eps
            recoveries += 1
    return comparisons, recoveries


if __name__ == '__main__':
    print("Spectral comparison pivots:",spectral())
    print("Verified crossing-path signs and full noisy-word completions:",*error_controls())
    print("Terminal path cancellations:",anchor_control())
    print("Cloud-majority error transfers:",cloud_controls())
    print("Fitted local cloud views and exact hidden-gauge recoveries:",*fitted_gauges())
