"""Matching-list recovery, exact counts and source/native loss without a fiber chart."""

from collections import Counter
from itertools import combinations,product
from random import Random

from affine_product_side_search import solve_rows
from check_matching_errors_in_four_lift_quartets import native_scores
from pasch_correction_on_anonymous_signed_rows import PaschRepair,coverable
from three_coloring_in_anonymous_four_row_charts import ColoringCharts


def cover_check():
    cube = list(product(range(2),repeat=3))
    for mask in range(1<<len(cube)):
        rows = [r for i,r in enumerate(cube) if mask>>i&1]
        brute = any(all(any(v==w for v,w in zip(row,choice)) for row in rows) for choice in cube)
        assert coverable(rows)==brute
    return 256


def local_interfaces():
    tests = boundaries = 0
    for sizes in ((8,4,4),(8,8,4)):
        starts = (1,1+sizes[0],1+sum(sizes[:2]))
        coords = list(product(*(range(n) for n in sizes)))
        coords = [t for t in coords if (t[0]^t[1]^t[2])&3==0]
        rows = [tuple(v+i for v,i in zip(x,starts)) for x in coords]
        model = PaschRepair(rows)
        root = min(range(len(rows)),key=model.scopes.__getitem__)
        alternatives = model.pasches(root)
        assert alternatives and not coverable(alternatives)
        possibilities = [[None,*[j for j in model.at_site[v] if j!=root]] for v in model.scopes[root]]
        for choice in product(*possibilities):
            marked = set(choice)-{None}
            if len({x for j in marked for x in model.scopes[j]})!=3*len(marked):
                continue
            assert any(not marked.intersection(q) for q in alternatives)
            tests += 1
        equations = [(mask,0) for mask in model.masks]
        rank = {v:j for j,v in enumerate(model.names)}
        for word in range(16):
            pins = [(1<<rank[starts[2]+j],word>>j&1) for j in range(4)]
            ok = solve_rows([*equations,*pins],len(rank)) is not None
            assert ok==(word.bit_count()%2==0)
            boundaries += 1
    return tests,boundaries


def generate(n,edges,seed,transversals):
    rng = Random(seed)
    compiled = ColoringCharts(n,edges)
    leaves = [i for i,shores in enumerate(compiled.modules) if len(shores[0])==4]
    active = {i:s for indices,_ in compiled.interfaces for s,i in enumerate(indices) if i in leaves}
    leaf_rows = set()
    chosen = set()
    for i in leaves:
        shores = compiled.modules[i]
        a = active[i]
        b,c = [j for j in range(3) if j!=a]
        for x,y in product(range(4),repeat=2):
            row = tuple(sorted((shores[a][x],shores[b][y],shores[c][x^y])))
            leaf_rows.add(row)
            if transversals and y==(0,2,3,1)[x]:
                chosen.add(row)
    rows = [tuple(sorted(row)) for row in compiled.rows]
    rng.shuffle(rows)
    labels = list(range(1,compiled.next_name))
    rng.shuffle(labels)
    planting = [rng.randrange(2) for _ in labels]
    signed,marks,uncertain = [],set(),set()
    used = set()
    for j,row in enumerate(rows):
        if row in leaf_rows:
            uncertain.add(j)
        if transversals:
            error = row in chosen
        else:
            error = used.isdisjoint(row) and rng.randrange(4)==0
        if error:
            assert used.isdisjoint(row)
            used.update(row)
            marks.add(j)
        truth = rng.choice((0,3,5,6) if error else (1,2,4,7))
        clause = [labels[v-1] if planting[v-1]==(truth>>k&1) else -labels[v-1]
                  for k,v in enumerate(row)]
        rng.shuffle(clause)
        signed.append(tuple(clause))
    assert marks
    return signed,marks,uncertain,len(leaves)


def actual_errors(rows,word):
    return tuple(j for j,row in enumerate(rows) if sum(word[abs(x)]^(x<0) for x in row)%2==0)


def check_instance(n,edges,seed,transversals):
    rows,planted,unknown,leaves = generate(n,edges,seed,transversals)
    model = PaschRepair(rows)
    found = model.correct()
    assert set(found)==set(range(len(rows)))-unknown
    assert all(value==(j in planted) for j,value in found.items())
    source,stats = model.word()
    errors = actual_errors(rows,source)
    assert errors==stats["matching"]
    assert len({abs(v) for j in errors for v in rows[j]})==3*len(errors)
    assert stats["loss"]==sum(not any(source[abs(v)]^(v<0) for v in row) for row in rows)
    assert 8*stats["loss"]<=stats["mean_eighths"]==2*len(errors)
    assert 32*stats["loss"]<=len(rows)
    if transversals:
        assert stats["list_count"]==4**leaves and len(errors)==4*leaves
    rng = Random(seed-1)
    draws = set()
    for _ in range(2):
        word,marked,count,words = model.uniform_explanation(rng)
        assert count==stats["list_count"] and words>=count and (words//count).bit_count()==1
        assert actual_errors(rows,word)==marked
        assert len({abs(v) for j in marked for v in rows[j]})==3*len(marked)
        draws.add(marked)
    if transversals:
        assert len(draws)==2
    nrows = 0
    for decorated in (False,True):
        size,loss = native_scores(model,source,decorated)
        assert loss==stats["loss"]
        nrows += size
    return Counter(instances=1,ordinary=len(rows),native=nrows,loss=stats["loss"],certified=len(found),
                   matching=len(errors),uniform_draws=2)


def leaf_options():
    table = list(product(range(4),repeat=2))
    choices = set()
    for b,c in product(range(16),repeat=2):
        errors = tuple((x,y,x^y) for x,y in table if (y==(0,2,3,1)[x])^((b>>y^c>>(x^y))&1))
        if all(len({r[j] for r in errors})==len(errors) for j in range(3)):
            choices.add(errors)
    assert len(choices)==4 and all(len(x)==4 for x in choices)
    return len(choices)


def exhaustive_pasch():
    base = [(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
    checks = 0
    for rhs in range(16):
        rows = [(r[0] if rhs>>i&1 else -r[0],*r[1:]) for i,r in enumerate(base)]
        model = PaschRepair(rows)
        counts = Counter()
        for pattern in range(64):
            word = {v:pattern>>(v-1)&1 for v in model.names}
            failed = actual_errors(rows,word)
            if len({abs(x) for j in failed for x in rows[j]})==3*len(failed):
                counts[failed] += 1
        draw,marked,lists,words = model.uniform_explanation(Random(891+rhs))
        assert marked==actual_errors(rows,draw) and marked in counts
        assert lists==len(counts) and words==sum(counts.values())
        checks += 64
    rng = Random(66603)
    outcomes = Counter()
    for _ in range(128):
        private = {x for x in range(6) if rng.randrange(2)}
        forms = [rng.randrange(16) for _ in range(6)]
        group = tuple(i for i in range(4) if rng.randrange(2))
        extendible = model.extends_boundary(group,private,forms)
        for parameters in range(8):
            public = sum(((parameters&(forms[v]>>1)).bit_count()%2)<<v
                         for v in range(6) if v not in private)
            can = any(all(((public|inside)&model.masks[j]).bit_count()%2==0 for j in group)
                      for inside in range(64) if all(not (inside>>v&1) for v in range(6) if v not in private))
            if not can:
                break
        assert extendible==can
        outcomes[extendible] += 1
    assert len(outcomes)==2
    return checks,dict(outcomes)


def main():
    print("Three-position covers, legal incident matchings and leaf-boundary tests",
          cover_check(),local_interfaces(),flush=True)
    print("Distinct lists on one ambiguous transversally marked leaf",leaf_options(),flush=True)
    print("Exhaustive signed-word counts and boundary inclusions",exhaustive_pasch(),flush=True)
    result = Counter()
    for i,(n,edges) in enumerate(((2,[(0,1)]),(3,[(0,1),(1,2),(0,2)]),
                                  (4,list(combinations(range(4),2))))):
        for ambiguous in (False,True):
            counts = check_instance(n,edges,7713+2*i+ambiguous,ambiguous)
            print("Graph size, transversal control, counts",n,ambiguous,dict(counts),flush=True)
            result.update(counts)
    print("Totals",dict(result))


if __name__=="__main__":
    main()
