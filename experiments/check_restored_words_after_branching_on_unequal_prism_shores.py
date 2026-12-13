"""Trace the two unequal sign sectors and restore both arms of the cold numbered sampler."""

from collections import Counter, deque
from fractions import Fraction as F
from random import Random

from check_actual_thresholds_in_the_prism_branch_sampler import audit, cases
from check_conditional_weights_of_signed_prism_matching_ports import (
    PairedBundles, checked_repeated_words, received_bundles, signed_price, stream_digest,
)
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_mixed_private_gates_on_the_numbered_prism import dual_source
from check_signed_continuations_on_numbered_prism_ports import minima
from check_two_unmeasured_names_in_a_guarded_sat_prism import spins
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from prism_shore_product_coins import vacant_product_root
from subcritical_draws_on_reversed_prism_activities import BranchReference, Cost, choose_shore


def make(decorated):
    job,_ = dual_source()
    rich,_ = triangle_rich_cubic(job.prism)
    case = independent_set_print(rich,decorated,repeats=1,seed=15919+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case,case.frame(0,Random(9553)))
    obs,query = job.physical(case)
    obs = list(obs)
    Random(15119+decorated).shuffle(obs)
    obs = tuple((ns[::-1] if i%2 else ns,t) for i,(ns,t) in enumerate(obs))
    return reader,case,pins,obs,query,2*len(rich)+31


def receive(data):
    reader,case,pins,obs,query,R=data
    digest = stream_digest(case.native.printed)
    assert digest == {
        1126320: "2dd1f5238e0a62fd20e40e040af315423b350b58d9546db0b57680c0c027efa5",
        1482000: "f8a48dbe38bdb30d1b251d3ee96499a79bad73914b5e0462361f3d3f51b1b556",
    }[len(case.native.printed)]
    assert len(obs)==1244 and R==639
    print("file",len(case.native.printed),digest,query,len(obs),R,flush=True)
    model = BranchReference(reader,pins,obs,weight=grid_weight(COLD_CELL)**R)
    system = PairedBundles(received_bundles(reader.native,model.ref),obs)
    assert model.fiber.lift_count==1<<system.dimension==1<<7613
    return model,system


class Restore:
    """Follow the actual integer draws for one prescribed sequence of hidden bits."""
    def __init__(self,rows,words):
        self.rows = deque(rows)
        self.words = deque(words)
        self.prob = F(1)

    def randrange(self,n):
        weights,key = self.rows.popleft()
        assert sum(weights)==n and weights[key]>0
        self.prob *= F(weights[key],n)
        return sum(weights[:key])

    def choice(self,choices):
        w = self.words.popleft()
        assert choices.count(w)==1
        self.prob /= len(choices)
        return w


def recover(sh,word,law):
    """Invert a word from the literal CSP and replay all private restoration choices."""
    values,words = {},[]
    for i,t in enumerate(sh.tables):
        w = word>>(sh.n+12*i)&4095
        (key,) = [k for k,lst in t.words.items() if w in lst]
        for r,b in zip(t.roots,key,strict=True):
            assert values.setdefault(r,b)==b
        words.append(w)
    oriented = {r:values[r]^sh.frame[r] for r in sh.kernel.active}
    code = tuple(oriented.values())
    steps = [(rows[tuple(values[v] for v in scope)],values[r]) for r,scope,rows in reversed(sh.trace)]
    tape = Restore(steps,words)
    assert sh.restore(oriented,tape)==word and not tape.rows and not tape.words
    return code,law[code]*tape.prob


def original_words(ref,system,query,sh):
    """Assign 12-site blocks to original literal constraints. Factor out untouched triples."""
    n = sh.n
    options = [minima(sh.old>>u&1,sh.old>>v&1) for u,v in ref.ends]
    read = system.owner[query[0]]
    assert read == system.owner[query[1]]
    assert system.rows[read]==system.term[query[0]]^system.term[query[1]]
    checks = []
    for mask,rhs in system.checks:
        active = set()
        for i,choices in enumerate(options):
            part = mask>>(n+12*i)&4095
            values = {(x&part).bit_count()%2 for x in choices}
            if len(values)>1:
                active.add(i)
            elif part:
                rhs ^= next(iter(values))
                mask ^= part<<(n+12*i)
        assert len(active)<=2
        if active:
            checks.append((active,mask,rhs))
        else:
            assert mask==rhs==0
    needed = set().union(*(a for a,_,_ in checks))
    unused = set(range(len(options)))-needed
    x = sh.old
    for i in unused:
        assert sh.tables[i].roots == () and set(sh.tables[i].words[()])==set(options[i])
        assert len({w<<(n+12*i) & (1<<read) for w in options[i]})==1
        x |= options[i][0] << (n+12*i)
    order,ready = [],[]
    while needed:
        def price(i):
            degree = [len(s&needed) for s,_,_ in checks if i in s]
            return degree.count(1),len(degree),-i
        i = max(needed,key=price)
        ready.append([(m,b) for s,m,b in checks if s&needed=={i}])
        order.append(i)
        needed.remove(i)

    def visit(j,y):
        if j==len(order):
            out = (y>>read&1)^system.shifts[read]
            assert all((y&m).bit_count()%2==b for m,b in system.checks)
            yield y,out,3**len(unused)
            return
        i = order[j]
        for z in options[i]:
            w = y | z<<(n+12*i)
            if all((w&m).bit_count()%2==b for m,b in ready[j]):
                yield from visit(j+1,w)
    yield from visit(0,x)


def census(model,system,query):
    cells = []
    for sh in model.shores:
        stats = Counter()
        distribution = audit(sh.kernel,stats)
        outcomes,by_core = Counter(),Counter()
        probability = None
        paths = 0
        for word,outcome,weight in original_words(model.ref,system,query,sh):
            code,p = recover(sh,word,distribution)
            if probability is None:
                probability=p
                assert system.character(system.section(word),query)==outcome
            assert probability==p
            outcomes[outcome] += weight
            by_core[code] += weight
            paths += 1
        z = outcomes.total()
        assert probability==F(1,z) and z*distribution[(0,)*len(sh.frame)]==sh.scalar*sh.kernel.scale
        assert {k:F(w,z) for k,w in by_core.items()}==distribution
        cells.append((outcomes[0],outcomes[1]))
        print("certificate",sh.old,len(sh.frame),sh.scalar,sh.kernel.scale,paths,cells[-1],stats,flush=True)
    assert sorted(cells)==[(0,7232409),(1459620,50301)]
    assert F(sum(a for a,b in cells),sum(a+b for a,b in cells))==F(1802,10793)
    assert sum(F(a,a+b) for a,b in cells)/2==F(9010,18641)
    assert F(7232409**2,8742330)>5900000


class Record:
    def __init__(self,seed):
        self.rng = Random(seed)
        self.events = []

    def randrange(self,n):
        i = self.rng.randrange(n)
        self.events.append(("scalar",n,i))
        return i

    def choice(self,items):
        i = self.rng.randrange(len(items))
        self.events.append(("list",len(items),i))
        return items[i]


class Playback:
    def __init__(self,events):
        self.events = deque(events)

    def read(self,kind,n):
        k,b,i = self.events.popleft()
        assert k==kind and b==n and 0<=i<(1<<n if k=="bits" else n)
        return i

    def randrange(self,n):
        return self.read("scalar",n)

    def choice(self,items):
        return items[self.read("list",len(items))]

    def getrandbits(self,n):
        return self.read("bits",n)


def forced(model):
    """Two false collision tests followed by one hit through different shore lotteries."""
    a,b = model.law.q.as_integer_ratio()
    n = model.law.N
    ground_side = {}
    for seed in range(500):
        tape,work = Record(seed),Cost()
        sh = choose_shore(model.shores,tape,work,vacant_product_root)
        p = len(sh.kernel.active)
        ground_side.setdefault(p,[]).append((sh,tape.events,work.rounds))
        if ground_side.get(0) and len(ground_side.get(4,[]))>=2:
            break
    sh,prefix,rounds = ground_side[4][0]
    _,second,extra = ground_side[4][1]
    assert prefix!=second and max(rounds,extra)>4
    other,mirror,_ = ground_side[0][0]
    r,t = Record(1164),Record(1165)
    base = sh.draw_exact(r,Cost())
    opposite = other.draw_exact(t,Cost())
    change = r.events.copy()
    j = next(j for j,(k,m,i) in enumerate(change) if k=="list" and m>1)
    k,m,i = change[j]
    change[j] = k,m,(i+1)%m
    first = prefix+r.events
    alternatives = [mirror+t.events,prefix+change,second+r.events]
    for events,test in zip(alternatives,("different","private","equal"),strict=True):
        run = Playback(events)
        w = choose_shore(model.shores,run,Cost(),vacant_product_root).draw_exact(run,Cost())
        assert not run.events and model.law.energy(w)==model.law.floor
        assert (base==w)==(test=="equal")
        assert (opposite==w)==(test=="different")
        if test=="private":
            assert (base^w).bit_length()>sh.n and not ((base^w)&((1<<sh.n)-1))
    support = 0
    for _,mask,_ in model.fiber.logical:
        support |= mask
    valid = [base^(1<<i) for i in range(n) if not support>>i&1
             and model.law.energy(base^(1<<i))==model.law.floor+1]
    assert len(valid)>=3 and support
    def hot(w):
        return [("scalar",b+(a<<n),b),("bits",n,w)]
    events = hot(base^(support&-support))+hot(base)
    for w,tail in zip(valid[:3],alternatives,strict=True):
        events += hot(w)+[("scalar",1,0)]+first+tail
    events.append(("bits",model.ref.sites,Random(9983).getrandbits(model.ref.sites)))
    tape,work = Playback(events),Cost()
    named = model.draw(tape,work=work)
    assert not tape.events and work.hot_proposals==5 and work.collisions==1
    assert spins(model,named)==valid[2]
    return named,work


def run(data):
    reader,case,pins,obs,query,R = data
    model,system = receive(data)
    census(model,system,query)
    work = Cost()
    direct = model.draw(Random(9457),work=work)
    assert work.hot_proposals==0
    words = []
    for delta,(named,stats) in enumerate(((direct,work),forced(model))):
        x = spins(model,named)
        assert model.law.energy(x)==model.law.floor+delta
        cost,w = reader.native.complete(named)
        raw = {abs(reader.native.mapping[v]):w[abs(reader.native.mapping[v])] for v in reader.native.sites}
        assert signed_price(reader,case,pins,obs,raw)==(cost,w)
        print("draw",delta,stats,cost,w[query[0]]^w[query[1]],flush=True)
        words.append(w)
    receipt = checked_repeated_words(reader.native,reader.fibers.pinned,R,words)
    assert receipt == {
        1126320: (680808,204959689,388060560,(1835135,1900952)),
        1482000: (680808,266232409,510606000,(1937992,1885594)),
    }[len(case.native.printed)]
    print("registered",receipt,flush=True)
    return receipt


if __name__=="__main__":
    cases()
    for layout in (False,True):
        run(make(layout))
