"""Test odd-support decoding, signed single-site damage and literal two-bank word costs."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_two_damaged_sites_on_the_numbered_compact_sat_source import (
    certify_relaxation, outer_input, recover_printed_junctions, single_site_relaxation, verify_votes,
)
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, local_word, project
from opposed_endpoint_choices_on_compact_sat_stars import complete_printed_exterior, price_exterior
from partial_three_shore_sat_words_from_received_cell_choices import partial_matching_word
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def parity(mask):
    return mask.bit_count() % 2


def response(kind, mask):
    return parity(mask) if kind == "character" else int(mask.bit_count() >= 2)


def read_three(mask, points):
    return sum(((mask >> v) & 1) << i for i, v in enumerate(points))


@cache
def spectrum(table):
    size = len(table)
    return {s: c for s in range(size)
            if (c := F(sum((-1)**(b ^ parity(s & x)) for x, b in enumerate(table)), size))}


def projected_set(s, bins):
    result = 0
    for j, label in enumerate(bins):
        if (s >> j) & 1:
            result ^= 1 << label
    return result


def three_bit_checks():
    kinds = ("character", "majority")
    tables = {k: tuple(response(k, x) for x in range(8)) for k in kinds}
    assert spectrum(tables["character"]) == {7: 1}
    assert spectrum(tables["majority"]) == {1: F(1,2), 2: F(1,2), 4: F(1,2), 7: F(-1,2)}
    assert all(tab[x] != tab[7 ^ x] for tab in tables.values() for x in range(8))
    channels = 0
    for bins in product(range(2), repeat=3):
        for f in range(4):
            forced = sum((1 ^ ((f >> b) & 1)) << j for j, b in enumerate(bins))
            optional = 7 ^ forced
            for e in (F(0), F(1, 1 << 25), F(1, 8), F(1,2)):
                for tab in tables.values():
                    corr = sensitivity = F(0)
                    for flags in range(8):
                        if flags & forced:
                            continue
                        a = flags.bit_count()
                        prob = e**a * (1-e)**(optional.bit_count()-a) / 8
                        for x in range(8):
                            h = x ^ forced
                            corr += prob * (-1)**(tab[x] ^ tab[h ^ flags])
                            sensitivity += prob * (tab[h] != tab[h ^ flags])
                    coeff = spectrum(tab)
                    assert corr == sum(c*c*(-1)**parity(s & forced)*
                                       (1-2*e)**((s & optional).bit_count()) for s,c in coeff.items())
                    assert sensitivity == sum(c*c*(1-(1-2*e)**((s & optional).bit_count()))/2
                                              for s,c in coeff.items())
                    for d in (1,3):
                        tail = sum(c*c for s,c in coeff.items() if s.bit_count() > d)
                        assert sensitivity <= min(d*e,F(1,2)) + tail/2
                    channels += 1
    # Allow different signed right questions and independent draws of the supports.
    # All folded three-bit truth tables and all binary projections at each question.
    tables = [bits + tuple(1-v for v in reversed(bits)) for bits in product((0,1), repeat=4)]
    laws = []
    for tab in tables:
        for bins in product(range(2), repeat=3):
            odd, point, low = Counter(), Counter(), Counter()
            for s,c in spectrum(tab).items():
                picks = [i for i in range(3) if s >> i & 1]
                assert len(picks) % 2 == 1
                h = projected_set(s, bins)
                assert h
                odd[h] += c*c
                if len(picks) == 1:
                    low[h] += c*c
                for i in picks:
                    point[bins[i]] += c*c / len(picks)
            direct = []
            for f in range(4):
                forced = sum((1 ^ ((f >> b) & 1)) << j for j,b in enumerate(bins))
                direct.append(F(sum((-1)**(tab[x] ^ tab[x ^ forced]) for x in range(8)),8))
            laws.append((direct, odd, point, low))
    comparisons = 0
    def dot(a, b):
        return sum(value*b[key] for key,value in a.items())
    for a, b in product(laws, repeat=2):
        coll = sum(x*y for x,y in zip(a[0],b[0]))/4
        assert coll == dot(a[1], b[1])
        assert coll <= 9*dot(a[2],b[2])
        assert dot(a[3],b[3]) <= dot(a[2],b[2])
        assert coll <= dot(a[2],b[2]) + (1-a[3].total()) + (1-b[3].total())
        comparisons += 1
    for d in range(1,24,2):
        # All noncommon fibers have even multiplicity on precisely one side.
        first = [0]+[1]*(d-1)
        second = [0]+[2]*(d-1)
        assert projected_set(2**d-1,first) == projected_set(2**d-1,second) == 1
        assert sum(x==y for x in first for y in second) == 1
    return channels, comparisons


def signed_domains(source):
    occurrences, holes = defaultdict(list), defaultdict(set)
    for row in source:
        scope = tuple(sorted(map(abs,row)))
        corner = local_word(scope, {abs(lit): int(lit < 0) for lit in row})
        for v in scope:
            occurrences[v].append((scope,corner))
        holes[scope].add(corner)
    assert all(len(rows)==5 for rows in occurrences.values())
    return occurrences, holes


def native_packets(source, noise_bits, seed):
    rng = Random(seed)
    occurrences, holes = signed_domains(source)

    @cache
    def points(scopes):
        allowed = [y for y in range(64) if all((y >> (3*j) & 7) not in holes[s]
                                                 for j,s in enumerate(scopes))]
        # All three evaluation points survive EVERY signing on these scopes.
        triple = Random(repr(scopes)).sample(allowed, 3)
        return tuple(triple)

    names, addresses, rows = {}, {}, []
    noisy_changes = Counter()
    seen_signed = set()
    samples = 8
    sites = sorted(occurrences)
    for k in range(samples):
        # Tagged copies are distinct; these two old neighborhoods are disjoint too.
        while True:
            u = tuple(rng.sample(sites,2))
            neighborhoods = [{v for s,_ in occurrences[site] for v in s} for site in u]
            if neighborhoods[0].isdisjoint(neighborhoods[1]):
                break
        f0 = rng.randrange(1,8)
        star = []
        used = set()
        for bank,f in enumerate((f0, 15 ^ f0)):
            for j in range(15):
                signed = [rng.choice(occurrences[site]) for site in u]
                scopes, corners = zip(*signed)
                seen_signed.add(tuple(signed))
                bins = tuple(s.index(site) for s,site in zip(scopes,u))
                domain = sum(1<<y for y in range(64)
                             if all(y >> (3*i) & 7 != bad for i,bad in enumerate(corners)))
                assert domain.bit_count() == 49
                optional = sum(1<<y for y in range(64) if (f >> project(y,bins)) & 1) & domain
                while True:
                    g = rng.getrandbits(64) & domain
                    noise = optional
                    for _ in range(noise_bits):
                        noise &= rng.getrandbits(64)
                    # A positive-probability conditional draw at the registered tiny level.
                    active = [y for y in points(scopes) if optional >> y & 1]
                    if j == 0 and active:
                        noise = 1 << rng.choice(active)
                    h0 = g ^ (domain ^ optional)
                    h = h0 ^ noise
                    keys = [(scopes, min(v, domain ^ v)) for v in (g,h)]
                    if len(set(keys)) == 2 and used.isdisjoint(keys):
                        break
                used.update(keys)
                pair = []
                for v,key in zip((g,h),keys):
                    name = names.setdefault(key, 2*samples+1+len(names))
                    addresses[name] = read_three(key[1],points(scopes))
                    for kind in ("character","majority"):
                        assert response(kind,read_three(v,points(scopes))) == (
                            response(kind,addresses[name]) ^ (v != key[1]))
                    pair.append(name if v==key[1] else -name)
                for kind in ("character","majority"):
                    noisy_changes[kind] += (response(kind,read_three(h,points(scopes))) !=
                                            response(kind,read_three(h0,points(scopes))))
                star.append(pair)
        for partner in (0,1):
            p = 1+2*k+partner
            s = (-1)**partner
            rows.extend((p if j<15 else -p,s*a,s*b) for j,(a,b) in enumerate(star))
    assert min(noisy_changes.values()) > 0 and len(rows)==60*samples
    assert len({tuple(s for s,_ in r) for r in seen_signed}) < len(seen_signed)
    tables = [{v:response(kind,bits) for v,bits in addresses.items()}
              for kind in ("character","majority")]
    # Independently choose one of two point reads once per named mask.
    tables.append({v:(bits >> rng.randrange(2)) & 1 for v,bits in addresses.items()})
    report = []
    for decorated in (False,True):
        printed = [cl for block in print_native(rows,decorated)[2] for cl in block]
        hidden, switch = transformed(printed, rng)
        prices = []
        for exterior in tables:
            raw = price_exterior(rows, exterior)
            literal = {abs(switch[v]): bit ^ (switch[v]<0) for v,bit in exterior.items()}
            word, physical = complete_printed_exterior(hidden,literal)
            assert word.keys()=={abs(lit) for cl in hidden for lit in cl}
            assert literal_score(hidden,word)==literal_score(rows,raw.word)==physical.failed_rows==raw.failed_rows
            prices.append(raw.failed_rows)
        report.append((decorated,len(hidden),len(word),tuple(prices)))
    assert report[0][-1]==report[1][-1]
    return len(seen_signed), dict(noisy_changes), report


if __name__ == "__main__":
    print("exact folded channels, independent two-question comparisons", three_bit_checks(), flush=True)
    for decor in (False, True):
        printed = outer_input(decor)
        source, kind, mapping = recover_printed_junctions(printed)
        assert len(source)==5670 and len({abs(v) for r in source for v in r})==3402
        received = partial_matching_word(source)
        counts = verify_votes(source,received.labels,received.word)
        assert counts == (3400,2,0) and literal_score(source,received.word)==2
        assert literal_score(printed,_physical_word(printed,source,kind,mapping,received.word,2))==2
        character = SharedRightCharacters(source,received.word)
        scope_loss = sum(local_word(scope,character.word) not in character.allowed[scope]
                         for scope in (tuple(sorted(map(abs,row))) for row in source))
        assert not character.patched and scope_loss==2
        print("attained signed collision counts, compatible-center exceptions",counts,scope_loss,flush=True)
        for bits in (3,25):
            trace = native_packets(source,bits,337+bits)
            expected = {3:(33,30,45), 25:(32,27,40)}[bits]
            assert trace[2] == [(False,9120,5297,expected),(True,12000,6737,expected)]
            print("literal signed bank packets",decor,bits,trace,flush=True)
        assert single_site_relaxation(source,include_core=True)=="unsat"
        print("all five signed occurrences relaxed",decor,len(printed),
              certify_relaxation(source,include_core=True),flush=True)
