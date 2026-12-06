"""Blind two-printer degree checks, held domain alignment, and independent full-word scoring."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

import reading_exact_mask_origins_from_the_numbered_sat_display as complete_reader
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from folded_sat_degree_probe_on_512_distinct_partners import degree_inventory
from packed_numbered_words_on_physical_sat_conflicts import PackedNative, chunks
from reading_a_numbered_and_degree_from_folded_sat_clauses import UnequalArmSizes, packed_and_degree_word
from reading_exclusive_domains_on_the_complete_folded_sat_display import numbered_exclusive_word


PRINT_HASHES = {
    (224, False, False): (
        "5688fd1f0e0963183b75fc844e2a633d5446b55648e72b9cde86121a7ddb7df0",
        "a9f8f580fafb045da987a9eef25ea8c24a272c1b00de1c118bcb2bbb48738f68"),
    (512, True, False): (
        "6686ebcdeb34cc6bd032d2d756c5c1e134b9273ee4d8a70ae245577c351af5ff",
        "263025e490973c4002d3349bdf4a1d2a8bde3b3fd5c31fead8f37b4a9e2a1ca1"),
    (224, False, True): (
        "edec5c4c5f2adf80005722f169560887fef8dcb1aa23db08675315b9dd1ca2ed",
        "27429aa771aeb4369f07eda36e59e3bd4951da0a64bbf97b6f3f9d67410515c7"),
}


def check_domains(held, read):
    marked = {edge:r for _,triangle in read.triangles for edge,r in triangle}
    axis = {}
    for site,(pair,side) in held.anchors.items():
        r = marked[tuple(sorted(map(abs,pair)))]
        axis[site] = r.owner, 1 ^ side ^ r.bank
    assert set(read.axes) == {v for v,_ in axis.values()}
    def profile(h):
        point = sum(((h>>j & 1) ^ axis[v][1]) << read.axes.index(axis[v][0])
                    for j,v in enumerate(held.axes))
        return point & 7, point >> 3
    expected = {v:profile(h) for v,h in held.origins.items()}
    assert len(expected) == 522 and expected == read.membership == read.baseline_membership
    assert all((h,0) in held.possible_origins[v] and (1-h,0) not in held.possible_origins[v]
               for v,h in held.origins.items())
    assert read.shared.keys() == {held.hub} and set(read.index_anchors) == set(held.index_anchors)
    assert sorted(read.optional) == [9,40]
    assert list(read.shared.values())[0][1:] == (511,512)
    assert sorted(map(len,read.supports['minority'].values())) == [3,7]
    assert sorted(map(len,read.supports['majority'].values())) == [1,1]
    # The reference edge defines frame bit zero on the producer's true AND=1 arm.
    i,j = held.axes[1],held.axes[4]
    for a,b in ((0,0),(0,1),(1,0),(1,1)):
        coords = sorted(((axis[i][0], a ^ axis[i][1]),(axis[j][0], b ^ axis[j][1])))
        assert read.truth[tuple(val for _,val in coords)] == 1 ^ int(a == b == 0)


def literal_score(native,word):
    dense = np.zeros(native.anchor+word.private_bits.size+1,dtype=np.uint8)
    dense[word.source_names] = word.source_bits
    dense[native.anchor+1:] = word.private_bits.ravel()
    total = 0
    for panel in chunks(native.rows):
        unsatisfied = dense[np.abs(panel)] == (panel < 0)
        total += int(np.sum(unsatisfied[:,0] & unsatisfied[:,1] & unsatisfied[:,2]))
    return total


def verify(alphabet, exchange, full_prior=False):
    held = degree_inventory(alphabet=alphabet,exchange=exchange)
    duplicate = degree_inventory(alphabet=alphabet,exchange=exchange,duplicate=True)
    assert (held.distinct_unindexed_partners, duplicate.distinct_unindexed_partners) == (512,511)
    assert (held.indices,duplicate.indices) == (alphabet,alphabet+1)
    assert len(held.hub_domains) == 4
    assert held.least_spoke_change >= 2 and held.frames == duplicate.frames and held.swaps == duplicate.swaps
    raw = held.ordinary()
    with TemporaryDirectory(prefix='sat-degree-') as work:
        for decorated in (False,True):
            path = Path(work)/'received.i32'
            sha = write_native(path,raw,decorated)
            key = alphabet,exchange,False
            if key in PRINT_HASHES:
                assert sha == PRINT_HASHES[key][int(decorated)]
            # Only the received signed little-endian triples and the compiler's fixed I enter.
            read = packed_and_degree_word(path,alphabet=alphabet,compare_separator=True)
            check_domains(held,read)
            native = PackedNative(path)
            assert native.decorated == decorated and native.raw.rows == tuple(raw)
            measured = {}
            for name,results in read.words.items():
                costs = tuple(literal_score(native,word) for word,_ in results)
                assert costs == tuple(paid for _,paid in results)
                measured[name] = costs
            assert measured['majority'] == (0,0) and max(measured['minority']) < 45*len(held.frames)/16
            if key in PRINT_HASHES:
                cost, extra = (3,53) if alphabet == 224 else (2,59)
                assert measured['minority'] == (cost,cost)
                assert sum(len(s) > 1 for s in held.possible_origins.values()) == extra
            # Execute the original first bank solve on the same independently validated bytes.
            sites = {abs(v) for _,a,b in native.raw.rows for v in (a,b)}
            ext = named_two_sat(sites, [(a,b) for p,a,b in native.raw.rows if p>0])
            assert ext is not None
            earlier,loss = native.word(ext,0)
            assert loss == literal_score(native,earlier) == 0
            if full_prior:
                # The numbered entry materializes its displayed clauses as Python integers.
                with patch.object(complete_reader,'numbered_exclusive_word',wraps=numbered_exclusive_word) as prior, \
                     patch.object(complete_reader,'occurrence_weighted_numbered_word',side_effect=AssertionError), \
                     patch.object(complete_reader,'numbered_and_degree_word',side_effect=AssertionError):
                    old,old_loss = complete_reader.numbered_degree_word((tuple(map(int,row)) for row in native.rows),
                                                                       4,alphabet=alphabet)
                assert prior.call_count == 1
                assert old_loss == 0 and all(old[int(v)] == earlier[int(v)] for v in earlier.source_names)
                for j,bit in enumerate(earlier.private_bits.flat,native.anchor+1):
                    assert old[j] == bit
            print('I', alphabet, 'exchange', exchange, 'pivots', len(held.frames), 'clauses', len(native.rows),
                  'digest', sha, 'hub', held.hub, 'arms', read.optional, 'labels', len(read.membership),
                  'complete words', measured, 'prior',loss,'full prior',full_prior, flush=True)


def unequal_control(alphabet):
    held = degree_inventory(alphabet=alphabet,unequal=True)
    assert held.hub_domains == ((1,0),) and held.distinct_unindexed_partners == 512
    with TemporaryDirectory(prefix='sat-unequal-degree-') as work:
        for decorated in (False,True):
            path = Path(work)/'received.i32'
            sha = write_native(path,held.ordinary(),decorated)
            if (alphabet,False,True) in PRINT_HASHES:
                assert sha == PRINT_HASHES[alphabet,False,True][int(decorated)]
            try:
                packed_and_degree_word(path,alphabet=alphabet)
            except UnequalArmSizes as stop:
                assert sorted(tuple(sorted(p)) for p in stop.sizes) == [(9,40),(12,37)]
                assert stop.tight.keys() == {held.hub} and not stop.conservative
                assert stop.tight[held.hub][1:] == (511,512)
            else:
                raise AssertionError("the unequal one-domain example passed the small-cap rule")
            native = PackedNative(path)
            sites = {abs(v) for _,a,b in native.raw.rows for v in (a,b)}
            word = named_two_sat(sites,[(a,b) for p,a,b in native.raw.rows if p>0])
            assert word is not None
            output,loss = native.word(word,0)
            assert loss == literal_score(native,output) == 0
            print('Unequal signed positive-size control',alphabet,len(native.rows),sha,
                  'exclusive source hub',held.hub,'tight cap false positive 512/511, true largest cap 4095',
                  'ordinary binary word',loss,flush=True)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--alphabet',type=int,choices=(224,512),default=224)
    ap.add_argument('--exchange',action='store_true')
    ap.add_argument('--full-prior',action='store_true')
    ap.add_argument('--unequal',action='store_true')
    options = ap.parse_args()
    if options.unequal:
        unequal_control(options.alphabet)
    else:
        verify(options.alphabet,options.exchange,options.full_prior)
