"""Hold back old identities, literal frames and domain tags while scoring each returned bit."""

from contextlib import ExitStack
from hashlib import sha256
from unittest.mock import patch

import reading_union_labels_on_punctured_folded_sat_scopes as union_reader
from check_charged_cycles_on_folded_numbered_sat_banks import printed_rows
from check_weighted_majority_on_one_joined_signed_sat_print import literal_loss, switched_source
from exclusive_folded_sat_names_from_signed_components import numbered_two_domain_word
from separating_genuine_folded_sat_mask_names import hidden_overlap_inventory


def input_hash(printed):
    return sha256(''.join(f'{a} {b} {c}\n' for a, b, c in printed).encode()).hexdigest()


def independently_check_origins(held, read):
    by_edge = {edge: record for _, triangle in read.triangles for edge, record in triangle}
    change = {}
    for site, (edge, raw_bank) in held.witness_edges.items():
        record = by_edge[tuple(sorted(map(abs, edge)))]
        # The producer's genuine left representative is one minus this old bit.
        change[site] = record.owner, 1 ^ raw_bank ^ record.bank
    assert set(change[s][0] for s in held.axes) == set(read.axes)
    def received_corner(h):
        return sum((((h >> j & 1) ^ change[site][1]) << read.axes.index(change[site][0]))
                   for j, site in enumerate(held.axes))
    expect = {v: received_corner(h) for v, h in held.origins.items()}
    assert read.component_holes == expect and read.shared == (held.shared,)
    for piece, table in read.points.items():
        ideal = set(range(8)) - {expect[piece[0]]}
        assert table.keys() == ideal and all(expect[v] == expect[piece[0]] for v in piece)
        assert all(word.keys() == set(piece) for word in table.values())
    assert read.union == set(range(8))
    assert sorted(map(len, read.selected.values())) == [1, 3]
    return expect


def compare():
    seen = {}
    baseline_addresses = None
    for exchange in (False, True):
        held = hidden_overlap_inventory(51291, exchange=exchange)
        addresses = tuple(tuple(sorted(tuple(sorted((abs(a), abs(b)))) for a, b in zip(frame[::2], frame[1::2])))
                          for frame in held.frames)
        if baseline_addresses is None:
            baseline_addresses = addresses
        assert addresses == baseline_addresses
        raw = switched_source(held.frames, 1)
        assert len(raw) == 1500 and held.indices == 219
        assert sorted(held.changes) == 2*[3] + 2*[7] + 2*[14] + 2*[21] + 2*[24]
        for decorated in (False, True):
            received = tuple(printed_rows(raw, decorated))
            read = numbered_two_domain_word(received)
            expect = independently_check_origins(held, read)
            a = read.readouts['common'][0][0]
            b = read.readouts['exclusive'][0][0]
            assert {v for v in held.origins if a[v] != b[v]} == ({1378} if exchange else set())
            for candidates in read.readouts.values():
                for word, cost in candidates:
                    assert set(word) == {abs(v) for row in received for v in row}
                    assert literal_loss(received, word) == cost == int(exchange)
            with ExitStack() as stack:
                calls = [stack.enter_context(patch.object(union_reader, name, wraps=getattr(union_reader, name)))
                         for name in ('named_two_sat', 'retained_numbered_word', 'punctured_domain_relations')]
                incumbent, loss = union_reader.overlap_numbered_word(received, 4)
                trace = tuple(c.call_count for c in calls)
            assert trace == (2, 1, 0)
            assert literal_loss(received, incumbent) == loss == (147 if exchange else 133)
            digest = input_hash(received)
            print('exchanged', exchange, 'decorated', decorated, 'rows', len(received), 'sha256', digest,
                  'fixed-minority', tuple(c for _, c in read.readouts['exclusive']),
                  'common', tuple(c for _, c in read.readouts['common']), 'punctured incumbent', loss,
                  'binary/retained/union attempts', trace, 'holes', sorted(expect.items()), 'shared', read.shared)
            if not exchange:
                seen[decorated] = expect
            else:
                assert set(seen[decorated]) == set(expect) and all(seen[decorated][v] != h for v, h in expect.items())


if __name__ == '__main__':
    compare()
