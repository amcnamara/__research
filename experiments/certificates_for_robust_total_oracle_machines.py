"""Simulate a total table decision using an explicit-reference bit and a bounded change search."""


def simulate(decide, find_change, membership):
    """find_change(word, forbidden) returns a short changing block or None.

    Each reference word is an explicit set of positive addresses. Previously
    read table bits are part of every restriction. A change toggles its sites.
    """
    positive = set()
    tested = set()
    probes = []
    certificates = []
    while True:
        reference = frozenset(positive)
        if not decide(reference):
            change = find_change(reference, frozenset(tested))
            if change is None:
                return False, tuple(probes), tuple(certificates)
            reference = reference.symmetric_difference(change)
        assert decide(reference)
        cover = set()
        blocks = []
        while True:
            change = find_change(reference, frozenset(tested | cover))
            if change is None:
                break
            assert change and change.isdisjoint(tested | cover)
            cover.update(change)
            blocks.append(tuple(sorted(change)))
        certificates.append((reference, tuple(blocks), frozenset(tested)))
        matched = True
        for address in sorted(cover):
            bit = membership(address)
            probes.append((address, bit))
            tested.add(address)
            if bit:
                positive.add(address)
            if bit != (address in reference):
                matched = False
        if matched:
            return True, tuple(probes), tuple(certificates)
