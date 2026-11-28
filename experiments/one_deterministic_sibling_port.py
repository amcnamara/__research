"""Construct a single native port query on the doubled incidence reduction."""

import argparse
from collections import Counter
import json
from pathlib import Path

from anchoring_one_copy_port_array import calibrated_prefix, profile


def sibling_mask(rows, target=None):
    """Return a one-based measured port and the ordered pins on copy one's ports.

    Rows contain signed one-based variables. The optional target is an occurrence
    index, also one-based. A null mask entry denotes the measured free bit.
    """
    if any(not 1 <= len(row) <= 3 or not all(row)
           or len(set(map(abs, row))) != len(row) for row in rows):
        raise ValueError("expected proper clauses of width one through three")
    owners = [abs(lit) for row in rows for lit in row]
    degrees = Counter(owners)
    offset = 0
    for row in rows:
        for pos, literal in enumerate(row):
            port = offset + pos
            if target is not None and target != port+1:
                continue
            if len(row) < 2 or degrees[abs(literal)] < 2:
                continue
            baseline, _ = calibrated_prefix(rows, owners)
            pins = list(baseline)
            for i, owner in enumerate(owners):
                if owner == abs(literal):
                    pins[i] = 1
            other = 0 if pos else 1
            pins[offset+other] = int(row[other] > 0)
            pins[port] = None
            return {"port": port+1, "helper_port": offset+other+1, "pins": pins}
        offset += len(row)
    raise ValueError("need a port in a nonunary row whose variable occurs at least twice")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--instance", type=Path, help="JSON object containing signed rows")
    parser.add_argument("--port", type=int, help="measure this one-based occurrence")
    args = parser.parse_args()
    if args.instance:
        print(json.dumps(sibling_mask(json.loads(args.instance.read_text())["rows"], args.port)))
        return
    rows = ((1, 2, 3), (2, -1, 3), (1, -2, -3))
    owners = [abs(lit) for row in rows for lit in row]
    baseline, e = calibrated_prefix(rows, owners)
    assert 0 <= e <= 2 and e == sum(baseline) - profile(rows, owners, baseline)
    for j in range(1, len(owners)+1):
        result = sibling_mask(rows, j)
        mask = result["pins"]
        assert result["port"] == j and mask[j-1] is None and mask.count(None) == 1
        assert all(bit == 1 for i, bit in enumerate(mask)
                   if i != j-1 and owners[i] == owners[j-1])
        h = result["helper_port"]-1
        assert h//3 == (j-1)//3 and owners[h] != owners[j-1]
        assert mask[h] == int(rows[h//3][h%3] > 0)
        for bit in (0, 1):
            actual = tuple(bit if p is None else p for p in mask)
            assert abs(sum(actual) - profile(rows, owners, actual) - e) <= 12
    assert sibling_mask(rows) == sibling_mask(rows, 1)
    print("Checked all nine eligible ports, their signed helpers, and 18 completed anchors.")


if __name__ == "__main__":
    main()
