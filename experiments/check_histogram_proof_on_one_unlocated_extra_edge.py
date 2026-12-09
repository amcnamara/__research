"""Run the unlabelled-degree file on a diagonal with one extra denial."""

import argparse
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from check_one_stock_file_on_an_unlabelled_row_histogram import (
    STOCK_SOURCE, build, co_graph, dimacs_rows, labelled_file, permute_mask,
    read_pivots, shore_file, stock, written_checker,
)


def run(upstream, directory):
    assert sha256((upstream / "drat-trim.c").read_bytes()).hexdigest() == STOCK_SOURCE
    stock_bin = upstream / "drat-trim"
    written = written_checker(upstream, directory)
    side = 4
    host, proof, receipt = build(side, 1)
    assert len(receipt.conflicts) == 232
    frozen = directory / "histogram.drat"
    proof.dump(frozen)
    print("Operations, public body/prefix deletions and SHA-256:", len(proof.ops),
          receipt.body_deletions, receipt.prefix_deletions, sha256(frozen.read_bytes()).hexdigest(),
          flush=True)
    del proof
    incumbent = {}
    for name, make, argument in (("shore", shore_file, side), ("cap2", labelled_file, (2,) * side),
                                 ("labelled", labelled_file, (2, 1, 1, 1))):
        prior_host, file, _ = make(argument)
        incumbent[name] = directory / (name + ".drat")
        file.dump(incumbent[name])
        del file, prior_host
    names = len(host.fields) + 3 * len(host.permissions)
    clauses = len(host.clauses) + 8 * len(host.permissions)
    body = f"p cnf {names} {clauses}\n".encode() + dimacs_rows(host.clauses)
    identity = tuple(range(side))
    for k, rows in enumerate((identity, (1, 2, 3, 0))):
        mask = permute_mask(33827, rows, identity)
        path = directory / "received.cnf"
        path.write_bytes(body + dimacs_rows(host.printed_permissions(co_graph(side, mask))))
        trace = directory / "actual.trace"
        ok, _ = stock(stock_bin, path, frozen, ("-f", "-I", "-r", str(trace)))
        first_only, _ = stock(written, path, frozen, ("-f", "-I"))
        assert ok and not first_only
        pivots = read_pivots(trace, receipt.conflicts)
        departures = sum(pivots[c] != c[0] for c in receipt.conflicts)
        assert departures and len(pivots) == 232
        outcomes = {name: stock(stock_bin, path, p, ("-f", "-I"))[0]
                    for name, p in incumbent.items()}
        if k == 0:
            assert not outcomes["shore"] and outcomes["labelled"]
        print("Mask, stock/written, alternate pivots, shore/cap-two/fixed-labelled, original SHA-256:",
              mask, (ok, first_only), departures, outcomes, sha256(path.read_bytes()).hexdigest(),
              flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", type=Path, required=True)
    args = parser.parse_args()
    with TemporaryDirectory(prefix="pnp-one-double-row-") as tmp:
        run(args.upstream.resolve(), Path(tmp))
