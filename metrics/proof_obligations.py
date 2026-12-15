"""Inspect the candidate implications in OBLIGATIONS.md without inferring a proof."""

import argparse
import re
import subprocess
import sys
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parents[1]
FILE = "OBLIGATIONS.md"
PIN = re.compile(
    r"https://github\.com/amcnamara/__research/blob/([0-9a-f]{40})/([^#)\s]+)"
)
STATES = {"open", "argued", "reviewed", "external", "refuted"}


class Claim(NamedTuple):
    statement: str
    status: str
    lean: str
    evidence: str


class Route(NamedTuple):
    scope: str
    conclusion: str
    needs: tuple


def table(text, heading, width):
    parts = text.split(f"\n## {heading}\n")
    if len(parts) != 2:
        raise ValueError(f"expected one {heading} table")
    lines = parts[1].split("\n## ", 1)[0].strip().splitlines()
    if len(lines) < 3:
        raise ValueError(f"empty {heading} table")
    rows = {}
    for line in lines[2:]:
        cells = [c.strip() for c in line.split("|")[1:-1]]
        if (
            not line.startswith("|")
            or not line.endswith("|")
            or len(cells) != width
            or not all(cells)
        ):
            raise ValueError(f"malformed {heading} row {line!r}")
        key, *values = cells
        if key in rows or not re.fullmatch(r"[A-Za-z][A-Za-z0-9-]*", key):
            raise ValueError(f"invalid or duplicate ID {key}")
        rows[key] = values
    return rows


def parse(text):
    claims = {}
    for key, values in table(text, "Claims", 5).items():
        c = Claim(*values)
        if c.status not in STATES or c.lean not in {"none", "parts", "full"}:
            raise ValueError(f"{key} has an unknown status")
        pins = set(PIN.findall(c.evidence))
        if c.status in {"argued", "reviewed", "refuted"} and not any(
            p.endswith(".md") for _, p in pins
        ):
            raise ValueError(f"{key} requires pinned reasoning")
        if c.status == "reviewed":
            reviews = re.findall(r"\[review\]\(" + PIN.pattern, c.evidence)
            if (
                len(reviews) != 1
                or not reviews[0][1].endswith(".md")
                or not any(
                    path.endswith(".md") and sha != reviews[0][0] for sha, path in pins
                )
            ):
                raise ValueError(f"{key} requires a separate pinned review")
        if c.lean != "none" and not any(p.endswith(".lean") for _, p in pins):
            raise ValueError(f"{key} requires a pinned Lean source")
        if c.lean == "full" and c.status in {"open", "external"}:
            raise ValueError(f"{key} still has an unmet obligation")
        claims[key] = c
    routes = {}
    for key, (scope, conclusion, required) in table(text, "Routes", 4).items():
        needs = tuple(s.strip() for s in required.split(","))
        if len(set(needs)) != len(needs) or set(needs) - claims.keys():
            raise ValueError(f"{key} has duplicate or unknown prerequisites")
        if scope not in {"primary", "conditional"} or ("PBQP" in needs) != (
            scope == "conditional"
        ):
            raise ValueError(f"{key} must distinguish the external premise")
        routes[key] = Route(scope, conclusion, needs)
    if "PBQP" not in claims or claims["PBQP"].status != "external":
        raise ValueError("keep PBQP explicit as the external premise")
    return claims, routes


def changes(previous, current):
    old, paths = previous
    claims, routes = current
    if old.keys() - claims.keys() or paths.keys() - routes.keys():
        raise ValueError("retain prior claim and route IDs, including failed ones")
    if any(routes[k] != p for k, p in paths.items()):
        raise ValueError(
            "use a new route ID for a different dependency set or conclusion"
        )
    for key, c in old.items():
        now = claims[key]
        if c.statement != now.statement:
            raise ValueError(f"{key} changed scope or wording. Use a new claim ID")
        if c.status != now.status or c.lean != now.lean:
            users = (
                ", ".join(k for k, r in paths.items() if key in r.needs)
                or "side result"
            )
            yield f"{key} {c.status} → {now.status}, Lean {c.lean} → {now.lean} ({users})"
        elif c.evidence != now.evidence:
            yield f"{key} evidence changed at the same status"
    for key in sorted(claims.keys() - old.keys()):
        yield f"Added claim {key} ({claims[key].status})"
    for key in sorted(routes.keys() - paths.keys()):
        yield f"Alternative {key} requires {', '.join(routes[key].needs)}"


def report(claims, routes):
    for name, route in routes.items():
        pending = [
            f"{k} [{claims[k].status}]"
            for k in route.needs
            if claims[k].status != "reviewed"
        ]
        yield f"{route.scope}  {name}  " + (
            ", ".join(pending) or "check the entire implication now"
        )
    used = {k for r in routes.values() for k in r.needs}
    for k in sorted(claims.keys() - used):
        yield f"outside routes  {k} [{claims[k].status}]"


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def read(rev):
    if not rev:
        return (ROOT / FILE).read_text()
    sha = git("rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}")
    return git("show", f"{sha}:{FILE}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--since", help="compare with an earlier Git revision containing the register"
    )
    parser.add_argument(
        "--at", help="use this recorded revision instead of the working file"
    )
    args = parser.parse_args()
    current = parse(read(args.at))
    for sha, path in sorted(
        {pair for c in current[0].values() for pair in PIN.findall(c.evidence)}
    ):
        git("cat-file", "-e", f"{sha}:{path}")
    if args.since:
        delta = list(changes(parse(read(args.since)), current))
        print("\n".join(delta) or "No recorded obligation changes.")
    print("\n".join(report(*current)))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, subprocess.CalledProcessError, OSError) as exc:
        sys.exit(str(exc))
