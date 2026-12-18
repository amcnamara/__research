"""Build the numbered manuscript catalogue from its editorial register and the research archive."""
import argparse
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
import hashlib
from itertools import chain
import json
import re
import subprocess
from urllib.parse import quote

from update_research_tree import (HTML, LEDGER, LEGACY_REV, ROOT, decision_names, prefix, protect_legacy,
                                  publication_entry, read_model, reviewed_entries, table)

CAT = ROOT / "catalogue"
REPO = "https://github.com/amcnamara/__research"
ATLAS = "https://amcnamara.github.io/__research/"
SOURCE = "https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/overview.tex"
# Upstream subject numbers and the display order in the overview.
SUBJECTS = {
    1: "Number theory", 3: "Algebraic and complex geometry", 10: "Real and complex analysis",
    8: "Convex and metric geometry", 14: "Theoretical computer science",
    12: "Dynamical systems and ergodic theory", 13: "Combinatorics", 2: "Algebra",
    15: "Probability and statistical mechanics", 6: "Mathematical logic", 5: "Group theory",
    17: "Mathematical physics", 16: "Operator algebras", 4: "Topology",
    11: "Functional analysis", 7: "Differential geometry", 9: "Partial differential equations",
}
SECTIONS = ("Research notes", "Research map", "Dependency register", "Lean files",
            "Experiments and supporting data")


def git(*args, data=None):
    return subprocess.check_output(["git", "-C", ROOT, *args], input=data)


def blobs(specs):
    """Read many indexed or revision-pinned objects in one Git process."""
    specs = list(specs)
    raw = git("cat-file", "--batch", data="".join(s + "\n" for s in specs).encode())
    offset = 0
    for spec in specs:
        end = raw.index(b"\n", offset)
        header = raw[offset:end].split()
        if len(header) != 3 or header[1] != b"blob":
            raise ValueError(f"missing source {spec}")
        size = int(header[2])
        yield raw[end + 1:end + 1 + size].decode("utf-8")
        offset = end + 2 + size


def section(path):
    p = PurePosixPath(path)
    area = p.parts[0]
    if (area in {"branches", "research", "archive"} and p.suffix == ".md") or path == "INVESTIGATION.md":
        return SECTIONS[0]
    if p.suffix == ".lean" and (area in {"lean", "PhysicalPnp", "scripts", "experiments"} or len(p.parts) == 1):
        return SECTIONS[3]
    if area in {"experiments", "scripts"} and p.suffix in {".py", ".cpp", ".json", ".tsv", ".gz"}:
        return SECTIONS[4]
    return None


@dataclass
class Record:
    title: str
    section: str
    href: str
    detail: str = ""


def archived_passages():
    seen = set()
    for key, rev, number in table(CAT / "archived-passages.tsv", ["record", "revision", "line"]):
        if key in seen or not re.fullmatch(r"[a-f0-9]{40}", rev) or not re.fullmatch(r"[1-9][0-9]*", number):
            raise ValueError(f"invalid archived passage {key} at {rev}:{number}")
        seen.add(key)
        if git("cat-file", "-t", rev).strip() != b"commit":
            raise ValueError(f"archived passage revision is not a commit: {rev}")
        git("merge-base", "--is-ancestor", rev, "HEAD")
        index = next(blobs([rev + ":graph/index.md"])).splitlines()
        n = int(number)
        if n > len(index) or not index[n - 1] or index[n - 1][0] in "|#":
            raise ValueError(f"missing prose for {key} at {rev}:graph/index.md:{n}")
        line = index[n - 1]
        if key != "passage/" + hashlib.sha256(line.encode()).hexdigest()[:16]:
            raise ValueError(f"archived passage digest mismatch for {key}")
        yield rev, n, line, True


def inventory():
    page = HTML.read_text()
    model = read_model(page)
    tracked = set(git("ls-files", "-z").decode().rstrip("\0").split("\0"))
    moves = {}
    for previous, current in table(CAT / "archive-moves.tsv", ["previous", "current"]):
        if (not previous.startswith("archive/") or not current.startswith("archive/")
                or previous in tracked or previous in moves or current not in tracked):
            raise ValueError(f"invalid archive move {previous} -> {current}")
        moves[previous] = current
    versions = {}
    for commit in model["commits"]:
        for status, path in commit["files"]:
            if status != "D" and path not in tracked and section(path):
                versions[path] = commit["rev"]
    paths = sorted({p for p in tracked if section(p)} | (versions.keys() - moves.keys()))
    specs = [versions.get(p, "") + ":" + p for p in paths]
    # Verify historical artifacts even when we only need their filenames.
    info = git("cat-file", "--batch-check=%(objecttype)", data=("\n".join(specs) + "\n").encode())
    for spec, kind in zip(specs, info.splitlines(), strict=True):
        if kind != b"blob":
            raise ValueError(f"unresolvable artifact {spec}")
    notes = [p for p in paths if section(p) == SECTIONS[0]]
    bodies = dict(zip(notes, blobs(versions.get(p, "") + ":" + p for p in notes), strict=True))
    items = {}
    for p in paths:
        href = "../../" + quote(p)
        if p in versions:
            href = f"{REPO}/blob/{versions[p]}/{quote(p)}"
        title = Path(p).name
        if p in bodies:
            heading = re.search(r"^# (.+)", bodies[p], re.M)
            if heading:
                title = heading[1].strip()
        items[p] = Record(title, section(p), href)
    evidence = {}
    names = decision_names()
    for e in model["entries"]:
        key = "decision/" + e["id"]
        name = names.get(e["id"], {})
        href = ATLAS + "#decision/" + name.get("slug", e["id"])
        items[key] = Record(name.get("title", e["title"]), SECTIONS[1], href, e["status"])
        evidence[key] = [ref.split(":", 1)[1] for ref in e["evidence"]]
    cases = protect_legacy(page)
    source_paths = sorted({e["src"] for e in cases} | {e["related"]["p"] for e in cases if e.get("related")})
    frozen = {p: s.splitlines() for p, s in zip(source_paths, blobs(LEGACY_REV + ":" + p for p in source_paths), strict=True)}
    for e in cases:
        key = "case/" + e["id"]
        items[key] = Record(e["title"], SECTIONS[1], ATLAS + "#" + key, e["status"])
        excerpts = [e["note"], frozen[e["src"]][e["line"] - 1]]
        if e.get("related"):
            excerpts.append(frozen[e["related"]["p"]][e["related"]["n"] - 1])
        paths = re.findall(r'(?:\.\./)?(branches/[^)#\s]+\.md)', " ".join(excerpts))
        evidence[key] = [*e.get("proofs", []), *paths, e["src"]]
    # Use a committed revision for line permalinks. Reordering the live file cannot
    # redirect a published link to a different row. The row key is its original ID/title.
    latest = git("-c", "log.showSignature=false", "log", "-1", "--format=%H", "--", "graph/index.md").decode().strip()
    index = next(blobs([latest + ":graph/index.md"])).splitlines()
    current = ((latest, n, line, False) for n, line in enumerate(index, 1))
    for rev, n, line, archived in chain(current, archived_passages()):
        targets = re.findall(r'\.\./(branches/[^)#\s]+\.md)', line)
        if line.startswith("| "):
            if n < len(index) and index[n].startswith("|---"):
                continue
            title = line.split("|", 2)[1].strip()
            key = "index/" + title
        elif line and line[0] not in "|#":
            # Earlier iterations use named paragraphs and prose as well as tables.
            named = re.match(r"\*\*(.+?)\*\*", line)
            title = named[1].rstrip(".") if named else re.split(r"(?<=[.!?])\s", line, maxsplit=1)[0]
            if not named and targets and targets[0] in items:
                title = items[targets[0]].title
            # The digest distinguishes separate reports citing the same first manuscript.
            key = "passage/" + hashlib.sha256(line.encode()).hexdigest()[:16]
        else:
            continue
        if key in items:
            if archived:
                continue  # The identical prose has returned to the current register.
            raise ValueError(f"duplicate dependency register entry {key}")
        items[key] = Record(title, SECTIONS[2], f"{REPO}/blob/{rev}/graph/index.md#L{n}")
        evidence[key] = targets
    for key, targets in evidence.items():
        evidence[key] = [moves.get(target, target) for target in targets]
    return items, bodies, evidence


def label(s):
    return s.replace("\\", "\\\\").replace("[", r"\[").replace("]", r"\]").replace("<", "&lt;").replace(">", "&gt;")


def linked_title(title, href):
    # GitHub does not typeset math inside the label of a Markdown link.
    text = label(title).replace("F₂", "$F_2$")
    if "$" not in text:
        return f"[{text}]({href})"
    before = re.sub(r" (?:and an?|over)$", "", text.partition("$")[0].rstrip())
    if not before:
        return f"{text} [View result]({href})"
    return f"[{before}]({href}){text[len(before):]}"


def page_id(number):
    # Fixed pages keep a family URL stable even when new families are inserted.
    return f"{(int(number) - 1) // 10 * 10 + 1:03d}"


def pending_decisions():
    page = HTML.read_text()
    model = read_model(page)
    rows = [json.loads(line) for line in LEDGER.read_text().splitlines() if line.strip()]
    ledger = [row for row in rows if not publication_entry(row)]
    published = model["entries"]
    prefix(published, ledger, "Published decisions")
    suffix = ledger[len(published):]
    known = {case["id"] for case in protect_legacy(page)} | {row["id"] for row in published}
    reviewed = reviewed_entries(suffix, model["through"], known)
    return {"decision/" + row["id"] for row in suffix[len(reviewed):]}


def render(items, bodies, evidence):
    families = {}
    for num, subject, title in table(CAT / "families.tsv", ["family", "subject", "title"]):
        if num in families or int(num) < 1 or num != f"{int(num):03d}" or int(subject) not in SUBJECTS:
            raise ValueError(f"invalid family row {num} {subject} {title}")
        families[num] = int(subject), title
    groups = defaultdict(lambda: defaultdict(list))
    members = {}
    memberships = list(table(CAT / "members.tsv", ["record", "family"]))
    pending = pending_decisions() if any(key not in items for key, _ in memberships) else set()
    for key, num in memberships:
        if key in members or num not in families or (key not in items and key not in pending):
            raise ValueError(f"invalid catalogue membership {key} -> {num}")
        members[key] = num
        if key in items:
            groups[num][items[key].section].append(items[key])
    missing = items.keys() - members
    if missing:
        raise ValueError("assign these records in catalogue/members.tsv:\n" + "\n".join(sorted(missing)))
    if groups.keys() != families.keys():
        raise ValueError(f"empty families: {sorted(families.keys() - groups.keys())}")
    main = ["# Mathematics result catalogue", "",
            f"{len(families):,} numbered result families. Each family links its research notes, recorded outcomes and supporting artifacts.",
            "", "Numbers identify families within this project. Discipline names and ordering follow the "
            f"[OpenAI Mathematics catalogue]({SOURCE}). The [research map]({ATLAS}) records chronology, "
            "dependencies and changes in proof status.", "", "## Disciplines", ""]
    buckets = defaultdict(list)
    for subject, name in SUBJECTS.items():
        nums = sorted((n for n in families if families[n][0] == subject), key=int)
        if not nums:
            main.append(f"- {name} (no families)")
            continue
        main.append(f"- [{name}](#subject-{subject}) ({len(nums)})")
        buckets[subject] = nums
    # Link between families only when the underlying note or historical map record
    # explicitly cites an artifact whose primary home is in the other family.
    related = defaultdict(set)
    links = dict(evidence)
    for key, body in bodies.items():
        links[key] = re.findall(r'(?:\.\./|\b)((?:branches|research|PhysicalPnp|lean|scripts|experiments)/[\w./+-]+\.(?:md|lean|cpp|py|json))\b', body)
    for key, targets in links.items():
        for target in targets:
            other = members.get(target)
            if other and other != members[key]:
                related[members[key]].add(other)
    pages = defaultdict(list)
    for subject, nums in buckets.items():
        main.extend(["", f'<a name="subject-{subject}"></a>', "", "## " + SUBJECTS[subject], ""])
        for num in nums:
            link = linked_title(f"{num}. {families[num][1]}", f"catalogue/results/{page_id(num)}.md#result-{num}")
            main.append(f"- {link}")
    for num in sorted(families, key=int):
        subject, title = families[num]
        page = pages[page_id(num)]
        if not page:
            page.extend(["# Result families", "", "[All disciplines and families](../../CONTENTS.md)", ""])
        page.extend([f'<a name="result-{num}"></a>', "", f"## {num}. {label(title)}", "",
                     f"[{SUBJECTS[subject]}](../../CONTENTS.md#subject-{subject})", ""])
        for heading in SECTIONS:
            rows = groups[num].get(heading, [])
            if not rows:
                continue
            page.extend(["### " + heading, ""])
            for r in sorted(rows, key=lambda r: (r.title.casefold(), r.href)):
                suffix = " · " + r.detail if r.detail else ""
                page.append(f"- {linked_title(r.title, r.href)}{suffix}")
            page.append("")
        if related[num]:
            page.extend(["### Families cited in these sources", ""])
            for other in sorted(related[num], key=int):
                link = linked_title(f"{other}. {families[other][1]}", f"{page_id(other)}.md#result-{other}")
                page.append(f"- {link}")
            page.append("")
    result = {ROOT / "CONTENTS.md": main}
    result.update({CAT / "results" / (p + ".md"): lines for p, lines in pages.items()})
    return {p: "\n".join(lines).rstrip() + "\n" for p, lines in result.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    items, bodies, evidence = inventory()
    result = render(items, bodies, evidence)
    extra = set((CAT / "results").glob("*.md")) - result.keys()
    if extra:
        raise ValueError(f"unexpected catalogue pages {extra}")
    for p, body in result.items():
        if p.exists() and p.read_text() == body:
            continue
        if args.check:
            raise ValueError(f"stale catalogue page {p.relative_to(ROOT)}")
        p.parent.mkdir(exist_ok=True)
        p.write_text(body)
    print(f"{len(items):,} records verified across {len(result)-1} catalogue pages.")


if __name__ == "__main__":
    main()
