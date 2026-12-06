"""Measure whether catalogue fields help retrieve the Lean files cited by branch notes."""

from collections import defaultdict
from contextlib import closing
import re
import sqlite3

from result_catalogue import CAT, ROOT, SUBJECTS, git, table
from search_archive import STOP_WORDS, file_rows


def terms(query):
    words = re.findall(r"[^\W_]+", query.casefold())
    return tuple(dict.fromkeys(word for word in words if word not in STOP_WORDS))


def cited_files_by_title(lean_files):
    queries = defaultdict(set)
    paths = git("ls-files", "-z", "--", "branches/*.md").decode().split("\0")
    for path in filter(None, paths):
        body = (ROOT / path).read_text(encoding="utf-8")
        cited = set(re.findall(r"\]\(\.\./(lean/[^#\s)]+\.lean)(?:#[^\s)]*)?\)", body)) & lean_files
        title = re.search(r"^# (.+)$", body, re.MULTILINE)
        if cited and title:
            queries[title[1].strip()].update(cited)
    return queries


def ranks(rows, queries, catalogue_suffix):
    # Match search_archive.py's Lean-only index, BM25 weights and best-passage-per-file rule.
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE VIRTUAL TABLE docs USING fts5(title, passage, target UNINDEXED, "
                   "group_key UNINDEXED, evidence UNINDEXED, tokenize='porter unicode61')")
        db.executemany("INSERT INTO docs VALUES (?, ?, ?, ?, ?)", (
            (title + catalogue_suffix.get(path, ""), passage, target, path, evidence)
            for title, passage, target, path, evidence in rows
        ))
        result = {}
        for query, cited in queries.items():
            result[query] = None
            expression = " OR ".join(f'"{word}"' for word in terms(query))
            if not expression:
                continue
            hits = db.execute("SELECT group_key FROM docs WHERE docs MATCH ? "
                              "ORDER BY bm25(docs, 1.0, 1.0), rowid", (expression,))
            seen = set()
            for (path,) in hits:
                seen.add(path)
                if path in cited:
                    result[query] = len(seen)
                    break
    return result


def main():
    rows = list(file_rows({"lean"}))
    files = {row[3] for row in rows}
    members = dict(table(CAT / "members.tsv", ["record", "family"]))
    families = {num: (SUBJECTS[int(subject)], title)
                for num, subject, title in table(CAT / "families.tsv", ["family", "subject", "title"])}
    mapped = {path: members[path] for path in files if path in members}
    suffix = {path: " " + " ".join((num, *families[num])) for path, num in mapped.items()}
    title_terms = [set(terms(families[num][1])) for num in set(mapped.values())]
    queries = cited_files_by_title(files)
    target = "lean/PaddedMatchingGuardDecision.lean"
    controls = {
        "in a nested family of sets, every element of a later nonempty set equals the sole member of an earlier set": {target},
        "bucket nested occupied winner": {target},
    }
    plain = ranks(rows, queries | controls, {})
    enriched = ranks(rows, queries | controls, suffix)

    close_titles = set()
    for query in queries:
        words = set(terms(query))
        if any(2 * len(words & title) >= len(words | title) for title in title_terms):
            close_titles.add(query)
    print(f"{len(rows)} passages, {len(mapped)}/{len(files)} files mapped to {len(set(mapped.values()))} families")
    for name, group in (("all note titles", set(queries)), ("close to a family title", close_titles),
                        ("lower title overlap", set(queries) - close_titles)):
        before = {q for q in group if plain[q] is not None and plain[q] <= 5}
        after = {q for q in group if enriched[q] is not None and enriched[q] <= 5}
        print(f"{name} ({len(group)}): {len(before)} -> {len(after)} hits in first five files, "
              f"{len(after - before)} gained, {len(before - after)} lost")
    for query in controls:
        print(f"{query}: file rank {plain[query]} -> {enriched[query]}")


if __name__ == "__main__":
    main()
