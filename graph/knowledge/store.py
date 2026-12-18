"""Atomic, read-only-on-query SQLite snapshots. Edges refer to stable IDs across shards."""

from contextlib import contextmanager, closing
import fcntl
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CACHE = ROOT / ".research-cache"
SOURCES = CACHE / "sources"
SCHEMA = 1
DIMENSIONS = ("quantifiers", "model", "resources", "access", "uniformity")
RELATIONS = {
    "requires",
    "implies",
    "generalizes",
    "specializes",
    "contradicted_by",
    "verified_by",
    "discharges",
    "blocked_by",
    "derived_from",
    "corrects",
    "supersedes",
    "compares",
    "addresses",
    "uses",
    "refutes",
    "depends_on",
    "alternative_for",
    "documents",
    "reports",
    "part_of",
    "cites",
    "references",
    "imports",
    "declared_in",
    "revision_of",
    "changed",
    "tested_by",
    "related",
    "member_of",
    "under",
    "reviews",
    "published_as",
    "reopens",
    "formalizes",
}
GRADES = {"registered", "source", "inferred", "proposed", "reviewed", "checked"}
SCHEMA_SQL = """
CREATE TABLE nodes (
 n INTEGER PRIMARY KEY, id TEXT UNIQUE NOT NULL, kind TEXT NOT NULL,
 title TEXT NOT NULL, body TEXT NOT NULL, tags TEXT NOT NULL,
 locator TEXT NOT NULL, status TEXT NOT NULL, meta TEXT NOT NULL
);
CREATE TABLE edges (
 src TEXT NOT NULL, rel TEXT NOT NULL, dst TEXT NOT NULL, grade TEXT NOT NULL,
 evidence TEXT NOT NULL, detail TEXT NOT NULL
);
CREATE TABLE manifest (data TEXT NOT NULL);
CREATE VIRTUAL TABLE terms USING fts5(title,body,tags,content='nodes',content_rowid='n',
 tokenize='porter unicode61',detail=full);
"""


def encode(data):
    return json.dumps(data, ensure_ascii=False, sort_keys=True, separators=(",", ":"))


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def snapshot(name):
    if not name or not all(c.isalnum() or c in "_-" for c in name):
        raise ValueError(f"invalid snapshot name {name!r}")
    return CACHE / (name + ".sqlite")


def open_readonly(path):
    db = sqlite3.connect(path.resolve().as_uri() + "?mode=ro", uri=True)
    db.row_factory = sqlite3.Row
    db.execute("PRAGMA query_only=1")
    return db


def manifest(db):
    data = json.loads(db.execute("SELECT data FROM manifest").fetchone()[0])
    if data["schema"] != SCHEMA:
        raise ValueError("index schema changed, rebuild")
    return data


class Graph:
    def __init__(self, db, name):
        self.db = db
        self.info = {"schema": SCHEMA, "name": name}
        self.hash = hashlib.sha256()

    def node(self, uid, kind, title, body="", *, tags="", locator="", status="unreviewed", **meta):
        if not uid or not title or not locator:
            raise ValueError(f"missing identifier, title or source for {uid}")
        row = (uid, kind, title, body, tags, locator, status, encode(meta))
        self.db.execute("INSERT INTO nodes VALUES (NULL,?,?,?,?,?,?,?,?)", row)
        self.hash.update(encode(row).encode())
        return uid

    def link(self, src, rel, dst, evidence, *, grade="source", detail=""):
        if rel not in RELATIONS or grade not in GRADES or not evidence or not src or not dst:
            raise ValueError((src, rel, dst, grade, evidence))
        row = (src, rel, dst, grade, evidence, detail)
        self.db.execute("INSERT INTO edges VALUES (?,?,?,?,?,?)", row)
        self.hash.update(encode(row).encode())

    def seal(self):
        self.db.executescript("""
        CREATE INDEX kind_idx ON nodes(kind);
        CREATE INDEX edges_to ON edges(dst,rel);
        CREATE INDEX edges_from ON edges(src,rel);
        INSERT INTO terms(terms) VALUES('rebuild');
        INSERT INTO terms(terms,rank) VALUES('integrity-check',1);
        """)
        for tab, col in (("nodes", "kind"), ("edges", "rel")):
            self.info[tab] = dict(self.db.execute(f"SELECT {col},count(*) FROM {tab} GROUP BY {col}"))
        self.info["digest"] = self.hash.hexdigest()
        self.db.execute("INSERT INTO manifest VALUES(?)", (encode(self.info),))
        self.db.commit()
        if self.db.execute("PRAGMA quick_check").fetchone()[0] != "ok":
            raise ValueError("SQLite consistency check failed")


@contextmanager
def building(name, path=None):
    path = path or snapshot(name)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.with_suffix(".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        handle, tmp = tempfile.mkstemp(prefix=path.name, dir=path.parent)
        os.close(handle)
        try:
            with closing(sqlite3.connect(tmp)) as db:
                db.executescript(
                    "PRAGMA journal_mode=OFF; PRAGMA synchronous=OFF; PRAGMA cache_size=-65536;"
                    + SCHEMA_SQL
                )
                graph = Graph(db, name)
                yield graph
                graph.seal()
            os.replace(tmp, path)
        finally:
            Path(tmp).unlink(missing_ok=True)
