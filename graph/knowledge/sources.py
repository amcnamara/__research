"""Public downloads are explicit. Never execute code or extract paths from source archives."""

import hashlib
import json
import os
import subprocess
import tempfile
import time
from urllib.parse import unquote, urlencode
import xml.etree.ElementTree as ET

from knowledge.store import HERE, SOURCES, CACHE, digest

LIBRARIES = json.loads((HERE / "libraries.json").read_text())
ARXIV = "arxiv-316.zip"
MODEL = "1110a243fdf4706b3f48f1d95db1a4f5529b4d41"
MODEL_HASHES = {
    "tokenizer.json": "be50c3628f2bf5bb5e3a7f17b1f74611b2561a3a27eeab05e5aa30f411572037",
    "onnx/model_quint8_avx2.onnx": "b941bf19f1f1283680f449fa6a7336bb5600bdcd5f84d10ddc5cd72218a0fd21",
}


def library_path(key):
    return SOURCES / (key + "-" + LIBRARIES[key]["rev"] + ".tar.gz")


def checked(path):
    expected = json.loads((HERE / "checksums.json").read_text())[path.name]
    if digest(path) != expected:
        raise ValueError(f"Unexpected archive content for {path.name}. Review the pin before replacing.")
    return expected


def download(url, path, expected=None):
    path.parent.mkdir(exist_ok=True, parents=True)
    if path.exists():
        if expected and digest(path) != expected:
            raise ValueError(f"hash mismatch in {path}")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        tmp = type(path)(out.name)
    try:
        subprocess.run(
            [
                "curl",
                "-q",
                "--proto",
                "=https",
                "--proto-redir",
                "=https",
                "-fsSL",
                "--max-time",
                "1200",
                "--retry",
                "2",
                "--max-filesize",
                "3000000000",
                "-A",
                "ResearchOntology/1 (local mathematical bibliography)",
                url,
                "-o",
                str(tmp),
            ],
            check=True,
        )
        if expected and digest(tmp) != expected:
            raise ValueError(f"unexpected digest downloading {path}")
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def fetch(keys):
    keys = list(keys)
    if "model" in keys:
        for file, checksum in MODEL_HASHES.items():
            download(
                f"https://huggingface.co/sentence-transformers/all-MiniLM-L6-v2/resolve/{MODEL}/{file}",
                CACHE / "model" / file.split("/")[-1],
                checksum,
            )
    for key in keys:
        if key == "model":
            continue
        if key == "updates":
            from knowledge.papers import updates

            available = updates()
            want = (HERE / "updates.txt").read_text().splitlines()

            def missing(s):
                code, version = s.rsplit("v", 1)
                return available.get(code, {}).get("version", 0) < int(version)

            fetch_ids([s for s in want if missing(s)])
            available = updates()
            if any(missing(s) for s in want):
                raise ValueError("not all requested arXiv versions were returned")
            continue
        if key == "papers":
            path = SOURCES / ARXIV
            url = "https://api.kaggle.com/v1/datasets/download/cornell-university/arxiv?datasetVersionNumber=316"
        else:
            lib = LIBRARIES[key]
            path = library_path(key)
            url = f"https://codeload.github.com/{lib['repo']}/tar.gz/{lib['rev']}"
        download(url, path, json.loads((HERE / "checksums.json").read_text())[path.name])


# Preserve exactly which query yielded each lead. No private text goes out.
TOPICS = [
    "Valiant Vazirani unique solutions randomized reductions",
    "Goldreich Levin hard core predicate list decoding",
    "random generation witnesses uniform sampling approximate counting self reducibility",
    "randomized algorithms isolation lemma derandomization RP NP",
    "Boolean circuit size lower bounds gate elimination",
    "monotone circuit approximation clique sunflower lower bounds",
    "communication complexity equality entanglement assisted",
    "polynomial calculus proof complexity resolution pigeonhole",
    "hardness randomness pseudorandom generators circuit complexity",
    "quantum satisfiability algorithms amplitude amplification",
    "local list recovery Reed Muller codes Krawtchouk",
    "probabilistically checkable proofs SAT gap approximation hardness",
    "constraint satisfaction dichotomy bounded width",
    "finite field polynomial identity testing sparse shift equivalence",
    "parity decision tree complexity affine dispersers",
    "complexity theory Lean formalization Cook Levin",
    "random restrictions switching lemma AC0 lower bounds",
    "sum of squares integrality gap random CSP",
    "Fourier analysis Boolean functions hypercontractivity",
    "hardness magnification natural proofs meta complexity",
    "NP RP sampling independent sets polynomial time",
    "conditional expectation martingales concentration randomized rounding",
    "extractors randomness condensers lossless expanders",
    "quantum PCP Hamiltonian reductions QMA",
    "permanent matching sampling Markov chains conductance",
    "zero knowledge one way functions interactive proofs",
    "linear codes generalized Hamming weights matroid entropy",
    "expander walks amplification small bias probability spaces",
    "graph coloring constraint satisfaction homomorphism counting",
    "parameterized complexity satisfiability exponential time hypothesis",
]


def citation_keys(kind):
    from contextlib import closing
    from knowledge.store import open_readonly, snapshot

    with closing(open_readonly(snapshot("local"))) as db:
        return sorted(
            {
                unquote(r[0].split(":", 1)[1])
                for r in db.execute("SELECT DISTINCT dst FROM edges WHERE dst LIKE ?", (kind + ":%",))
            }
        )


def supplement():
    """Fill missing arXiv identifiers in one bounded API request at a time."""
    from contextlib import closing
    from knowledge.store import open_readonly, snapshot

    with closing(open_readonly(snapshot("papers"))) as db:
        ids = [
            key
            for key in citation_keys("arxiv")
            if not db.execute("SELECT 1 FROM nodes WHERE id=?", ("arxiv:" + key,)).fetchone()
        ]
    fetch_ids(ids)


def fetch_ids(ids):
    for start in range(0, len(ids), 40):
        group = ids[start : start + 40]
        joined = ",".join(group)
        path = SOURCES / ("recent-ids-" + hashlib.sha256(joined.encode()).hexdigest()[:16] + ".xml")
        if not path.exists():
            time.sleep(3.5)
        download(
            "https://export.arxiv.org/api/query?" + urlencode(dict(id_list=joined, max_results=40)), path
        )
        print(len(ET.fromstring(path.read_bytes()).findall("{*}entry")), "of", len(group))


def discovery():
    """Fetch DOI leads. Store citation metadata in the lock file, never full texts."""
    rows = {}
    requests = [{"query.bibliographic": q} for q in TOPICS]
    identifiers = citation_keys("doi")
    for offset in range(0, len(identifiers), 20):
        requests.append({"filter": ",".join("doi:" + k for k in identifiers[offset : offset + 20])})
    for i, params in enumerate(requests):
        url = "https://api.crossref.org/works?" + urlencode(
            {**params, "rows": 100, "select": "title,DOI,issued,author,container-title,type,update-to"}
        )
        key = hashlib.sha256(url.encode()).hexdigest()[:20]
        path = SOURCES / f"crossref-{key}.json"
        if not path.exists():
            time.sleep(1.2)
        download(url, path)
        for item in json.loads(path.read_bytes())["message"]["items"]:
            if not item.get("title") or not item["title"][0].strip():
                continue
            doi = item["DOI"].lower()
            if doi not in rows:
                rows[doi] = dict(
                    title=item["title"][0],
                    venue=next(iter(item.get("container-title", [])), ""),
                    authors=[a.get("family", a.get("name", "")) for a in item.get("author", [])][:16],
                    issued=item["issued"]["date-parts"][0],
                    type=item.get("type", "unknown"),
                    updates=item.get("update-to", []),
                    topics=[],
                )
            if i < len(TOPICS):
                rows[doi]["topics"].append(i)
            else:
                rows[doi]["project_citation"] = True
        print(i, len(rows), flush=True)
    (HERE / "doi.jsonl").write_text(
        "".join(json.dumps(dict(doi=d, **v), ensure_ascii=False) + "\n" for d, v in sorted(rows.items()))
    )


def recent(start, end):
    """Add the delta for active categories between two inclusive YYYYMMDD dates."""
    import re

    if not all(re.fullmatch(r"[0-9]{8}", d) for d in [start, end]) or end < start:
        raise ValueError("provide YYYYMMDD endpoints in order")
    for cat in [
        "cs.CC",
        "cs.DM",
        "cs.LO",
        "cs.DS",
        "cs.FL",
        "math.CO",
        "math.LO",
        "quant-ph",
        "cs.IT",
        "cs.CR",
    ]:
        offset = 0
        while True:
            path = SOURCES / f"recent-{start}-{end}-{cat}-{offset}.xml"
            query = f"cat:{cat} AND submittedDate:[{start}0000 TO {end}2359]"
            if not path.exists():
                time.sleep(3.5)
            download(
                "https://export.arxiv.org/api/query?"
                + urlencode(
                    dict(
                        search_query=query,
                        start=offset,
                        max_results=500,
                        sortBy="submittedDate",
                        sortOrder="ascending",
                    )
                ),
                path,
            )
            root = ET.fromstring(path.read_bytes())
            total = int(root.findtext("{*}totalResults"))
            count = len(root.findall("{*}entry"))
            print(cat, offset, count, total, flush=True)
            offset += count
            if offset >= total:
                break
            if not count or offset >= 30000:
                raise ValueError("Incomplete arXiv window. Narrow the date range.")


def datacite():
    """Many Dagstuhl proceedings register their DOIs outside Crossref."""
    from urllib.parse import quote

    rows = {row["doi"]: row for row in map(json.loads, (HERE / "doi.jsonl").read_text().splitlines())}
    for doi in citation_keys("doi"):
        if doi in rows:
            continue
        key = hashlib.sha256(doi.encode()).hexdigest()[:20]
        path = SOURCES / f"datacite-{key}.json"
        if not path.exists():
            time.sleep(1)
        try:
            download("https://api.datacite.org/dois/" + quote(doi, safe="/"), path)
        except subprocess.CalledProcessError:
            print("Unresolved", doi, flush=True)
            continue
        item = json.loads(path.read_bytes())["data"]["attributes"]
        if item["doi"].lower() != doi:
            raise ValueError("unexpected DataCite DOI")
        rows[doi] = dict(
            doi=doi,
            title=item["titles"][0]["title"],
            venue=item.get("publisher", ""),
            authors=[r.get("familyName", r.get("name", "")) for r in item["creators"]][:16],
            issued=[item["publicationYear"]],
            type=item["types"]["resourceTypeGeneral"],
            updates=[],
            topics=[],
            registry="DataCite",
            project_citation=True,
        )
    (HERE / "doi.jsonl").write_text(
        "".join(json.dumps(v, ensure_ascii=False) + "\n" for _, v in sorted(rows.items()))
    )
