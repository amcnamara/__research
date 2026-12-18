"""Index metadata locally. Arithmetic or proof obligations are never inferred from abstracts."""

import json
import re
import xml.etree.ElementTree as ET
import zipfile
from urllib.parse import quote

from knowledge.sources import ARXIV, TOPICS, checked, citation_keys
from knowledge.store import HERE, ROOT, SOURCES, building, digest, snapshot

CATEGORIES = set(
    "cs.CC cs.DM cs.LO cs.FL cs.DS cs.IT cs.CR cs.DC cs.GT math.CO math.LO math.IT math.PR math.OC quant-ph".split()
)
EXTRA = re.compile(
    r"\b(?:satisfiability|3-?SAT|SAT solver|P\s*(?:vs\.?|versus|=|!=)\s*NP|NP[- ](?:hard|complet)|"
    r"(?:circuit|proof|communication|sample|query|computational|parameterized) complexity|Boolean (?:function|formula|circuit)|"
    r"complexity class|polynomial[- ]time|derandomi[sz]|hitting set|pseudorandom|Fourier analysis|hypercontractiv|"
    r"expander graph|list decoding|Reed.Solomon|proof assistant|theorem prov(?:er|ing)|formal verification|"
    r"random restriction|hashing|probabilistically checkable|constraint satisfaction|semidefinite programming|"
    r"quantum comput|polynomial identity|sum.of.squares|random matrix|combinatorial optim|graph colo[u]?ring)",
    re.I,
)
ARXIV_REF = re.compile(
    r"(?:arxiv\.org/(?:abs|pdf|html)/|arxiv:\s*)((?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7}))(v\d+)?",
    re.I,
)
DOI_REF = re.compile(r"(?:doi\.org/|doi:\s*)(10\.\d{4,9}/[^\s<>\]#?]+)", re.I)


def cited_ids():
    ids = set()
    for directory in (ROOT / "branches", ROOT / "archive", ROOT / "metrics", ROOT):
        for path in sorted(directory.glob("*.md" if directory == ROOT else "**/*.md")):
            ids.update(m[1] for m in ARXIV_REF.finditer(path.read_text()))
    return ids


def updates():
    recent = {}
    for path in sorted(SOURCES.glob("recent-*.xml")):
        for item in ET.fromstring(path.read_bytes()).findall("{*}entry"):
            name = item.findtext("{*}id").split("/abs/")[-1]
            key, vers = name.rsplit("v", 1)
            record = dict(
                id=key,
                version=int(vers),
                title=item.findtext("{*}title"),
                abstract=item.findtext("{*}summary"),
                authors=", ".join(a.findtext("{*}name") for a in item.findall("{*}author")),
                categories=" ".join(a.attrib["term"] for a in item.findall("{*}category")),
                doi=item.findtext("{*}doi"),
                update_date=item.findtext("{*}updated"),
                comments=item.findtext("{*}comment"),
            )
            if key not in recent or recent[key]["version"] < record["version"]:
                recent[key] = record
    return recent


def arxiv_node(g, row):
    title = " ".join(row["title"].split())
    body = " ".join((row["abstract"] or "").split())
    version = row.get("version") or int(row["versions"][-1]["version"][1:])
    uid = "arxiv:" + row["id"]
    doi = (row.get("doi") or "").lower()
    comments = row.get("comments") or ""
    notice = (
        "withdrawal mentioned"
        if re.search(r"\bwithdraw(?:n|al|ing)?\b", comments + " " + body, re.I)
        else "metadata only"
    )
    notice = {"2008.00601": "withdrawn", "2312.11838": "disputed"}.get(row["id"], notice)
    link = "https://arxiv.org/abs/" + row["id"] + "v" + str(version)
    authors = row.get("authors") or ""
    cats = row["categories"]
    g.node(
        uid,
        "paper",
        title,
        body,
        locator=link,
        status=notice,
        tags=f"{authors} {cats} {doi} {row['id']}",
        authors=authors,
        categories=cats,
        version=version,
        doi=doi,
        updated=row.get("update_date"),
        comments=comments,
        venue=row.get("journal-ref"),
        license=row.get("license"),
    )
    if doi and " " not in doi:
        g.link(uid, "published_as", "doi:" + doi, link)


def build_papers():
    path = SOURCES / ARXIV
    checksum = checked(path)
    extra = updates()
    cited = cited_ids()
    if snapshot("local").is_file():
        cited.update(citation_keys("arxiv"))
    found = set()
    newest = ""
    with building("papers") as g:
        g.info.update(
            archive=ARXIV,
            sha256=checksum,
            categories=sorted(CATEGORIES),
            keywords=EXTRA.pattern,
            updates={p.name: digest(p) for p in sorted(SOURCES.glob("recent-*.xml"))},
        )
        with zipfile.ZipFile(path) as archive, archive.open("arxiv-metadata-oai-snapshot.json") as data:
            for i, line in enumerate(data, 1):
                row = json.loads(line)
                k = row["id"]
                newest = max(newest, row.get("update_date", ""))
                if k in extra:
                    change = extra.pop(k)
                    if int(row["versions"][-1]["version"][1:]) < change["version"]:
                        row = change
                if (
                    k in cited
                    or CATEGORIES.intersection(row["categories"].split())
                    or EXTRA.search(row["title"] + " " + row["abstract"])
                ):
                    arxiv_node(g, row)
                    if k in cited:
                        found.add(k)
                if i % 500000 == 0:
                    print("scanned", i, flush=True)
        for k, row in sorted(extra.items()):
            arxiv_node(g, row)
            if k in cited:
                found.add(k)
        g.info.update(
            scanned=i,
            latest_bulk_date=newest,
            delta=len(extra),
            cited=len(cited),
            missing_citations=sorted(cited - found),
        )
    print(g.info["nodes"], "missing citations", sorted(cited - found)[:10], flush=True)


def build_doi():
    path = HERE / "doi.jsonl"
    with building("doi") as g:
        curated = HERE / "bibliography.jsonl"
        g.info.update(
            source="Crossref, DataCite and publisher records",
            sha256=digest(path),
            curated=digest(curated),
            topics=TOPICS,
        )
        records = {
            r["doi"]: r for p in (path, curated) for r in map(json.loads, p.read_text().splitlines())
        }
        for row in records.values():
            doi = row.pop("doi")
            title = row.pop("title")
            loc = "https://doi.org/" + quote(doi, safe="/")
            uid = g.node(
                "doi:" + doi,
                "paper",
                title,
                " ".join(row["authors"]),
                locator=loc,
                tags=f"{doi} {row['venue']}",
                status="metadata only",
                **row,
            )
            for update in row["updates"]:
                if update.get("DOI"):
                    g.link(
                        uid,
                        "references",
                        "doi:" + update["DOI"].lower(),
                        loc,
                        detail=update.get("type", ""),
                    )
        for old, r in json.loads((HERE / "corrections.json").read_text()).items():
            if old not in records:
                g.node(
                    "doi:" + old,
                    "reference",
                    r["work"],
                    "Original identifier. See correction.",
                    status="corrected identifier",
                    locator=r["source"],
                )
    print(g.info["nodes"])


def build_reading(fetch=False):
    """Local page search. Extraction is mechanical, never a verified interpretation."""
    import hashlib
    import subprocess
    import time
    from knowledge.sources import download

    items = json.loads((HERE / "reading.json").read_text())
    archive = SOURCES / "pdf"
    with building("reading") as g:
        g.info.update(documents={}, missing=[])
        for paper, value in items.items():
            url = value if value.startswith("https://") else "https://arxiv.org/pdf/" + value
            key = hashlib.sha256(url.encode()).hexdigest()[:24]
            path = archive / (key + ".pdf")
            if not path.is_file() and fetch:
                time.sleep(3.5)
                try:
                    download(url, path)
                except subprocess.CalledProcessError:
                    g.info["missing"].append(paper)
                    continue
            if not path.is_file():
                raise ValueError(f"fetch full text for {paper} first")
            with path.open("rb") as f:
                if b"%PDF-" not in f.read(1024):
                    raise ValueError(f"non-PDF response from {url}")
            text = subprocess.run(
                ["pdftotext", "-enc", "UTF-8", str(path), "-"],
                stdout=subprocess.PIPE,
                check=True,
                timeout=90,
            ).stdout.decode(errors="replace")
            pages = 0
            for index, body in enumerate(text.split("\f"), 1):
                if not body.strip():
                    continue
                loc = url + "#page=" + str(index)
                labels = re.findall(
                    r"(?mi)^\s*((?:theorem|lemma|corollary|proposition|definition|conjecture) +[\dA-Za-z.]+)",
                    body,
                )
                uid = g.node(
                    "page:" + key + ":" + str(index),
                    "page",
                    paper + f" p. {index} " + " ".join(labels[:8]),
                    body.strip(),
                    locator=loc,
                    status="extracted text",
                    paper=paper,
                    page=index,
                )
                g.link(uid, "part_of", paper, loc)
                pages += 1
            g.info["documents"][paper] = dict(url=url, sha256=digest(path), pages=pages)
            print(paper, pages, flush=True)
        if g.info["missing"]:
            raise ValueError("missing downloads: " + str(g.info["missing"]))
