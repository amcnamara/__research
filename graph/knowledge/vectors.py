"""Optional local sentence vectors. Reuse rows by content, never by SQLite row number."""

from contextlib import closing
from functools import lru_cache
import hashlib
import os
import re
import tempfile

from knowledge.store import CACHE, digest, manifest, open_readonly, snapshot
from knowledge.sources import MODEL, MODEL_HASHES

LIMIT = 64
VERSION = MODEL + ":mean64-v1"
CANDIDATES = (
    "result",
    "claim",
    "note",
    "decision",
    "family",
    "case",
    "passage",
    "ticket",
    "lean",
    "section",
    "experiment",
)


@lru_cache(maxsize=1)
def encoder():
    os.environ.setdefault("TOKENIZERS_PARALLELISM", "false")
    import onnxruntime
    from tokenizers import Tokenizer

    home = CACHE / "model"
    for file, checksum in MODEL_HASHES.items():
        if digest(home / file.split("/")[-1]) != checksum:
            raise ValueError("unexpected embedding model checksum")
    tok = Tokenizer.from_file(str(home / "tokenizer.json"))
    tok.enable_truncation(max_length=LIMIT)
    tok.enable_padding()
    opt = onnxruntime.SessionOptions()
    opt.intra_op_num_threads = 3
    sess = onnxruntime.InferenceSession(
        str(home / "model_quint8_avx2.onnx"), sess_options=opt, providers=["CPUExecutionProvider"]
    )
    return tok, sess


def embed(texts):
    import numpy as np

    tok, model = encoder()
    enc = tok.encode_batch(texts)
    ids = np.array([e.ids for e in enc], dtype=np.int64)
    mask = np.array([e.attention_mask for e in enc], dtype=np.int64)
    hidden = model.run(
        None, dict(input_ids=ids, attention_mask=mask, token_type_ids=np.zeros_like(ids))
    )[0]
    values = (hidden * mask[..., None].astype(np.float32)).sum(axis=1)
    return values / np.maximum(np.linalg.norm(values, axis=1, keepdims=True), 1e-9)


def vector_path(name):
    return snapshot(name).with_suffix(".npz")


def text_for(row):
    text = row["title"] + " " + re.sub(r"\]\([^)]+\)", "]", row["body"][:650])
    return " ".join(text.split())


def build_vectors(name="local"):
    import numpy as np

    path = vector_path(name)
    prior = {}
    if path.exists():
        with np.load(path, allow_pickle=False) as old:
            if str(old["version"]) == VERSION:
                prior = dict(zip(old["hashes"].tolist(), old["vectors"], strict=True))
    with closing(open_readonly(snapshot(name))) as db:
        source = manifest(db)["digest"]
        kinds = ("paper",) if name in ("papers", "doi") else CANDIDATES
        params = ",".join("?" for _ in kinds)
        rows = db.execute(
            f"SELECT n,title,substr(body,1,650) body FROM nodes WHERE kind IN ({params}) ORDER BY n",
            kinds,
        )
        data = [(r["n"], text_for(r)) for r in rows]
    if not data:
        raise ValueError("no candidates to embed")
    keys = [hashlib.sha256(t.encode()).digest() for _, t in data]
    values = np.empty((len(keys), 384), dtype=np.float16)
    todo = []
    for i, k in enumerate(keys):
        if k in prior:
            values[i] = prior[k]
        else:
            todo.append(i)
    todo.sort(key=lambda i: len(data[i][1]))
    for at in range(0, len(todo), 64):
        batch = todo[at : at + 64]
        values[batch] = embed([data[i][1] for i in batch])
        if at % 8192 == 0:
            print(name, at, len(todo), flush=True)
    with tempfile.NamedTemporaryFile(dir=CACHE, delete=False) as tmp:
        np.savez(
            tmp,
            source=source,
            version=VERSION,
            rows=np.array([i for i, _ in data]),
            hashes=np.asarray(keys, dtype="V32"),
            vectors=values,
        )
    os.replace(tmp.name, path)
    print(f"{name}: {len(keys)} vectors, {len(todo)} encoded")


@lru_cache(maxsize=1)
def matrix(path, mtime, size):
    """One snapshot for batch queries. Replacement invalidates this cache."""
    import numpy as np

    with np.load(path, allow_pickle=False) as data:
        return (
            str(data["source"]),
            str(data["version"]),
            data["rows"],
            data["vectors"].astype(np.float32),
        )


def nearest(name, info, query, limit):
    """Return None for an unavailable index. Stale vectors are never used for ranking."""
    import numpy as np

    path = vector_path(name)
    if not path.is_file():
        return None
    stat = path.stat()
    source, version, rows, vectors = matrix(path, stat.st_mtime_ns, stat.st_size)
    if source != info["digest"] or version != VERSION:
        return None
    scores = np.einsum("ij,j->i", vectors, embed([query])[0])
    if not np.isfinite(scores).all():
        raise ValueError("nonfinite semantic scores")
    order = np.argsort(-scores, kind="stable")[:limit]
    return [(int(i), float(s)) for i, s in zip(rows[order], scores[order], strict=True)]
