"""Read Lean *source statements*. No Lake build, imports or external code execution."""

from collections import Counter
import hashlib
from pathlib import PurePosixPath
import re
import tarfile
from urllib.parse import quote

from lean_declarations import lean_declaration_rows
from knowledge.store import building
from knowledge.sources import LIBRARIES, library_path, checked


class TextFile:
    def __init__(self, path, text):
        self.stem = PurePosixPath(path).stem
        self.text = text

    def read_text(self, encoding):
        return self.text


def words(name):
    return re.sub(r"(?<=[a-z])(?=[A-Z])", " ", name).replace("_", " ").replace(".", " ")


def statements(path, text):
    for title, statement, target, _, label in lean_declaration_rows(TextFile(path, text), path):
        line = int(target.rsplit(":", 1)[1])
        yield line, title.split(" ", 1)[-1], statement, label


def prefix(key, path):
    return "lib:" + key + ":" + hashlib.sha256(path.encode()).hexdigest()[:20]


def warnings(text):
    return sorted(set(re.findall(r"\b(?:megatheorem|axiom|sorry|admit|unsafe|native_decide)\b", text)))


def source_url(info, locator):
    if "repo" not in info or locator.startswith("https://"):
        return locator
    return (
        "https://github.com/" + info["repo"] + "/blob/" + info["rev"] + "/" + quote(locator, safe="/#")
    )


def build_library(key):
    pin = LIBRARIES[key]
    archive = library_path(key)
    checksum = checked(archive)
    tools = {}
    root = "lib:" + key
    base = "https://github.com/" + pin["repo"] + "/tree/" + pin["rev"]
    with building("lib-" + key) as g:
        g.info.update(
            **pin, sha256=checksum, format="Lean source text, no elaboration", toolchains=tools
        )
        g.node(root, "library", pin["repo"], pin["rev"], locator=base, status="source only")
        with tarfile.open(archive, "r|gz", bufsize=524288) as tf:
            for item in tf:
                if not item.isfile():
                    continue
                path = item.name.partition("/")[2]
                if path.split("/")[-1] == "lean-toolchain":
                    tools[str(PurePosixPath(path).parent)] = (
                        tf.extractfile(item).read(256).decode(errors="replace").strip()
                    )
                    continue
                if not path.endswith(".lean"):
                    continue
                text = tf.extractfile(item).read().decode(errors="replace")
                mod = prefix(key, path)
                flags = warnings(text)
                # A marker in a comment is deliberately a warning, never an axiom analysis.
                g.node(
                    mod,
                    "module",
                    path,
                    text[:750],
                    tags=words(PurePosixPath(path).stem),
                    locator=path,
                    status="source only",
                    markers=flags,
                )
                g.link(mod, "part_of", root, mod)
                counts = Counter()
                for line, name, stmt, label in statements(path, text):
                    counts[line] += 1
                    uid = mod + ":" + str(line) + ("." + str(counts[line]) if counts[line] > 1 else "")
                    # The original pinned source remains available for long definitions.
                    extra = {"truncated": True} if len(stmt) > 8192 else {}
                    g.node(
                        uid,
                        "lean",
                        name,
                        stmt[:8192],
                        tags=words(name),
                        locator=path + "#L" + str(line),
                        status="source only",
                        header=label[: len(label) - len(name)].strip(),
                        **extra,
                    )
                    g.link(uid, "declared_in", mod, uid)
    print(key, g.info["nodes"], flush=True)
