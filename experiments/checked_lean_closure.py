"""Build and query a local dependency closure with the project's pinned Lean kernel."""

from contextlib import contextmanager
import os
from pathlib import Path
import re
import subprocess
import tempfile


@contextmanager
def checked_lean(executable, module):
    root = Path(__file__).resolve().parents[1] / "lean"
    version = subprocess.check_output([executable, "--version"], cwd=root, text=True).strip()
    assert "4.19.0" in version and "6caaee842e94" in version
    with tempfile.TemporaryDirectory() as out:
        options = dict(cwd=root, env=dict(os.environ, LEAN_PATH=out), check=True, text=True)
        command = [executable, "-t", "0", "-s", "131072", "--root=."]
        built = set()

        def build(name):
            if name in built:
                return
            path = root / (name + ".lean")
            source = path.read_text()
            code = re.sub(r"/-.*?-/|--[^\n]*", " ", source, flags=re.DOTALL)
            assert re.search(r"\b(?:sorry|admit|axiom)\b", code) is None, path
            for dep in re.findall(r"^import (\w+)$", code, re.MULTILINE):
                if (root / (dep + ".lean")).is_file():
                    build(dep)
            subprocess.run(command + ["-o", str(Path(out) / (name + ".olean")), path.name], **options)
            built.add(name)

        build(module)

        def query(source):
            try:
                return subprocess.run(command + ["--stdin"], input=source, capture_output=True, **options).stdout
            except subprocess.CalledProcessError as error:
                raise RuntimeError(error.stdout + error.stderr) from error

        yield version, len(built), query
