"""Extract named Lean declarations and their attached documentation from source."""

from bisect import bisect_right
import re


# Preserve character offsets in the syntax view used to locate headers and proof bodies.
SPECIAL = re.compile(r'''/-|--[^\n]*|"(?:\\[\s\S]|[^"\\])*"|«[^»]*»|'(?:\\.|[^\\'\n])' ''', re.X)
BLOCK = re.compile(r"/-|-/")
BRACKET = re.compile(r"[\[\]]")
NAME = r"(?:«[^»\n]+»|[^\W\d][\w'!?]*)(?:\.(?:«[^»\n]+»|[^\W\d][\w'!?]*))*"
IDENTIFIER = re.compile(NAME)
NAMED = {"theorem", "lemma", "def", "abbrev", "opaque", "structure", "class", "inductive", "instance"}
COMMAND = re.compile(
    r"^[ \t]*(?P<mod>(?:(?:private|protected|public|noncomputable|unsafe|partial|nonrec|local|scoped)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|"
    r"namespace|section|mutual|end|example|axiom|constant|variable|universe|open|export|"
    r"import|attribute|set_option|include|omit|syntax|macro_rules|macro|elab|notation|initialize|#\w+)\b",
    re.M,
)
PROOF_DELIMITER = re.compile(r":=|\bwhere\b|^[ \t]*\||[()\[\]{}⦃⦄⟨⟩]", re.M)


def spaces(text):
    return re.sub(r"[^\n]", " ", text)


def syntax_view(source):
    """Mask literals, comments and attributes; retain docstrings with their source positions."""
    pieces = []
    docs = {}
    pos = 0
    while match := SPECIAL.search(source, pos):
        pieces.append(source[pos:match.start()])
        token = match.group()
        end = match.end()
        if token == "/-":
            depth = 1
            for marker in BLOCK.finditer(source, end):
                depth += 1 if marker.group() == "/-" else -1
                if depth == 0:
                    end = marker.end()
                    break
            else:
                end = len(source)
            if source.startswith("/--", match.start()) and depth == 0:
                docs[end] = source[match.start()+3:end-2].strip()
            pieces.append(spaces(source[match.start():end]))
        elif token.startswith("«"):
            pieces.append("«" + spaces(token[1:-1]) + "»")
        elif token.startswith("--"):
            pieces.append(spaces(token))
        else:
            pieces.append("x" + spaces(token[1:-1]) + "x")
        pos = end
    pieces.append(source[pos:])
    code = "".join(pieces)
    # Attribute arguments can contain nested lists. Blanking them preserves the header line.
    chunks = []
    pos = 0
    while (start := code.find("@[", pos)) != -1:
        depth = 1
        for marker in BRACKET.finditer(code, start+2):
            depth += 1 if marker.group() == "[" else -1
            if depth == 0:
                end = marker.end()
                break
        else:
            break
        chunks.extend((code[pos:start], spaces(code[start:end])))
        pos = end
    chunks.append(code[pos:])
    return "".join(chunks), docs


def theorem_end(code, start, stop):
    depth = 0
    for token in PROOF_DELIMITER.finditer(code, start, stop):
        value = token.group()
        if value in ("(", "[", "{", "⦃", "⟨"):
            depth += 1
        elif value in (")", "]", "}", "⦄", "⟩"):
            depth -= 1
        elif depth == 0:
            return token.start()
    return stop


def lean_declaration_rows(path, relative):
    """Yield one search record per named source declaration, linked to its header."""
    source = path.read_text(encoding="utf-8")
    code, docs = syntax_view(source)
    newlines = [i for i, c in enumerate(code) if c == "\n"]
    doc_ends = list(docs)
    commands = list(COMMAND.finditer(code))
    scopes = []
    for i, command in enumerate(commands):
        kind = command["kind"]
        stop = commands[i+1].start() if i+1 < len(commands) else len(code)
        name_at = command.end()
        while name_at < stop and code[name_at].isspace():
            name_at += 1
        name = IDENTIFIER.match(code, name_at, stop)
        short = source[name.start():name.end()] if name else ""
        if kind in ("namespace", "section", "mutual"):
            scopes.append(short if kind == "namespace" else "")
            continue
        if kind == "end":
            if scopes:
                scopes.pop()
            continue
        if kind not in NAMED or not name:
            continue
        qualified = (short.removeprefix("_root_.") if short.startswith("_root_.")
                     else ".".join(filter(None, [*scopes, short])))
        if kind in ("theorem", "lemma"):
            stop = theorem_end(code, name.end(), stop)
        start = command.start("mod")
        end = start + len(code[start:stop].rstrip())
        statement = source[start:end].strip()
        doc_index = bisect_right(doc_ends, start) - 1
        if doc_index >= 0 and not code[doc_ends[doc_index]:start].strip():
            statement += "\n" + docs[doc_ends[doc_index]]
        target = f"{relative}:{bisect_right(newlines, command.start('kind'))+1}"
        title = f"{path.stem} {qualified}"
        label = f"{command['mod'].strip()} {kind} {qualified}".strip()
        yield title, statement, target, target, label
