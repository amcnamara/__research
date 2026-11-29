"""Recover and reprint a common-anchor five-row source after arbitrary native bit gauges."""

from collections import Counter, defaultdict

from check_sat_loss_at_five_row_junctions import print_native


def clause_code(row, width):
    a,b,c = sorted(2*abs(v)+int(v<0) for v in row)
    return (a << (2*width)) | (b << width) | c


def recover_printed_junctions(printed, *, source_hints=()):
    """Return observed source literals, decoration, and a certified signed native-name map."""
    rows = tuple(printed)
    source_hints = frozenset(source_hints)
    degree = Counter()
    for row in rows:
        if len(row) != 3 or len(set(map(abs,row))) != 3 or 0 in row:
            raise ValueError("expected proper printed clauses")
        degree.update(map(abs,row))
    gadgets = {}
    sources = set()
    for row in rows:
        singleton = [lit for lit in row if degree[abs(lit)] == 1]
        if not singleton:
            continue
        if len(singleton) != 1:
            raise ValueError("ambiguous private-helper clause")
        # A once-used source and the private right bit enter all five rows symmetrically.
        pair = sorted((lit for lit in row if lit != singleton[0]),
                      key=lambda lit: (degree[abs(lit)], abs(lit) in source_hints, abs(lit)))
        right, source = pair
        if degree[abs(right)] != 3 or degree[abs(source)] < 3 or abs(right) in gadgets:
            raise ValueError("ambiguous private-helper clause")
        gadgets[abs(right)] = (source,right,singleton[0])
        sources.add(abs(source))
    if not gadgets:
        raise ValueError("no private-helper clauses")

    wires, decorations, closings = {}, {}, {}
    for row in rows:
        if any(degree[abs(v)] == 1 for v in row):
            continue
        for lit in row:
            role = degree[abs(lit)]
            if abs(lit) not in gadgets and role not in (2,4):
                continue
            a,b = sorted((v for v in row if v != lit), key=abs)
            endpoints = (abs(a),abs(b))
            if abs(lit) in gadgets:
                sign_step = 1 if (a<0) != (b<0) else -1
                value = (*endpoints,sign_step)
                if wires.setdefault(abs(lit),value) != value:
                    raise ValueError("inconsistent path endpoints or signs")
            elif role == 2:
                signed_y = abs(lit) if (a<0) == (lit<0) else -abs(lit)
                if decorations.setdefault(endpoints,signed_y) != signed_y:
                    raise ValueError("inconsistent NAE decoration")
            elif closings.setdefault(endpoints,abs(lit)) != abs(lit):
                raise ValueError("inconsistent closing pad")
    links = defaultdict(list)
    for pad,(a,b,step) in wires.items():
        links[a].append((b,pad,step))
        links[b].append((a,pad,step))
    roots = set(next(iter(closings), ()))
    for endpoints in closings:
        roots.intersection_update(endpoints)
    roots = [v for v in roots if 3*len(links[v]) == len(gadgets)]
    if not roots or len(wires) != len(gadgets):
        raise ValueError("expected disjoint three-edge paths from one common anchor")
    root = min(roots)  # Either endpoint works on a single three-edge path.
    decorated = bool(decorations)
    anchor = max(sources)+1
    cursor = anchor
    coord = {v:v for v in sources}
    coord[anchor] = root
    clauses = []
    for first in sorted(links[root]):
        prev, frame, next_link = root, 1, first
        literals = []
        for index in range(3):
            dest,pad,step = next_link
            literal,signed_r,signed_z = gadgets[pad]
            literals.append(literal)
            new_frame = frame*step
            coord[cursor+1],coord[cursor+2],coord[cursor+3] = new_frame*dest,signed_r,signed_z
            cursor += 3
            if decorated:
                pair = tuple(sorted((prev,dest)))
                if pair not in decorations:
                    raise ValueError("missing NAE decoration")
                cursor += 1
                coord[cursor] = decorations[pair]*(frame if prev < dest else new_frame)
            onward = [e for e in links[dest] if e[0] != prev]
            if len(onward) != int(index<2):
                raise ValueError("expected a simple three-edge path")
            if onward:
                next_link = onward[0]
            prev,frame = dest,new_frame
        pair = tuple(sorted((root,prev)))
        if pair not in closings or len(set(map(abs,literals))) != 3:
            raise ValueError("invalid closure or repeated source variable")
        cursor += 1
        coord[cursor] = closings[pair]
        clauses.append(tuple(literals))
    image = set(map(abs,coord.values()))
    if len(coord) != len(image) or image != degree.keys():
        raise ValueError("recovered native names do not form a bijection")

    width = (2*max(degree)+1).bit_length()
    remaining = {clause_code(row,width) for row in rows}
    if len(remaining) != len(rows):
        raise ValueError("duplicate microscopic row")
    cursor = anchor
    for row in clauses:
        local, end, blocks = print_native([row],decorated)
        for clause in blocks[0]:
            mapped = []
            for lit in clause:
                v = abs(lit)
                canonical = (v if v < local else
                             anchor if v == local else cursor+v-local)
                mapped.append(-coord[canonical] if lit < 0 else coord[canonical])
            code = clause_code(mapped,width)
            if code not in remaining:
                raise ValueError("native row differs from the reconstructed signed printer")
            remaining.remove(code)
        cursor += end-local
    if remaining:
        raise ValueError("extra microscopic rows")
    return tuple(clauses),decorated,coord
