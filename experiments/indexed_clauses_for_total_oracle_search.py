"""Address a proper ternary formula that realizes a finite witness predicate."""

from functools import lru_cache

from check_sat_loss_at_five_row_junctions import print_native


def sizes(width):
    if width < 3:
        raise ValueError("pad the named witness to at least three bits")
    count = 1 << width
    return width + (width + 2) * count, (width + 3) * count


def source_row(width, index, valid):
    """A zero-based row needs at most one classical evaluation of valid."""
    _, rows = sizes(width)
    if not 0 <= index < rows:
        raise IndexError(index)
    name, local = divmod(index, width + 3)
    first = width + 1 + (width + 2) * name

    def mismatch(j):
        return -(j + 1) if name >> j & 1 else j + 1

    if local == 0:
        return mismatch(0), mismatch(1), first + 4
    if local == width - 2:
        return -(first + 3 + local), mismatch(width - 1), first
    if local < width - 2:
        return -(first + 3 + local), mismatch(local + 1), first + 4 + local
    sign = local - (width - 1)
    guard = first + int(valid(name))
    return -guard, (first + 2) * (1 if sign & 1 else -1), (first + 3) * (1 if sign & 2 else -1)


def source_bit(width, candidate, site, enable):
    """Address an extension of candidate. Enable the private flag for a valid candidate."""
    sites, _ = sizes(width)
    if not 1 <= site <= sites or not 0 <= candidate < 1 << width:
        raise ValueError("source site or candidate out of range")
    if site <= width:
        return candidate >> (site - 1) & 1
    name, local = divmod(site - width - 1, width + 2)
    if local == 0:
        return int(enable and name == candidate)
    if local < 4:
        return 0
    compared = local - 2
    return int((name ^ candidate) % (1 << compared) == 0)


@lru_cache(maxsize=2)
def local_template(decorated):
    _, _, blocks = print_native([(1, 2, 3)], decorated)
    return blocks[0]


def native_row(width, index, decorated, valid):
    """Return one signed native row at its literal number, with logarithmic-size addresses."""
    sites, count = sizes(width)
    template = local_template(decorated)
    block, row = divmod(index, len(template))
    if not 0 <= block < count:
        raise IndexError(index)
    clause = source_row(width, block, valid)
    anchor = sites + 1

    def address(literal):
        local = abs(literal)
        if local <= 3:
            target = clause[local - 1]
        elif local == 4:
            target = anchor
        else:
            target = anchor + block * (10 + 3 * int(decorated)) + local - 4
        return target if literal > 0 else -target

    return tuple(map(address, template[row]))


def native_bit(width, candidate, site, decorated, anchor, enable):
    """Oracle-free section for a valid enabled name or any disabled name."""
    raw_sites, raw_rows = sizes(width)
    stride = 3 + int(decorated)
    block_size = 3 * stride + 1
    if site <= raw_sites:
        return source_bit(width, candidate, site, enable)
    if site == raw_sites + 1:
        return anchor
    if not raw_sites + 2 <= site <= raw_sites + 1 + raw_rows * block_size:
        raise IndexError(site)
    row, local = divmod(site - raw_sites - 2, block_size)
    group, field = divmod(local, stride)
    if group == 3:
        return 0
    if field in (1, 2):
        return 1
    # The actual private guard is true for the stated inputs wherever the
    # row printer uses it. We may use the h-site version in all such rows.
    clause = source_row(width, row, lambda name: True)
    truth = [source_bit(width, candidate, abs(lit), enable) ^ (lit < 0)
             for lit in clause[:2]]
    path = (0, truth[0], truth[0] | truth[1], 1)
    if field == 0:
        return anchor ^ path[group + 1]
    return 1 ^ anchor ^ path[group]
