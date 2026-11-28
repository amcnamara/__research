"""Certify a fixed interval dictionary and return donor indices for any requested old word."""

from dataclasses import dataclass


@dataclass
class BlockDictionary:
    particles: object
    blocks: list

    def donors_for(self, word):
        """Certify the supplied old word without replacing its shared bits, helpers or microscopic draw."""
        donors = []
        for start, stop, table in self.blocks:
            fragment = []
            for i in range(start, stop):
                packet = self.particles.cycle.packets[i]
                bridge = self.particles.bridges[i]
                terminal_bit, bridge_bit = word[packet.terminal], word[bridge]
                if terminal_bit not in (0, 1) or bridge_bit not in (0, 1):
                    raise ValueError("expected binary terminal and bridge values")
                fragment.append((int(terminal_bit == packet.preferred),
                                 int(bridge_bit == self.particles.cycle.middle[bridge])))
            donors.extend([table[tuple(fragment)]]*(stop-start))
        return tuple(donors)


def build_dictionary(particles, length):
    """Return None unless every binary-pair fragment occurs on every prescribed interval."""
    if type(length) is not int or not 1 <= length <= particles.size:
        raise ValueError("the fragment length must be between one and the cycle size")
    population = len(particles.ancestors)
    if population < 1 << (2*length):
        return None
    blocks = []
    for start in range(0, particles.size, length):
        stop = min(start+length, particles.size)
        table = {}
        for donor in range(population):
            key = tuple(particles.sites[i][donor] for i in range(start, stop))
            table.setdefault(key, donor)
        if len(table) != 1 << (2*(stop-start)):
            return None
        blocks.append((start, stop, table))
    return BlockDictionary(particles, blocks)
