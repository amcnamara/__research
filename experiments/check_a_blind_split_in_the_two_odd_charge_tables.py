"""Run the identical one-coordinate split without the physical switch index."""
from check_two_odd_moving_charges_with_one_tentative_bit import TwoTori, input_tables
from modular_transport_from_three_diagonal_bits import one_split


def main():
    for n in (4, 10):
        for y in (0, 1):
            p = TwoTori(n, y, 32)
            tables, _ = input_tables(p)
            answer = one_split(tables, shorten=True)
            print('side, true mark, tables, first two-sided split', n, y, len(tables), answer)
            i, price, both = answer
            assert i in {x for s in tables for x in s}
            assert price == {4: 116, 10: 620}[n]
            assert sorted(q for _, q, _ in both) == [3, 5]


if __name__ == '__main__':
    main()
