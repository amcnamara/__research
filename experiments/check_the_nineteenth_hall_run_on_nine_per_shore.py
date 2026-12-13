"""Replay the actual nineteenth run and its predecessor on the original printer."""

from check_the_seventeenth_hall_run_on_eleven_per_shore import certified_selector, native, trace


if __name__ == '__main__':
    words, rank = certified_selector()
    assert rank[0xffff] == 9
    last = trace(words, rank, 1, root=0xffff)
    assert last[0][0][2] == last[1][0][2] == 1
    assert last[0][1] != last[1][1]
    native(last)
