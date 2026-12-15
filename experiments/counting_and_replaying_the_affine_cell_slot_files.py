"""Public decision and formal output checks on the prints used for the size bound."""
from functools import partial
import sys
from checking_both_neutral_slot_proofs_on_the_signed_primaries import physical
from mixing_the_slot_primaries_through_a_frozen_hub import fixture


def run(sign):
    for kind,s in [('suffix',6),('hub',6),('hub',4),('plain',4)]:
        for pin in [0,1]:
            print('case',kind,s,sign,pin,flush=True)
            r = physical(pin,sign,partial(fixture,kind=kind),s=s,shortcut=False)
            assert r['depth']>0


if __name__=='__main__':
    for i in sys.argv[1:] or ['0','1']:
        run(int(i))
