"""Count packet-pair loads after uniform class padding; test ceiling-bit charges."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil,exp,log,sqrt


def run():
    tests=0
    for r,a in ((2,1),(2,3),(3,2),(4,2)):
        H=1<<a
        words=list(product(range(r),repeat=a))
        orbits=Counter()
        for x,y in product(words,repeat=2):
            orbits[tuple(tuple(sorted(t)) for t in zip(x,y))]+=H
        packets={key:n//H for key,n in orbits.items()}
        P=sum(packets.values())
        for i in range(a):
            per=Counter()
            for orbit,n in packets.items():
                for g in set(orbit[i]):
                    per[g]+=n
            assert max(per.values())<=2*P//r
            gs=Counter()
            for orbit,n in packets.items():
                if orbit[i][0]!=orbit[i][1]:
                    for g in orbit[i]:
                        gs[g]+=n*(1<<(i+1))
            assert all(Fraction(n,P*(1<<(i+1)))<=Fraction(2,r) for n in gs.values())
            tests+=1
    charges=0
    for values in product(range(1,9),repeat=4):
        bitwidth=sum((x-1).bit_length() for x in values)
        ways=1
        for x in values:
            ways*=x
        assert (ways-1).bit_length()<=bitwidth<=(ways-1).bit_length()+3
        charges+=1
    print('uniform packet incidence checks',tests,'four-bucket ceiling checks',charges)


if __name__=='__main__':
    run()
