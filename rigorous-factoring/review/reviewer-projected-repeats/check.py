from fractions import Fraction
from itertools import combinations, product


def span(rows):
    out = {0}
    for v in rows:
        out |= {w^v for w in out}
    return out


def dim(space):
    return len(space).bit_length()-1


def check_lift():
    count = 0
    for public,old in product(((),(3,),(1,5)),((),(1,),(1,2))):
        W = span(public)
        WO = span(public+old)
        for private in product(range(5),repeat=4):
            classes = {min(x^z for z in WO) for x in private}
            repeats = len(private)-len(classes)
            full = span(public+private)
            priv_kernel = len(private)-(dim(full)-dim(W))
            assert priv_kernel >= repeats-(dim(WO)-dim(W))
            count += 1
    return count


def check_means():
    count = 0
    for law in ((1,1,1),(1,2,3),(0,1,4)):
        ps = [Fraction(x,sum(law)) for x in law]
        for k in (2,3,4,5):
            expected = sum(k*p-1+(1-p)**k for p in ps)
            observed = 0
            for draws in product(range(3),repeat=k):
                prob = Fraction(1)
                for c in draws:
                    prob *= ps[c]
                observed += prob*(k-len(set(draws)))
            assert observed==expected
            for m in range(1,4):
                for group in combinations(ps,m):
                    z = k*sum(group)
                    assert expected >= z*z/(4*(m+z))
                    count += 1
    return count


if __name__=="__main__":
    cap = Fraction(48,25)
    charges = [Fraction(191901,100000), Fraction(11149106455082534761,5827741286400000000),
               Fraction(47,25), Fraction(6063,3200)]
    print("Builder charge decimals:",*[round(float(x),8) for x in charges])
    assert cap-max(charges)==Fraction(99,100000)
    print("Exact lifting controls:",check_lift())
    print("Exact occupancy-mean and mass-family controls:",check_means())
