"""Rational enclosures for the GNFS comparison and the optimistic pivot budget."""
from fractions import Fraction as F


def root(x, degree, steps=110):
    lo, hi = F(0), max(F(1), x)
    for _ in range(steps):
        mid = (lo+hi)/2
        if mid**degree <= x:
            lo = mid
        else:
            hi = mid
    return lo,hi


def main():
    lo,hi=root(F(64,9),3)
    plo,phi=root(F(4,3),3)
    assert F("1.92299942707654") < lo <= hi < F("1.92299942707655") < F("1.923")
    # A full-rate private screen s+P0<=C keeps s below 3C/7.
    assert hi-plo < 3*lo/7
    assert hi-plo < lo/2
    s=F(".757")
    radlo,radhi=root(1+9*s**3,2)
    jlo,jhi=[2*(1+v)/(9*s*s) for v in (radlo,radhi)]
    assert F("1.2465635446509")<jlo<=jhi<F("1.2465635446511")
    assert jlo>4*s/3
    assert F(".6764358824254")<lo-jhi<=hi-jlo<F(".6764358824258")
    assert F(".0805641175742")<s+jlo-hi<=s+jhi-lo<F(".0805641175746")
    # Optional test of one unfunded point on the other side of the tradeoff.
    s2,delta,k,box=map(F,(".90",".071","1.41",".961"))
    a=s2-delta
    A=(1/k+k*box)/(3*a)
    X=1/(3*k*s2)+A-delta
    assert X<=2*box-s2 and s2+max(A,X)<lo and s2+plo>hi
    print("GNFS:",format(float(lo),".14f"))
    print("Full-rate .757 terminal pivot:",format(float(s+jlo),".12f"))
    print("Allowed distinct terminal-pivot count exponent:",format(float(lo-jhi),".12f"))
    print("Saving required in the count exponent:",format(float(s+jlo-hi),".12f"))
    print("Illustrative .90 row-only cost:",format(float(s2+max(A,X)),".12f"),
          "private-screen lower charge:",format(float(s2+plo),".12f"))


if __name__=="__main__":
    main()
