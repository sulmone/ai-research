from fractions import Fraction as F
C=F(1923,1000)
p=F(11,10)
D=C-p
slope=F(1558,1000)
threshold=F(148,100)
assert p**3<F(4,3)
assert D<1 and 4*D**3<6
assert slope**2*D<2
assert threshold**2<2*p
gap=threshold-(3*C-slope)**2/12
assert gap>0 and C**3>F(64,9)
print("exact completed-square slack:",gap)
