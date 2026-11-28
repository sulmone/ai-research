p = 2**255 - 19
A = 486662
l = 2**252 + 27742317777372353535851937790883648493
print("l prime-ish (Fermat 2,3):", pow(2, l-1, l) == 1, pow(3, l-1, l) == 1)
leg = pow((A*A - 4) % p, (p-1)//2, p)
print("Legendre(A^2-4) =", "1" if leg == 1 else "-1")  # -1 => only one rational 2-torsion point (0,0)
def ladder(k, u):
    x1, x2, z2, x3, z3 = u, 1, 0, u, 1
    a24 = (A - 2) // 4
    for t in reversed(range(k.bit_length())):
        kt = (k >> t) & 1
        if kt: x2, x3, z2, z3 = x3, x2, z3, z2
        A_ = (x2 + z2) % p; AA = A_*A_ % p; B = (x2 - z2) % p; BB = B*B % p; E = (AA - BB) % p
        C = (x3 + z3) % p; D = (x3 - z3) % p; DA = D*A_ % p; CB = C*B % p
        x3 = (DA + CB)**2 % p; z3 = x1*(DA - CB)**2 % p
        x2 = AA*BB % p; z2 = E*(AA + a24*E) % p
        if kt: x2, x3, z2, z3 = x3, x2, z3, z2
    return x2, z2
print("[l](u=9) is O:", ladder(l, 9)[1] == 0)
print("gcd(8,l)=", __import__('math').gcd(8, l))
# Edwards form of Ed25519: -x^2 + y^2 = 1 + d x^2 y^2 with d = -121665/121666.  The Edwards addition law is complete
# (no exceptional points, so the birational map to Montgomery/Weierstrass form is a group isomorphism on rational
# points) when a = -1 is a square and d is a non-square mod p (Bernstein-Lange).
d = (-121665 * pow(121666, -1, p)) % p
leg_d = pow(d, (p - 1) // 2, p)
leg_a = pow(p - 1, (p - 1) // 2, p)
print("Legendre(d) =", "1" if leg_d == 1 else "-1", "; Legendre(a=-1) =", "1" if leg_a == 1 else "-1", "; p mod 8 =", p % 8)
ok = (pow(2, l-1, l) == 1 and pow(3, l-1, l) == 1 and leg == p - 1 and ladder(l, 9)[1] == 0
      and __import__('math').gcd(8, l) == 1 and leg_d == p - 1 and leg_a == 1)
print("CHECK ed25519:", "PASS" if ok else "FAIL")
import sys
sys.exit(0 if ok else 1)
