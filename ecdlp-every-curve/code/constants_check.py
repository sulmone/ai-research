"""CHECK l (Lemma 4.2, step 5 constants).  Run: python3 -I constants_check.py

Exact rational arithmetic.  With theta = L^m/n in [0.45, 0.5], n >= 99 and E = e^{0.1} < 1.10518:
  (paper form)  Pr[X=1] >= (1 - 1/n) * theta * (1 - theta*E)
  (Lean form, Eprint3020.SecondMoment.main_B, with (L+1)^m/n <= theta*E)
                Pr[X=1] >= (1 - 1/n) * theta - theta^2 * E
Both right sides are concave in theta and increasing in n, so their minimum over theta in [0.45, 0.5], n >= 99
is attained at n = 99 and at an endpoint theta in {0.45, 0.5}.  We check both endpoints exactly against 1/5,
and the inputs: e^{0.1} < 1.10518 (Taylor bound) and (1/2)(1 - m/L*) >= 0.45 when L* >= 10m + 1.
"""
import sys
from fractions import Fraction as F

# e^{0.1} < sum_{k<=6} 0.1^k/k! + remainder; remainder < 2 * 0.1^7/7!
x = F(1, 10)
taylor, term = F(0), F(1)
for k in range(7):
    taylor += term
    term = term * x / (k + 1)
E_upper = taylor + 2 * term
E = F(110518, 100000)
ok = E_upper < E
print("e^0.1 upper bound:", float(E_upper), "< 1.10518:", E_upper < E)

n = 99
rows = []
for theta in (F(45, 100), F(1, 2)):
    paper = (1 - F(1, n)) * theta * (1 - theta * E)
    lean = (1 - F(1, n)) * theta - theta * theta * E
    rows.append((float(theta), float(paper), float(lean)))
    ok &= paper > F(1, 5) and lean > F(1, 5)
for t, pa, le in rows:
    print(f"theta={t:.2f}, n=99: paper form {pa:.4f}, Lean form {le:.4f}  (both must exceed 0.2)")

# (1/2)(1 - m/L*) >= 0.45 for L* >= 10m+1: m/L* <= m/(10m+1) < 1/10
for m in range(2, 50):
    ok &= F(1, 2) * (1 - F(m, 10 * m + 1)) >= F(45, 100)
print("CHECK l:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
