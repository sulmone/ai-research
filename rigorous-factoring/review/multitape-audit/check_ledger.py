"""Recompute the row prices from the paper and compare the frozen exact slacks."""
import re
from fractions import Fraction as F
from math import floor, isqrt
from pathlib import Path

release = Path(__file__).resolve().parents[2]
ledger = (release / "lean-margins-r41-r44/Round44.lean").read_text()


def square_sum(i):
    return i * (i + 1) * (2 * i + 1) // 6


def upper_root(x):
    grid = 10**15
    return F(1 + isqrt(floor(x * grid**2)), grid)


b, k, t, l = map(F, [".85058", "1.00508", ".73778", ".707107"])
v, mesh = 2**20, 2**18
xi, cap, timer = map(F, [".00000001", "1.9431417", "1.94326"])
ratio, shrink, slope = map(F, [".71437", ".32", ".51"])
z = 3 * k * t**2 / 2
height = (F(1, 2) + F(1, 100 * mesh)) * z
x = ratio * height
rho = 1 / (3 * k * b)
width = (b + rho * (1 + 2 * height + F(1, v)) + 3 * xi) / (2 * b - k / 3)
near = k * width / 3 + (1 + 2 * height) * rho
far, top = k * slope / (3 * shrink), k / (3 * ratio)
pad, offset = b + 2 * xi, b + xi
delta, e = t / mesh, 2 * l * t / mesh
A, B, D = 198236, 205102, 259158
mu1 = F(".435337") - F(9, 2) * e * delta**2 * square_sum(A)
mu2 = 1 - F(".435337") - F(9, 2) * e * delta**2 * (square_sum(D) - square_sum(B))
r1, r2 = (2 * mu / (9 * t**2) for mu in (mu1, mu2))
u1, u2 = F(435971433, 2**30), F(569953169, 2**30)
for u, mu in [(u1, mu1), (u2, mu2)]:
    assert (u - F(1, 2**30))**3 < mu < u**3
draws = offset + (A + D - B) * e + r1 + r2
prices = dict(
    nearRaw=pad + near + rho / v, farRaw=pad + far + rho * (1 + slope * x),
    topRaw=pad + top + rho, nearTest=pad + near, trialDivision=b,
    assembly=2*b, dependence=2*b, products=35*b/17, shortProbes=F(0),
    retainedSigns=b, expandedSigns=2*b, admissions=offset, splitBatch=F("2.01")*t,
    farLedgerTest=pad + far + F("2.01") * upper_root(2*shrink*x/(3*k)),
    topLedgerTest=pad + top + 2*l * upper_root(2*x/(3*k)), draws=draws,
    harvestOne=draws + e, timerOne=offset + (D-B)*e + r1 + r2 + timer*u1,
    harvestTwo=offset + (D+1)*e + r2, timerTwo=offset + r2 + timer*u2,
)

joint = cap - pad
aux_degree = 4 / (3 * b * joint)
rational = 1 / (3 * aux_degree * b)
child = F(1)
for level in range(1, 40):
    width = 3 * ((joint-rational) * child - rational) / aux_degree
    point = (aux_degree * width / 3 + rational) / child
    if level <= 38:
        assert child < v
        grid = 10**12
        parent = min(v, F(floor(grid*min(width-xi, 2*width-(joint+3*xi)/b)), grid))
        assert parent > child
        debit = parent
    else:
        assert child == v
        parent, debit = v, 2*v
    assert (2*width - debit)*b - joint > 3*xi
    prices[f"raw{level:02d}"] = pad + point + rational
    prices[f"recognition{level:02d}"] = pad + point
    child = parent

tags = re.search(r"def charges : List Q := \[(.*?)\]", ledger, re.S).group(1)
assert list(prices) == [field.strip() for field in tags.split(",")]
for name, price in prices.items():
    match = re.search(r"\(\(cap - " + name + r"\) : Q\) = \(\(?(\d+)(?: / (\d+)\))? : Q\)", ledger)
    assert match, name
    slack = F(int(match[1]), int(match[2] or 1))
    assert cap - price == slack >= 0, name

ties = [name for name, price in prices.items() if price == cap]
assert ties == [f"raw{i:02d}" for i in range(1, 40)]
runner_up = max((price, name) for name, price in prices.items() if price < cap)
print(f"{len(prices)} exact slacks agree, {len(ties)} raw ties, next is {runner_up[1]}")
print(f"timerOne {float(prices['timerOne']):.15f}, timerTwo {float(prices['timerTwo']):.15f}")
print(f"headroom {cap-runner_up[0]}")
