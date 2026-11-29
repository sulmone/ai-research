"""Rebuild the fixed rational schedules and audit the hypotheses of the mass estimate."""

from dataclasses import dataclass
from fractions import Fraction as F


def floor_mesh(value, denominator):
    return F(value * denominator // 1, denominator)


@dataclass
class Box:
    name: str
    k: F
    g: F
    y: F
    debit: F
    rational_loss: F

    def margins(self, b, xi, s):
        a = (self.k * self.g / 3 + 1 / (3 * self.k * b)) / self.y
        j = a + self.rational_loss
        return {
            "width": s - self.g / self.y,
            "radius": 8 * b * self.y - 2 * a,
            "area": (2 * self.g - self.debit) * b - j - 2 * xi,
            "G38": (15 * (1 + self.g * b * self.k**2) - 33) / (32 * self.k**3),
            "endpoint": self.g * b / self.k,
            "height": F(15, 4) - 1 / self.k**3,
            "point floor": 36 * self.k / 25 - a - xi,
            "joint floor": 25 * self.k / 12 - j - xi,
            "mask": b - self.rational_loss,
        }


def report(label, boxes, b, xi, s):
    margins = [box.margins(b, xi, s) for box in boxes]
    for row, box in zip(margins, boxes):
        assert min(row.values()) > 0, (label, box.name, row)
    print(f"{label}: {len(boxes)} boxes; s={s}")
    for key in ("width", "radius", "area", "G38"):
        value, i = min((row[key], i) for i, row in enumerate(margins))
        print(f"  min {key}: {float(value):.12g} ({boxes[i].name})")
        if label == "r20" and key == "area":
            print(f"  exact: {value}")
    return min(row["area"] for row in margins)


def ideal_schedule(label, budget, base, slack, grid, ceiling, depth):
    b, xi, c = map(F, (base, slack, budget))
    joint = c - b - 2 * xi
    k = 4 / (3 * b * joint)
    r = joint / 4
    assert 1 / (3 * k * b) == r
    boxes = []
    y = F(1)
    for level in range(1, depth + 2):
        g = 3 * ((joint - r) * y - r) / k
        assert (k * g / 3 + r) / y + r == joint
        if level == depth + 1:
            assert y == ceiling and g > y
            boxes.append(Box("entry", k, g, y, 2 * y, r))
            break
        parent = min(ceiling, floor_mesh(min(g - xi, 2 * g - (joint + 3 * xi) / b), grid))
        assert y < parent < g < 2 * y
        boxes.append(Box(f"ideal {level}", k, g, y, parent, r))
        y = parent
    assert report(label, boxes, b, xi, 2) >= xi


R16 = [
    # parent, ideal cutoff, degree, entry width, cleanup width
    ("1.65", "1.36", "1.15", "2.200", "1.375"),
    ("2.40", "1.45", "1.04", "2.620", "1.457"),
    ("3.65", "1.66", ".95", "3.656", "1.666"),
    ("4.65", "1.84", ".90", "4.661", "1.850"),
    ("5.10", "1.91", ".88", "5.113", "1.924"),
]
R17_START = [
    ("1.52", "1.350", "1.194", "2.140", "1.364"),
    ("2", "1.418", "1.103", "2.434", "1.422"),
    ("2.8", "1.566", ".991", "3.159", "1.570"),
    ("3.7", "1.737", ".917", "4.089", "1.741"),
    ("4.5", "1.861", ".886", "4.804", "1.865"),
    ("5", "1.936", ".869", "5.262", "1.940"),
]


def stacked(label, budget, base, slack, tiers, grid, bridge_count, ceiling, fixed_rows):
    b, xi, c, ceiling = map(F, (base, slack, budget, ceiling))
    joint = c - b - 2 * xi
    u = F(1)
    ordinary = []
    for i in range(1, tiers + 1):
        k = 2 * (1 + 1 / u) / (3 * b * joint)
        g = 3 * joint / (2 * k)
        parent = floor_mesh(2 * g - (joint + 3 * xi) / b, grid)
        assert parent > u and 2 * g > parent and g > 1
        ordinary.append(Box(f"tier {i}", k, g, F(1), parent, 1 / (3 * k * b * u)))
        u = parent
    report(label + " ordinary", ordinary, b, xi, 2)

    boxes = []
    for i in range(1, bridge_count + 1):
        if i <= len(fixed_rows):
            parent, h, k, ge, gc = map(F, fixed_rows[i - 1])
        else:
            eleven = bridge_count == 11
            eta, omega = (F("1e-6"), F("1e-7")) if eleven else (F("1e-22"), xi)
            k = (F(11, 5) + 1 / u) / (3 * b * joint) + eta
            if eleven and i <= 2:
                k = F("1.182") if i == 1 else F("1.055")
            r = 1 / (3 * k * b)
            gc = 3 * (joint - r * (1 + 1 / u)) / k - omega
            h = (min(u, gc, 2 * gc - (joint + 3 * xi) / b) if eleven else gc) - eta
            ge = 3 * ((joint - r / u) * h - r) / k - omega
            bound = min(ge, 2 * ge - h - (joint + 3 * xi) / b) if eleven else ge
            parent = min(ceiling, floor_mesh(bound - eta, 10**6 if eleven else grid))
        assert 1 < h < u < parent < ge and h < gc
        rational = 1 / (3 * k * b * u)
        boxes.append(Box(f"entry {i}", k, ge, h, parent + h, rational))
        boxes.append(Box(f"cleanup {i}", k, gc, F(1), h, rational))
        u = parent
    assert u == ceiling
    report(label + " bridges", boxes, b, xi, 2 if label == "r15" else 3)


if __name__ == "__main__":
    v15 = "2.610068975078495006529345"
    stacked("r15", "1.996390458118006", ".764880344994701403204607", "1e-21",
            147, 10**26, 1, v15, [(v15, "1.50", "1.05", "2.90", "1.55")])
    stacked("r16", "1.96", ".82", ".0001", 30, 10**8, 5, "5.10", R16)
    stacked("r17 first", "1.9554", ".823885", "1e-9", 100, 10**14, 11, "5.835", [])
    stacked("r17 final", "1.955393695276216", ".823894452002228644954502", "1e-23",
            215, 10**30, 37, "5.83611366502494976316034", R17_START)
    ideal_schedule("r18 first", "1.9465", ".8425", "1e-8", 10**8, F(1024), 22)
    ideal_schedule("r18 final", "1.946435", ".84262530", "1e-11", 10**12, F(2**20), 40)
    ideal_schedule("r19 original", "1.94643271", ".84263054603", "1e-12",
                   10**16, F(2**34), 59)
    for name, budget, depth in (("r19 local", "1.946427657089793", 112),
                                ("r20", "1.946427657089792817269", 119)):
        ideal_schedule(name, budget, ".842642213371009990601261", "1e-22",
                       10**25, F(2**65), depth)
