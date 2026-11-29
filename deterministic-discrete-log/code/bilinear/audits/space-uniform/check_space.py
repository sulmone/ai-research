"""Replay the partition identities, chunk budgets and streamed interpolation."""
import subprocess
from collections import Counter
from itertools import product
from math import comb, factorial, log, log2, prod, sqrt


def partitions(n, largest=None):
    if n == 0:
        yield ()
        return
    for first in range(min(largest or n, n), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def choose(n, k):
    if n >= 0:
        return comb(n, k)
    return (-1) ** k * comb(-n + k - 1, k)


def powerset_counts(bounds):
    return product(*(range(b + 1) for b in bounds))


def linear_coefficient(matrix, counts):
    if len(matrix) != sum(counts):
        return 0
    total = 0
    for alpha in powerset_counts(counts):
        factor = (-1) ** (sum(counts) - sum(alpha))
        factor *= prod(comb(v, j) for v, j in zip(counts, alpha))
        total += factor * prod(sum(x * y for x, y in zip(row, alpha)) for row in matrix)
    denominator = prod(factorial(v) for v in counts)
    assert total % denominator == 0
    return total // denominator


def streamed(parts, source, target):
    initial = Counter(source)
    final = Counter(target)
    labels = sorted(initial)
    total = 0
    for removed in powerset_counts([initial[j] for j in labels]):
        remaining = initial.copy()
        remaining.subtract(dict(zip(labels, removed)))
        if any(remaining[j] > final[j] for j in remaining):
            continue
        created = final - remaining
        signed = {j: d for j, d in zip(labels, removed) if d}
        signed.update({-j: d for j, d in created.items()})
        matrix = [[choose(-k - 1, part - 1) for k in signed] for part in parts]
        deriv = prod(j ** d * comb(initial[j], d) * factorial(d)
                     for j, d in zip(labels, removed))
        total += deriv * linear_coefficient(matrix, list(signed.values()))
    return total


def recurrence(parts, source, target):
    if not parts:
        return int(source == target)
    n, *rest = parts
    value = 0
    for k in set(target):
        if k >= n:
            smaller = list(target)
            smaller.remove(k)
            value += comb(k - 1, n - 1) * recurrence(rest, source, tuple(smaller))
    for k, multiplicity in Counter(source).items():
        smaller = list(source)
        smaller.remove(k)
        value += (choose(-k - 1, n - 1) * k * multiplicity
                  * recurrence(rest, tuple(smaller), target))
    return value


def check_crossing(h):
    def a_entry(mu, i, source, target):
        value = 0
        for w in range(h + 1):
            for nu in partitions(w):
                mult = Counter(nu)
                matrix = [[(-1) ** (n - 1) * comb(n, j) for j in mult] for n in mu]
                coeff = linear_coefficient(matrix, list(mult.values()))
                if coeff:
                    value += coeff * comb(w + h, i) * streamed(nu, source, target)
        return value

    def b_entry(mu, source, target):
        z = prod(j ** d * factorial(d) for j, d in Counter(mu).items())
        return (factorial(h) // z) * streamed(mu, source, target)

    checks = 0
    chunks = {}
    for x, y, u, v in product(partitions(h), repeat=4):
        total = 0
        pieces = []
        for s in range(-2 * h, 2 * h + 1):
            row = col = 0
            for i in range(2 * h + 1):
                if s + i >= 0:
                    for mid in partitions(s + i):
                        row += (-1) ** i * a_entry(x, i, y, mid) * b_entry(v, mid, u)
                if 2 * h - s - i >= 0:
                    for mid in partitions(2 * h - s - i):
                        col += (-1) ** i * b_entry(v, y, mid) * a_entry(x, i, mid, u)
            assert row == col
            total += row
            pieces.append(row)
            checks += 1
        assert total == factorial(h) * int(x == v and y == u)
        chunks[x, y, u, v] = pieces
    # Exercise independent labels, multiplication of denominators and zeros.
    for left, right in product(chunks, repeat=2):
        summed = sum(a * b for a, b in product(chunks[left], chunks[right]))
        good = all(x == v and y == u for x, y, u, v in (left, right))
        assert summed == factorial(h)**2 * good
    print(f"Two-chunk crossings: {len(chunks)**2} exact numerator checks")
    return checks


def schedule(log_s):
    """log2(s) is integral. Include the first strictly oversized clique."""
    exponents = [18]
    while 100 * exponents[-1] <= log_s:
        i = len(exponents) - 1
        exponents.append(2 * exponents[-1] + 6 * i + 36)
    return exponents


def check_schedule():
    rho = 1 / sqrt(2)
    print("Boundary checks (m = log2 s). R shown with unit constants.")
    for level in (0, 1, 2, 4, 8, 16, 32, 64):
        x = 60 * 2**level - 6 * level - 42
        for offset in (-1, 0, 1):
            m = 100 * x + offset
            levels = schedule(m)
            j = len(levels) - 2
            assert j == (level - 1 if offset < 0 else level)
            assert 100 * levels[-1] > m
            if j < 0:
                continue
            assert m <= 1000 * levels[j]
            for i in range(j):
                assert rho + 3 * 2**(-i - 5) < 1
                assert levels[i + 1] >= 2 * levels[i]
            t = m + 1  # ceil(log2(2^m + 2))
            ell = log2(2 * t)
            tail = 2.0**(-0.98 * m)  # underflows harmlessly for displayed ratio
            ratio = (j + 1) * sqrt(m) * (ell / t + tail * (ell + m))
            if offset == 0:
                print(f"j={j:2} m={m} next_logK={levels[-1]} "
                      f"(j+1)R/(s/sqrt(m))={ratio:.7g}")
    print(f"max(rho+3*zeta)={rho + 3 / 32:.12f}")


# PARI computes individual partition numbers. No partition table for the
# enormous sample input is listed. Symmetry permits nonnegative piece labels.
def partition_bounds(t):
    program = r"""
leasth(t)={
  my(lo=1,hi=2,m);
  while(numbpart(hi)<2^t,lo=hi;hi*=2);
  while(hi-lo>1,
    m=(lo+hi)\2;
    if(numbpart(m)<2^t,lo=m,hi=m)
  );
  hi
};
bitsbound(t,h)={
  my(best=0,a,b,l,r);
  for(j=0,31,
    a=(2*h*j)\32;
    b=(2*h*(j+1))\32;
    l=1+logint((2*h+1)*numbpart(2*h+b)-1,2);
    r=1+logint((2*h+1)*numbpart(2*h-a)-1,2);
    best=max(best,min(l,2*t)+min(r,2*t))
  );
  best
};
"""
    program += f"t={t};h=leasth(t);print(h,\" \",bitsbound(t,h));\n"
    result = subprocess.run(["gp", "-fq"], input=program, text=True,
                            capture_output=True, check=True, timeout=90)
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    h, bits = map(int, result.stdout.split())
    return h, bits


def check_chunk_volumes():
    for m in (1800, 7199, 7200, 7201, 18600):
        levels = schedule(m)
        s = 1 << m
        t = m + 1
        h, full_bits = partition_bounds(t)
        q = s  # exact initial volume, divisible by K_top^2 here
        relative_volumes = []
        for i in reversed(range(len(levels) - 2)):
            k = 1 << levels[i]
            g = 1 << (levels[i + 1] // 2)
            w, remainder = divmod(q, g**4)
            assert remainder == 0
            # Monotone in w, including at chunk boundaries. Valid also when
            # w is only an upper bound inherited from the preceding level.
            rank_sum = (w // t) * full_bits + 4 * min(w, t - 1)
            rectangles = comb(g, 2)**2
            min_total_bound = g**2 * (g - 1) * w + rectangles * rank_sum
            balancing = 1 << (i + 4)  # 2*zeta_i = 1 / balancing
            child_width = -(-(min_total_bound * balancing + q)
                            // (balancing * k**2))
            child_q = k**2 * max(1, child_width)
            assert child_q < q
            relative_volumes.append(round(child_q / q, 6))
            q = child_q
        print(f"m={m} t={t} h={h} full_chunk_sum_bits<={full_bits} "
              f"first_excluded_logK={levels[-1]} child/parent envelopes={relative_volumes}")


def scaled_high_weights(n, cutoff):
    """n! times the sum of coefficients above cutoff of each cardinal basis."""
    for node in range(n + 1):
        coeffs = [1]
        for other in range(n + 1):
            if other != node:
                out = [0] * (len(coeffs) + 1)
                for power, coeff in enumerate(coeffs):
                    out[power] -= other * coeff
                    out[power + 1] += coeff
                coeffs = out
        yield (-1)**(n - node) * comb(n, node) * sum(coeffs[cutoff + 1:])


def check_interpolation():
    moments = 0
    for n in (1, 2, 5, 12, 32, 64):
        for cutoff in sorted({0, n // 2, n - 1, n}):
            weights = list(scaled_high_weights(n, cutoff))
            for power in range(n + 1):
                moment = sum(w * node**power for node, w in enumerate(weights))
                assert moment == factorial(n) * (power > cutoff)
                moments += 1
    cases = 0
    for n, u in ((2, 1), (3, 2), (4, 3), (3, 4)):
        # A product of signed univariates, with a separate cutoff in M_a.
        # Compare every first-low contribution, including boundary cases.
        factors = [[(-1)**(d + i) * (d + 2 * i + 1) for d in range(n + 1)]
                   for i in range(u)]
        den = factorial(n)**u
        for cutoff in range(n + 1):
            high = list(scaled_high_weights(n, cutoff))
            numerator = 0
            for a in range(u):
                subtotal = 0
                for nodes in product(range(n + 1), repeat=a):
                    sample = sum(factors[a][:cutoff + 1])
                    for i, node in enumerate(nodes):
                        sample *= sum(c * node**d for d, c in enumerate(factors[i]))
                    sample *= prod(sum(f) for f in factors[a + 1:])
                    subtotal += sample * prod(high[node] for node in nodes)
                subtotal *= factorial(n)**(u - a)
                expected = sum(
                    prod(f[d] for f, d in zip(factors, powers))
                    for powers in product(range(n + 1), repeat=u)
                    if powers[a] <= cutoff and all(d > cutoff for d in powers[:a])
                )
                assert subtotal == den * expected
                numerator += subtotal
                cases += 1
            assert numerator % den == 0
            all_high = prod(sum(f[cutoff + 1:]) for f in factors)
            assert numerator // den == prod(sum(f) for f in factors) - all_high
    print(f"MP exact: {moments} univariate moments; {cases} first-low coordinate sums")


def check_varying_mp_parameters():
    # s=N=2^m, m=2^r. Use a conservative rounded delta near 1024*r/sqrt(m).
    for r in (40, 64, 100, 160):
        m = 1 << r
        d = r // 2 - (1024 * r - 1).bit_length()
        assert d >= 2
        delta = 2.0**(-d)
        k = 1
        while 2 * log2(2 * k + 1) - (delta / 4)**2 * k / (2 * log(2)) > -d - 2:
            k *= 2
        u = 2 * k
        log_h = d * u
        assert u <= log_h <= m // 32  # L_R <= 2^u, H=2^log_h
        # Grid log cost <= u*(m+1); compare to sqrt(N) <= target exponent.
        assert (u * (m + 1)).bit_length() < m // 2
        print(f"MP log2 log2 N={r}, delta=2^-{d}, log2(H)/log2(N)={log_h/m:.7g}, "
              f"log2(grid size)<={u}*(log2(N)+1)")


if __name__ == "__main__":
    states = [p for weight in range(6) for p in partitions(weight)]
    checks = 0
    for nu, source, target in product(states, repeat=3):
        assert streamed(nu, source, target) == recurrence(nu, source, target)
        checks += 1
    print(f"Streamed matrix elements: {checks} matched recurrence (O2), weights 0 through 5")
    print(f"Appendix B: {check_crossing(2)} row/column pieces matched; all 16 crossings recovered")
    check_schedule()
    check_chunk_volumes()
    check_interpolation()
    check_varying_mp_parameters()
