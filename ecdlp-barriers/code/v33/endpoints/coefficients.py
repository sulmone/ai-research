"""Build the 2L coefficients of each local entry modulo 2^256, little endian."""
import argparse
from math import prod
from pathlib import Path


def write_table(length):
    nodes = range(-length, length)
    denom = prod(-q for q in nodes if q)
    power = abs(denom) & -abs(denom)
    modulus = 1 << 256
    inverse = pow(denom // power, -1, modulus)
    alpha = 2 * length
    with Path(f"weights{length}.bin").open("wb") as out:
        for t in nodes:
            if t == 0:
                continue
            poly = [1]
            for q in nodes:
                poly = [a * (t - q) + b * alpha
                        for a, b in zip(poly + [0], [0] + poly)]
            for d in range(1 - length, length):
                quotient = []
                carry = 0
                for c in reversed(poly[1:]):
                    carry, rem = divmod(c - (t - d) * carry, alpha)
                    assert rem == 0
                    quotient.append(carry)
                assert poly[0] == (t - d) * carry
                for c in reversed(quotient):
                    scaled, rem = divmod(c, power)
                    assert rem == 0
                    out.write(((scaled * inverse) % modulus).to_bytes(32, "little"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int, nargs="+", choices=[4, 8, 16, 32])
    for length in parser.parse_args().length:
        write_table(length)
