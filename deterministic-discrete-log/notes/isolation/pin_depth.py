"""Check the centered, two-block fixture for the pin-depth example."""
from fractions import Fraction
from math import prod

from check import cyclic

p = 12289
size = 8193
generator = 11
first, last = [
    {x for x in range(1, p) if (a*x + 4096) % p < size}
    for a in (1, 19)
]
for block in (first, last):
    assert {-x % p for x in block} == block
    assert {1, generator, 13} <= block
assert len(last) > (p-1)//2

powers = [pow(generator, i, p) for i in range(p-1)]
assert len(set(powers)) == p-1
hist = cyclic([int(x in first) for x in powers], [int(x in last) for x in powers])
mean = Fraction((p-1)*size, p)**2
potential = ((p-1)*sum(n*n for n in hist) + 64*(sum(hist)-mean)**2)/mean**2
assert potential < Fraction(64, 57)
# Any product can end with a pair from the last block. Fill the products
# in first-entry order to reproduce the prescribed lexicographic choice.
labels = {}
remaining = set(range(1, p))
for left in sorted(last):
    inverse = pow(left, -1, p)
    for target in tuple(remaining):
        right = target*inverse % p
        if right in last:
            labels[target] = sum(x in (13, p-13) for x in (left, right)) % 2
            remaining.remove(target)
    if not remaining:
        break
assert not remaining
assert all(labels[x] == int(x in (13, p-13)) for x in last)
assert all(labels[x] == labels[-x % p] for x in labels)
assert labels[1] == labels[generator] == 0 and labels[13] == 1
completion = (1, 2, 13, pow(26, -1, p))
assert all(x in block for x, block in zip(completion, (first, first, last, last)))
assert prod(completion) % p == 1 and sum(labels[x] for x in completion) % 2 == 1
print("good source potential:", potential, "; normalized direction support:", sum(labels[x] for x in first | last))
print("target-1 three-pin completion:", *completion, "; homogeneous row value 1 mod 2")
