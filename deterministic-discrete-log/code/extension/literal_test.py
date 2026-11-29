"""Runs inside the read-only bubblewrap root made by run-tests.sh."""
import ctypes
import errno
import runpy
import socket
from collections import Counter

# The job's inherited namespace has only loopback. Also deny all new sockets
# and io_uring before loading the reviewed graph implementation.
lib = ctypes.CDLL("libseccomp.so.2")
lib.seccomp_init.argtypes = [ctypes.c_uint32]
lib.seccomp_init.restype = ctypes.c_void_p
lib.seccomp_rule_add.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_int, ctypes.c_uint]
lib.seccomp_load.argtypes = [ctypes.c_void_p]
lib.seccomp_syscall_resolve_name.argtypes = [ctypes.c_char_p]
ctx = lib.seccomp_init(0x7fff0000)
assert ctx
for name in (b"socket", b"socketpair", b"io_uring_setup"):
    nr = lib.seccomp_syscall_resolve_name(name)
    assert nr >= 0 and lib.seccomp_rule_add(ctx, 0x50000 | errno.EPERM, nr, 0) == 0
assert lib.seccomp_load(ctx) == 0
try:
    socket.socket()
except PermissionError:
    pass
else:
    raise AssertionError("socket denial failed")

graph = runpy.run_path("/graph.py")
arithmetic = runpy.run_path("/wire_test.py")
Field = arithmetic["Field"]
remainder = arithmetic["remainder"]


class Weight:
    def __init__(self, bit, on):
        self.inputs, self.outputs, self.on = ((bit,),), (), on

    def ports(self):
        return self.inputs[0]

    def values(self, words):
        return []

    def entry(self, bits):
        return self.on if bits[0] else 1


def power(field, base, exponent):
    y = 1
    while exponent:
        if exponent & 1:
            y = field.multiply(y, base)
        base = field.multiply(base, base)
        exponent >>= 1
    return y


def circuit(field, a, h, lo, hi):
    net = graph["Network"]()
    b = field.b
    i, j = net.allocate(b), net.allocate(b)
    net.external = i, j
    z = graph["multiplier"](net, i, j)
    graph["less"](net, i, hi)
    graph["less"](net, j, field.N)
    borrow = ()
    for k, bit in enumerate(i):
        borrow, = net.gate("borrow", [(bit,), borrow], [1], [(lo >> k) & 1])
    net.gate("pin", [borrow], [], [0])
    stride = field.stride(3*b)
    weights = []
    for word, base in [(j, h), (z, power(field, a, field.N-1))]:
        for bit in word:
            w = Weight(bit, field.pack(base, stride))
            weights.append(w)
            net.gates.append(w)
            base = field.multiply(base, base)
    vertices, edges = graph["complete"](net)
    ports = Counter(port for e in edges for port in e)
    assert ports == Counter((v, k) for v, (_, ps) in enumerate(vertices) for k in range(len(ps)))
    for (u, s), (v, t) in edges:
        assert vertices[u][1][s] == vertices[v][1][t]
        assert (vertices[u][0] == "subdivision") != (vertices[v][0] == "subdivision")
    return net, z, weights, stride, vertices, edges


def check(field, a, h, lo, hi, full_box):
    net, z, weights, stride, vertices, edges = circuit(field, a, h, lo, hi)
    scalar = terms = 0
    N, b = field.N, field.b
    def trace(i, j, physical=False):
        bits, ok = net.assignment(i, j)
        assert sum(bits[pos] << k for k, pos in enumerate(z)) == i*j
        assert ok == (lo <= i < hi and j < N)
        value = int(ok)
        for w in weights:
            value *= w.entry([bits[w.ports()[0]]])
        if physical:
            local = 1
            for v, (kind, ports) in enumerate(vertices):
                vals = [bits[k] for k in ports]
                if kind == "gate":
                    local *= net.gates[v].entry(vals)
                elif kind != "cap":
                    local *= int(len(set(vals)) == 1)
            assert local == value
        return value
    for i in (range(1 << b) if full_box else range(lo, hi)):
        for j in (range(1 << b) if full_box else range(N)):
            scalar += trace(i, j)
            terms += 1
    for i, j in [(lo, 0), (max(lo, hi-1), N-1), (hi, N-1), (lo, N),
                 ((1 << b)-1, (1 << b)-1)]:
        trace(i, j, True)
    oracle = sum(power(field, a, i) == h for i in range(lo, hi))
    assert field.decode(scalar, stride, 3*b) == oracle % field.p
    return terms, len(edges)


def independent_coefficients():
    # Multiply the unreduced polynomials coefficient by coefficient and sum,
    # independently of radix multiplication and of the transform/carry core.
    cases = [(2, 2, 2, 3), (2, 3, 3, 5), (3, 2, 4, 7), (5, 2, 6, 17)]
    for p, n, a, h in cases:
        field = Field(p, n)
        b, N = field.b, field.N
        net, _, weights, stride, _, _ = circuit(field, a, h, 1, N)
        expected = [0] * (1+3*b*(n-1))
        scalar = 0
        for i in range(1, N):
            for j in range(N):
                bits, ok = net.assignment(i, j)
                assert ok
                term = 1
                for w in weights:
                    term *= w.entry([bits[w.ports()[0]]])
                scalar += term
                poly = [1]
                for base, word, width in [(h, j, b), (power(field, a, N-1), i*j, 2*b)]:
                    for k in range(width):
                        if word & (1 << k):
                            c = field.coeff[power(field, base, 1 << k)]
                            prod = [0] * (len(poly) + n - 1)
                            for u, value in enumerate(poly):
                                for v, factor in enumerate(c):
                                    prod[u+v] += value*factor
                            poly = prod
                for u, value in enumerate(poly):
                    expected[u] += value
        mask = (1 << stride) - 1
        recovered = [(scalar >> (k*stride)) & mask for k in range(len(expected))]
        assert not (scalar >> (len(expected)*stride))
        assert recovered == expected
    print("Exact unreduced coefficient vectors agreed in", len(cases), "additional networks.")
    field = Field(2, 2)
    # With radix two, the genuine constant polynomial 3 decodes as 1+T.
    assert remainder([3], field.f, 2) != remainder([1, 1], field.f, 2)
    print("Undersized radix detected on F4, a=h=1, I=[0,1).")


if __name__ == "__main__":
    print("p n packed_queries input_traces physical_edges_per_graph")
    for p in [2, 3, 5, 7]:
        for n in range(1, 5):
            field = Field(p, n)
            N = field.N
            # Cover all unit weights literally at the smallest widths. For
            # larger boxes include high product bits and a late matching i.
            if N <= 8:
                cases = [(a, h, lo, hi) for a in range(1, N+1) for h in range(1, N+1)
                         for lo, hi in [(0, N), (N//2, N)]]
            else:
                a = next(x for x in range(1, N+1) if len(field.powers(x)) == N)
                cases = [(a, power(field, a, N-1), N-1, N),
                         (1, 1, 0, min(p, N)), (a, a, 0, 2)]
            terms = 0
            for a, h, lo, hi in cases:
                count, edges = check(field, a, h, lo, hi, N <= 8)
                terms += count
            print(p, n, len(cases), terms, edges, flush=True)
    independent_coefficients()
