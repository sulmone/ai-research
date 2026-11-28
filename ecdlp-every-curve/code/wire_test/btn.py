"""Minimal Boolean tensor network (BTN) framework for the wire-level test of Lemma 4.3 (2026-11-27).

A BTN [Bochum, Definition 1] is a multigraph with one bit per edge and a 0/1 predicate per vertex.
Contract(BTN) = number of edge assignments that satisfy every vertex predicate.

API (gadget code uses only this):
  N = BTN()
  e = N.edge()                  new edge (one bit), returns an int id
  w = N.word(d)                 list of d new edges, least significant bit first
  N.vertex(edges, pred, name)   add a vertex; pred(bits_tuple) -> bool, bits in the order of `edges`
  N.const(e, bit)               pin edge e to a public constant (a degree-1 vertex)
  N.const_word(w, value)        pin a word to an integer constant (LSB first)
  N.finalize()                  composition rule [Bochum, "Composing gadgets"]: every edge used by
                                more than two vertex ports is split by one equality vertex
                                (count-preserving); every edge with exactly one port gets a degree-1
                                tautology vertex (an interface end); an edge with no port raises.
Gadget writers may therefore use the same edge in several vertices ("sharing words").
Vertices must have small degree (<= 12) so predicates can be tabulated.
"""
import itertools


class BTN:
    def __init__(self):
        self.ports = []      # edge -> list of vertex ids
        self.V = []          # vertex -> (edges tuple, pred, name)
        self.final = False

    def edge(self):
        self.ports.append([])
        return len(self.ports) - 1

    def word(self, d):
        return [self.edge() for _ in range(d)]

    def vertex(self, edges, pred, name=''):
        edges = tuple(edges)
        assert len(edges) <= 12, f'vertex {name} has degree {len(edges)}'
        vid = len(self.V)
        self.V.append((edges, pred, name))
        for e in edges:
            self.ports[e].append(vid)
        return vid

    def const(self, e, bit):
        bit = int(bit)
        return self.vertex([e], lambda t, b=bit: t[0] == b, f'const{bit}')

    def const_word(self, w, value):
        assert 0 <= value < 2 ** len(w), (value, len(w))
        for i, e in enumerate(w):
            self.const(e, (value >> i) & 1)

    def finalize(self):
        """Apply the composition rule so that every edge has exactly two ends."""
        assert not self.final
        n = len(self.ports)
        for e in range(n):
            ps = self.ports[e]
            if len(ps) == 0:
                raise ValueError(f'edge {e} is used by no vertex (a free bit would double every count)')
            if len(ps) == 1:
                self.vertex([e], lambda t: True, 'interface-end')
            elif len(ps) > 2:
                # re-route: keep e for the first user, give every other user a fresh copy edge,
                # and join all copies with one equality vertex (degree = number of users).
                users = ps[:]
                copies = []
                for k, v in enumerate(users):
                    if k == 0:
                        continue
                    c = self.edge()
                    edges, pred, name = self.V[v]
                    # replace the first remaining occurrence of e in this vertex by c
                    lst = list(edges)
                    i = lst.index(e)
                    lst[i] = c
                    self.V[v] = (tuple(lst), pred, name)
                    self.ports[c].append(v)
                    copies.append(c)
                self.ports[e] = [users[0]]
                allc = [e] + copies
                # equality vertex; split into a tree if too many users
                self._eq_tree(allc)
        self.final = True
        for e, ps in enumerate(self.ports):
            assert len(ps) == 2, (e, ps)

    def _eq_tree(self, edges):
        while len(edges) > 8:
            head, edges = edges[:7], edges[7:]
            j = self.edge()
            self.vertex(head + [j], lambda t: len(set(t)) == 1, 'eq')
            edges = edges + [j]
        self.vertex(edges, lambda t: len(set(t)) == 1, 'eq')

    def stats(self):
        return {'edges': len(self.ports), 'vertices': len(self.V),
                'max_degree': max(len(v[0]) for v in self.V) if self.V else 0}


def brute_force_count(N, max_edges=24):
    """Exhaustive Contract for tiny networks (testing gadgets only)."""
    n = len(N.ports)
    assert n <= max_edges, n
    c = 0
    for x in itertools.product((0, 1), repeat=n):
        if all(pred(tuple(x[e] for e in edges)) for edges, pred, _ in N.V):
            c += 1
    return c


def to_bits(v, d):
    return [(v >> i) & 1 for i in range(d)]
