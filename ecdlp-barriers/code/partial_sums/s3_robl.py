"""Theorem 2 requirement for the x-only S3 chain: rank of the unfolding of W(x, x_R) across
chain cut j, rows x_{<=j}, columns (x_{>j}, x_R), over Q and F_2; W contracted by the network."""
import itertools, json, random, sys
sys.path.insert(0, sys.argv[1])
from nets import *
import measure as M

def main():
    rnd = random.Random(2028)
    out = []
    for p, m in ((1009, 3), (1009, 4), (4099, 3)):
        while True:
            E = prime_order_curve(p, rnd)
            Bx0 = round(p ** (1 / m)) + (2 if m == 4 else 1)
            if sum(1 for x in range(Bx0) if legendre(x ** 3 + E.a * x + E.b, p) >= 0) >= Bx0 // 2:
                break
        Bx = round(p ** (1 / m)) + (2 if m == 4 else 1)
        net = s3_chain_open_target(E, m, Bx)
        opens = [v.name for v in net.open_vars()]
        xo = [o for o in opens if o != "xR"]
        W = {}
        for vals in itertools.product(*[net.vars[o].domain for o in xo]):
            fixed = dict(zip(xo, vals))
            sols = net.enumerate(net.cons, fixed)
            for s_ in sols:
                key = tuple(s_[o] for o in opens)
                W[key] = W.get(key, 0) + 1
        for j in range(m - 1):
            left = [f"x{i}" for i in range(j + 1)]
            rows, _, cut, wires, lopen = M.left_tensor(net, set(range(j + 1)))
            lq, l2, _ = M.rank_exact(rows, None)
            q, f2 = M.unfold_rank(opens, W, left)
            rec = dict(network=f"S3-chain box Bx={Bx}, x_R open", p=p, r=E.order, m=m, cut=f"chain j={j}",
                       wires=wires, rank_L_Q=lq, rank_L_F2=l2, req_Robl_Q=q, req_Robl_F2=f2,
                       log2_req_Robl_Q=M.lg(q), log2_req_Robl_F2=M.lg(f2))
            print(json.dumps(rec), flush=True)
            out.append(rec)
    json.dump(out, open(sys.argv[2], "w"), indent=1)

main()
