import json, sys
d = json.load(open(sys.argv[1] + "/measure.json"))
s3 = {(r["p"], r["m"], r["cut"]): r for r in json.load(open(sys.argv[1] + "/s3_robl.json"))}
print("| network | p | m | separator | wires | log2 rk_Q(L) | log2 rk_F2(L) | fixed-R req (Q/F2, log2) | Thm 2 req log2 | Thm 1 req log2 | E2 synth min(jk,b) |")
print("|---|---|---|---|---|---|---|---|---|---|---|")
for r in d:
    if "chain" in r["cut"] or "tree" in r["cut"]:
        fr = f'{r["log2_req_fixR"]} ({r["req_fixR_Q"]}/{r["req_fixR_F2"]})'
        print(f'| {r["network"].split(" ")[0]} | {r["p"]} | {r["m"]} | {r["cut"]} | {r["wires"]} | {r["log2_rank_L_Q"]} | {r["log2_rank_L_F2"]} | {fr} | {r["log2_req_Robl"]} | {r.get("log2_req_seed","-")} | {r["e2_synth"]} |')
    else:
        print(f'| Bochum hashed index | {r["p"]} | {r["m"]} | {r["cut"]} | {r["wires"]} | {r["log2_rank_L"]} (rows = sampled seeds x indices) | same | - | - | {r["log2_req_seed"]}' + (f' (measured rank of M_i: Q {r["rank_Mi_Q"]}, F2 {r["rank_Mi_F2"]}; |Q_i| = {r["req_seed"]})' if "rank_Mi_Q" in r else f' (|Q_i| = {r["req_seed"]})') + ' | - |')
print()
print("| S3 chain, x_R open | p | m | separator | wires | rk_Q(L) | rk_F2(L) | Thm 2 req rank Q | Thm 2 req rank F2 |")
print("|---|---|---|---|---|---|---|---|---|")
for r in s3.values():
    print(f'| | {r["p"]} | {r["m"]} | {r["cut"]} | {r["wires"]} | {r["rank_L_Q"]} | {r["rank_L_F2"]} | {r["req_Robl_Q"]} | {r["req_Robl_F2"]} |')
sc = json.load(open(sys.argv[1] + "/scaling.json"))
print()
print("| p | b | m | base | block sizes | log2 Im S_<=j, j=1..m-1 | E2 synth | Thm 2 sum | Thm 1 total | b(m-1)/2 | explicit chain wires | free bits |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for r in sc:
    print(f'| {r["p"]} | {r["b"]} | {r["m"]} | {r["base"]} | {r["block_sizes"][0]} | {", ".join(str(c["log2_Im"]) for c in r["cuts"])} | {", ".join(str(c["e2_synth"]) for c in r["cuts"])} | {r["thm2_sum_bits"]} | {r["thm1_total_bits"]} | {r["b_m1_over2"]} | {r["explicit_chain_wires"]} | {r["free_bits"]} |')
