# usage: python3 -I decl-set-diff.py A.ndjson B.ndjson   prints declarations (kind name) in A but not in B, and in B but not in A.
# Counts each declaration record once; an "inductive" record is listed by all its type, constructor and recursor names.
import json, sys
def decls(path):
    names = {0: ""}; out = set()
    for line in open(path):
        if line.startswith('{"in"'):
            o = json.loads(line)
            if "str" in o: pre, s = o["str"]["pre"], o["str"]["str"]
            else: pre, s = o["num"]["pre"], str(o["num"]["i"])
            names[o["in"]] = s if names[pre] == "" else names[pre] + "." + s
            continue
        k = line[2:line.index('"', 2)]
        if k in ("meta",) or line.startswith('{"il"') or line.startswith('{"ie"'): continue
        if k not in ("def", "thm", "axiom", "opaque", "quot", "inductive"): continue
        o = json.loads(line)[k]
        if k == "inductive":
            for t in o["types"]: out.add(("inductive", names[t["name"]]))
            for c in o.get("ctors", []): out.add(("ctor", names[c["name"]]))
            for r in o.get("recs", []): out.add(("rec", names[r["name"]]))
        else:
            out.add((k, names[o["name"]]))
    return out
a, b = decls(sys.argv[1]), decls(sys.argv[2])
print(f"A: {len(a)} records/names, B: {len(b)}")
print("only in A:"); [print("  ", k, n) for k, n in sorted(a - b)]
print("only in B:"); [print("  ", k, n) for k, n in sorted(b - a)]
