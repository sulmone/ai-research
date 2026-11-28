# usage: python3 -I list-names.py EXPORT.ndjson PREFIX   prints declaration names starting with PREFIX
import json, sys
names = {0: ""}; want = sys.argv[2]; decl_names = set()
for line in open(sys.argv[1]):
    if line.startswith('{"in"'):
        o = json.loads(line)
        if "str" in o: pre, s = o["str"]["pre"], o["str"]["str"]
        else: pre, s = o["num"]["pre"], str(o["num"]["i"])
        names[o["in"]] = s if names[pre] == "" else names[pre] + "." + s
    elif line.startswith('{"thm"') or line.startswith('{"def"') or line.startswith('{"opaque"'):
        o = json.loads(line); o = next(iter(o.values()))
        n = names[o["name"]]
        if n.startswith(want): decl_names.add(line[2:5] + " " + n)
print("\n".join(sorted(decl_names)))
