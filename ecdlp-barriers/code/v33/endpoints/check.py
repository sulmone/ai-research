"""Check every pair-sum bin, its first mask, and the extremizers at both nodes."""
import csv
from pathlib import Path
import sys

run = None
bins = {-31: {}, 31: {}, 0: {}}
for line in Path(sys.argv[1]).read_text().splitlines():
    fields = line.split()
    if fields[0] == "RUN":
        assert run is None
        run = dict(field.split("=") for field in fields[1:])
        assert (run["L"], run["t"], run["other"]) == ("32", "-31", "31")
        assert int(run["states"]) == 2**32 and int(run["capped"]) == 0
    if fields[0] == "BIN":
        node, value, count = map(int, fields[1:4])
        assert value not in bins[node]
        bins[node][value] = count, tuple(int(mask, 16) for mask in fields[4:])
with Path(__file__).with_name("pair-histogram.tsv").open() as source:
    recorded = {int(row["pair"]): (int(row["states"]), int(row["first_state_hex"], 16))
                for row in csv.DictReader(source, delimiter="\t")}
assert run is not None and len(recorded) == 230
assert {v: (count, masks[0]) for v, (count, masks) in bins[0].items()} == recorded
for node in bins:
    assert sum(count for count, _ in bins[node].values()) == 2**32
for node, value, masks in ((-31, 192, (0x55555555,)), (31, 192, (0xaaaaaaaa,)),
                           (0, 383, (0x55555555, 0xaaaaaaaa))):
    assert max(bins[node]) == value and bins[node][value] == (len(masks), masks)
print("PASS 4294967296 states, pair maximum 383, both alternating states, 230 histogram bins")
