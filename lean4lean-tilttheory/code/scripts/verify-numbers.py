#!/usr/bin/env python3
"""Check every reported number of this project against the run records.

usage: python3 -I code/scripts/verify-numbers.py [--self-test]      (from the project folder)

What is checked
* The result tables results/main-4.37.tsv, results/targeted-lean4lean-4.35.tsv and
  results/full-lean4lean-4.35.tsv, row by row (strict): every time, memory figure (GB, GiB,
  KiB), declaration count, export size and digest in a row must equal a value derived from that
  row's own run record (results/logs/[main-]l4l-<run>.log.meta and .mem); rows that cite
  Sutherland's page are checked against results/external/sutherland-page-excerpt.txt.
* The reproducer records results/repro/<run>.meta (+ .mem, .log, .info; format of
  code/repro/scripts/run.sh): start/end, GNU time "Elapsed", the cgroup "memory.peak" line,
  each 15-s cgroup sample and its offset, the cap (mem=NG), LEAN_STACK_SIZE_KB, export sizes
  (size= in .info, the export's .log), "checked N declarations" lines, and systemd journal lines
  quoted in the .meta. GNU time's max RSS is NOT used there (it is the sandbox wrapper's).
  Lines of the documents that name such a run in backticks (`l4l-reproA`) must match its record.
  The sample offsets of these runs count only for lines that name the run.
  results/repro/*.sha256 and tool-hashes.txt give digests; results/external/upstream-items.txt
  gives the numbers quoted from upstream issues and pull requests.
* README.md, code/repro/README.md and paper/paper.tex (prose and tables, outside code blocks and diffs): every number
  with a unit of time, memory, declarations, bytes or build jobs, and every sha256 digest (full or
  elided as abcd1234…12345678), must equal a value derived from some shipped record (same
  category, after rounding to the precision written). Numbers that are settings, requirements or
  bounds rather than measurements are listed, with a reason, in results/verify-exempt.tsv.

Values derived from the records: GNU time "Elapsed" and "Maximum resident set size (kbytes)"
(KiB x 1024 = bytes; GB = 1e9 bytes); start/end times; the offset and value of each 30-s cgroup
sample in .mem files; caps (memmax, in GiB, also as GB); LEAN_STACK_SIZE_KB; checker lines
("checked N declarations"); declaration-line counts; export sizes (size=); systemd journal lines
quoted in .meta notes; build summaries (results/logs/builds.txt, build-435-*.time); declaration
counts (results/decl-counts.txt); every 64-hex digest in results/; and the quoted page excerpt.

Each claim prints one line: OK, EXEMPT, MISMATCH (a table value that differs from its own run's
record) or NO-SOURCE (no record has that value). Exit status 1 on any MISMATCH or NO-SOURCE.
--self-test copies the project text to a temporary folder, changes one number at a time (three
cases), and checks that each change makes the run fail.
"""
import glob, math, os, re, shutil, sys, tempfile
from datetime import datetime

def find_root():
    d = os.path.dirname(os.path.abspath(__file__))
    while d != "/":
        if os.path.isfile(os.path.join(d, "README.md")) and os.path.isdir(os.path.join(d, "results")):
            return d
        d = os.path.dirname(d)
    sys.exit("project root not found")

NUM = r"\d[\d,]*(?:\.\d+)?"
def num(s): return float(s.replace(",", ""))

class Src:
    """Values derived from records, by category, with where they came from."""
    def __init__(self):
        self.v = {k: [] for k in ("dur", "bytes_mem", "gib", "kib", "decl", "size", "jobs", "hash", "ms")}
    def add(self, cat, val, where): self.v[cat].append((val, where))
    def find(self, cat, pred):
        for val, where in self.v[cat]:
            if pred(val): return where
        return None

def hms(s):
    # "3:38.52" (m:ss) or "1:02:03" (h:mm:ss)
    p = s.split(":")
    sec = 0.0
    for x in p: sec = sec * 60 + float(x)
    return sec

def ts(s): return datetime.strptime(s, "%Y-%m-%d %H:%M:%S")

def load_run(src, meta, label):
    txt = open(meta, encoding="utf-8").read()
    start = re.search(r"^start (\S+ \S+) .*?(?:size=(\d+))? memmax=(\d+)G", txt, re.M)
    st = None
    if start:
        st = ts(start.group(1))
        if start.group(2): src.add("size", int(start.group(2)), f"{label} size=")
        g = int(start.group(3))
        src.add("gib", g, f"{label} memmax={g}G")
        src.add("bytes_mem", g * 2**30, f"{label} cap {g} GiB")
    m = re.search(r"size=(\d+)", txt)
    if m: src.add("size", int(m.group(1)), f"{label} size=")
    m = re.search(r"stack_kb=(\d+)", txt)
    if m: src.add("gib", int(m.group(1)) / 2**20, f"{label} LEAN_STACK_SIZE_KB={m.group(1)}")
    for m in re.finditer(r"^end (\S+ \S+) rc=", txt, re.M):
        if st: src.add("dur", (ts(m.group(1)) - st).total_seconds(), f"{label} start..end")
    for m in re.finditer(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([\d:.]+)", txt):
        src.add("dur", hms(m.group(1)), f"{label} Elapsed {m.group(1)}")
    for m in re.finditer(r"Maximum resident set size \(kbytes\): (\d+)", txt):
        k = int(m.group(1)); src.add("kib", k, f"{label} MaxRSS {k} KiB"); src.add("bytes_mem", k * 1024, f"{label} MaxRSS {k} KiB")
    for m in re.finditer(r"checked (\d+) declarations", txt):
        src.add("decl", int(m.group(1)), f"{label} checker")
    for m in re.finditer(r"declaration lines in the log[^:]*: (\d+)", txt):
        src.add("decl", int(m.group(1)), f"{label} log lines")
    for m in re.finditer(r"(\d+(?:\.\d+)?)G memory peak", txt):
        src.add("gib", float(m.group(1)), f"{label} systemd peak {m.group(1)}G")
    for m in re.finditer(r"Consumed (\d+)min ([\d.]+)s CPU", txt):
        pass
    for m in re.finditer(r"^(\d+)$", txt, re.M):           # cgroup memory.peak, bytes
        src.add("bytes_mem", int(m.group(1)), f"{label} memory.peak")
    mem = meta[:-len(".meta")] + ".mem"
    if os.path.exists(mem):
        day = st.date() if st else None
        for line in open(mem):
            p = line.split()
            if len(p) != 2: continue
            b = int(p[1]); src.add("bytes_mem", b, f"{label} .mem {p[0]}")
            if st:
                t = datetime.combine(day, datetime.strptime(p[0], "%H:%M:%S").time())
                src.add("dur", (t - st).total_seconds(), f"{label} .mem offset {p[0]}")
    for m in re.finditer(r"\b[0-9a-f]{64}\b", txt): src.add("hash", m.group(0), label)

def load_repro_run(src, meta, label):
    """A record made by code/repro/scripts/run.sh (results/repro/<run>.meta and siblings)."""
    txt = open(meta, encoding="utf-8").read()
    base = meta[:-len(".meta")]
    st = None
    m = re.search(r"^start (\S+ \S+) mem=(\d+)G", txt, re.M)
    if m:
        st = ts(m.group(1)); g = int(m.group(2))
        src.add("gib", g, f"{label} mem={g}G"); src.add("bytes_mem", g * 2**30, f"{label} cap {g} GiB")
    m = re.search(r"^end (\S+ \S+) rc=\d+ wall=([\d.]+)s", txt, re.M)
    if m:
        src.add("dur", float(m.group(2)), f"{label} wall")
        if st: src.add("dur", (ts(m.group(1)) - st).total_seconds(), f"{label} start..end")
    for m in re.finditer(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([\d:.]+)", txt):
        src.add("dur", hms(m.group(1)), f"{label} Elapsed {m.group(1)}")
    for m in re.finditer(r"cgroup memory\.peak (\d+)", txt):
        src.add("bytes_mem", int(m.group(1)), f"{label} cgroup memory.peak")
    for m in re.finditer(r"LEAN_STACK_SIZE_KB=(\d+)", txt):
        src.add("gib", int(m.group(1)) / 2**20, f"{label} LEAN_STACK_SIZE_KB={m.group(1)}")
    for m in re.finditer(r"(\d+(?:\.\d+)?)G memory peak", txt):
        src.add("gib", float(m.group(1)), f"{label} systemd peak {m.group(1)}G")
    for ext in (".log", ".info"):
        if os.path.exists(base + ext):
            t2 = open(base + ext, encoding="utf-8", errors="replace").read()
            for m in re.finditer(r"checked (\d+) declarations", t2): src.add("decl", int(m.group(1)), f"{label[:-5]}{ext} checker")
            for m in re.finditer(r"size=(\d+)", t2): src.add("size", int(m.group(1)), f"{label[:-5]}{ext} size=")
            for m in re.finditer(r"\b[0-9a-f]{64}\b", t2): src.add("hash", m.group(0), label[:-5] + ext)
    if os.path.exists(base + ".mem"):
        day = st.date() if st else None
        for line in open(base + ".mem"):
            p = line.split()
            if len(p) != 2: continue
            if st:
                t = datetime.combine(day, datetime.strptime(p[0], "%H:%M:%S").time())
                if t < st: continue      # a sample from before this run's start (an earlier run): ignored
                src.add("dur", (t - st).total_seconds(), f"{label[:-5]}.mem offset {p[0]}")
            src.add("bytes_mem", int(p[1]), f"{label[:-5]}.mem {p[0]}")

def load_upstream(src, path):
    """Numbers quoted from upstream issues and pull requests (results/external/upstream-items.txt)."""
    t = open(path, encoding="utf-8").read(); L = "upstream-items.txt"
    for m in re.finditer(rf"({NUM}) GB", t): src.add("bytes_mem", num(m.group(1)) * 1e9, L)
    for m in re.finditer(rf"({NUM}) declaration", t): src.add("decl", int(num(m.group(1))), L)

def load_text_numbers(src, path, label):
    t = open(path, encoding="utf-8").read()
    for m in re.finditer(r"\b[0-9a-f]{64}\b", t): src.add("hash", m.group(0), label)
    for m in re.finditer(r"Build completed successfully \((\d+) jobs\)", t): src.add("jobs", int(m.group(1)), label)
    for m in re.finditer(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): ([\d:.]+)", t): src.add("dur", hms(m.group(1)), label)
    sts = re.findall(r"^start (\S+ \S+)", t, re.M); ens = re.findall(r"^end (\S+ \S+) rc=", t, re.M)
    for a, b in zip(sts, ens): src.add("dur", (ts(b) - ts(a)).total_seconds(), label + " start..end")
    for m in re.finditer(r"(?:lean4lean-count|total|def|thm|inductive|axiom|quot|opaque)=(\d+)", t): src.add("decl", int(m.group(1)), label)
    for m in re.finditer(r"checked (\d+) declarations", t): src.add("decl", int(m.group(1)), label)

def load_external(src, path):
    t = open(path, encoding="utf-8").read(); L = "Sutherland page excerpt"
    for m in re.finditer(r"(\d+) h (\d+) min(?: (\d+) s)?", t):
        src.add("dur", int(m.group(1)) * 3600 + int(m.group(2)) * 60 + int(m.group(3) or 0), L)
    for m in re.finditer(r"(?<![h\d] )(\d+) min (\d+) s", t): src.add("dur", int(m.group(1)) * 60 + int(m.group(2)), L)
    for m in re.finditer(rf"({NUM}) GB", t): src.add("bytes_mem", num(m.group(1)) * 1e9, L)
    for m in re.finditer(rf"({NUM}) declaration", t): src.add("decl", int(num(m.group(1))), L)
    for m in re.finditer(rf"({NUM}) bytes", t): src.add("size", int(num(m.group(1))), L)
    for m in re.finditer(rf"({NUM}) ms\b", t): src.add("ms", int(num(m.group(1))), L)
    for m in re.finditer(r"\b[0-9a-f]{64}\b", t): src.add("hash", m.group(0), L)

def build_index(root):
    src = Src(); runs = {}
    for meta in sorted(glob.glob(os.path.join(root, "results/logs/*.meta"))):
        base = os.path.basename(meta)[:-len(".log.meta")]
        one = Src(); load_run(one, meta, "results/logs/" + os.path.basename(meta)); runs[base] = one
        for k in one.v: src.v[k] += one.v[k]
    for f in glob.glob(os.path.join(root, "results/logs/builds.txt")) + glob.glob(os.path.join(root, "results/logs/build-435-*.time")):
        load_text_numbers(src, f, os.path.relpath(f, root))
    for f in glob.glob(os.path.join(root, "results/*.sha256")) + glob.glob(os.path.join(root, "results/*.txt")):
        load_text_numbers(src, f, os.path.relpath(f, root))
    for meta in sorted(glob.glob(os.path.join(root, "results/repro/*.meta"))):
        base = os.path.basename(meta)[:-len(".meta")]
        one = Src(); load_repro_run(one, meta, "results/repro/" + os.path.basename(meta)); runs[base] = one
        # memory-sample offsets (every 15 s) would match almost any duration; they count only for
        # lines that name this run, so they stay out of the pool of all records
        for k in one.v: src.v[k] += [(v, w) for v, w in one.v[k] if ".mem offset" not in w]
    for f in glob.glob(os.path.join(root, "results/repro/*.sha256")) + glob.glob(os.path.join(root, "results/repro/*.txt")):
        load_text_numbers(src, f, os.path.relpath(f, root))
    up = os.path.join(root, "results/external/upstream-items.txt")
    if os.path.exists(up): load_upstream(src, up)
    ext = Src(); load_external(ext, os.path.join(root, "results/external/sutherland-page-excerpt.txt"))
    for k in ext.v: src.v[k] += ext.v[k]
    return src, runs, ext

def decimals(s): return len(s.split(".")[1]) if "." in s else 0

def claims(text, tsv=False):
    """Yield (category, written, predicate-builder) for every unit-tagged number in text."""
    out = []
    taken = []
    def add(m, cat, pred):
        if any(a < m.end() and m.start() < b for a, b in taken): return
        taken.append((m.start(), m.end())); out.append((m.start(), cat, m.group(0), pred))
    for m in re.finditer(r"\b(\d+) h (\d+) min(?: (\d+) s)?", text):
        x = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + int(m.group(3) or 0)
        tol = 1.5 if m.group(3) else 60
        add(m, "dur", lambda v, x=x, tol=tol: abs(v - x) <= tol)
    for m in re.finditer(r"\b(\d+) min (\d+) s\b", text):
        x = int(m.group(1)) * 60 + int(m.group(2))
        add(m, "dur", lambda v, x=x: abs(v - x) <= 1.0)
    for m in re.finditer(r"\b(\d+(?:\.\d+)?) min\b", text):
        x = float(m.group(1)) * 60; tol = 60 if "." not in m.group(1) else 6
        add(m, "dur", lambda v, x=x, tol=tol: abs(v - x) <= tol)
    for m in re.finditer(r"\b(\d+(?:\.\d+)?) s\b", text):
        # "7.4 s": within 0.1 s (one unit of the written precision); "15 s": within 1 s
        x = float(m.group(1)); tol = 0.1 if "." in m.group(1) else 1.0
        add(m, "dur", lambda v, x=x, tol=tol: abs(v - x) <= tol)
    for m in (re.finditer(r"(?<![\d.:])(\d{1,2}):(\d\d)(?![\d:])", text) if tsv else ()):
        x = int(m.group(1)) * 60 + int(m.group(2)); add(m, "dur", lambda v, x=x: abs(v - x) <= 1.0)
    for m in re.finditer(rf"({NUM}) GB\b", text):
        s = m.group(1); x = num(s); k = decimals(s)
        add(m, "bytes_mem", lambda v, x=x, k=k: abs(round(v / 1e9, k) - x) < 1e-9)
    for m in re.finditer(rf"({NUM}) ?GiB\b", text):
        s = m.group(1); x = num(s); k = decimals(s)
        add(m, "gib", lambda v, x=x, k=k: abs(round(v, k) - x) < 1e-9)
    for m in re.finditer(rf"({NUM}) KiB\b", text):
        x = int(num(m.group(1))); add(m, "kib", lambda v, x=x: v == x)
    for m in re.finditer(rf"({NUM})(?:st|nd|rd|th)? declarations?\b", text):
        x = int(num(m.group(1))); add(m, "decl", lambda v, x=x: v == x)
    for m in re.finditer(r"checked (\d+) declarations", text):
        x = int(m.group(1)); add(m, "decl", lambda v, x=x: v == x)
    for m in re.finditer(r"\b(\d{1,3}(?:,\d{3}){2,}) (?:B|bytes)\b", text):
        x = int(num(m.group(1))); add(m, "size", lambda v, x=x: v == x)
    for m in re.finditer(rf"({NUM}) jobs\b", text):
        x = int(num(m.group(1))); add(m, "jobs", lambda v, x=x: v == x)
    for m in re.finditer(rf"({NUM}) ms\b", text):
        x = int(num(m.group(1))); add(m, "ms", lambda v, x=x: v == x)
    for m in re.finditer(rf"({NUM}) MB\b", text):
        add(m, "MB", lambda v: False)
    for m in re.finditer(r"\b[0-9a-f]{64}\b", text):
        h = m.group(0); add(m, "hash", lambda v, h=h: v == h)
    for m in re.finditer(r"\b([0-9a-f]{8})…([0-9a-f]{4,8})\b", text):
        a, b = m.group(1), m.group(2); add(m, "hash", lambda v, a=a, b=b: v.startswith(a) and v.endswith(b))
    return sorted(out)

def strip_code(text):
    """Blank out fenced code blocks (``` and \\begin{Verbatim}), keeping line numbers."""
    def blank(m): return re.sub(r"[^\n]", " ", m.group(0))
    text = re.sub(r"```.*?```", blank, text, flags=re.S)
    text = re.sub(r"\\begin\{Verbatim\}.*?\\end\{Verbatim\}", blank, text, flags=re.S)
    return text

def load_exempt(root):
    ex = []
    p = os.path.join(root, "results/verify-exempt.tsv")
    if os.path.exists(p):
        for line in open(p, encoding="utf-8"):
            if line.startswith("#") or not line.strip(): continue
            f, tok, rx, why = line.rstrip("\n").split("\t")
            ex.append((f, tok, re.compile(rx), why))
    return ex

def runs_named(line, runs):
    """Run records named on a line: backticked words equal to a run name (or its declaration)."""
    out = []
    for w in re.findall(r"`([^`]+)`", line):
        w = re.sub(r"\.log\.(meta|mem)$", "", w.replace("New.Variety.", "").replace("results/logs/", ""))
        w = re.sub(r"^results/repro/|\.(meta|mem|log|info)$", "", w)
        for k in (w, "a-" + w, "main-l4l-" + w, "l4l-" + w):
            if k in runs and runs[k] not in out: out.append(runs[k])
    return out

def lineno(text, pos): return text.count("\n", 0, pos) + 1

def check(root, quiet=False):
    src, runs, ext = build_index(root)
    exempt = load_exempt(root)
    bad = 0; counts = {"OK": 0, "EXEMPT": 0, "MISMATCH": 0, "NO-SOURCE": 0}
    def report(kind, where, written, why):
        nonlocal bad
        counts[kind] += 1
        if kind in ("MISMATCH", "NO-SOURCE"): bad += 1
        if not quiet: print(f"{kind:9} {where:42} {written!r:28} {why}")
    # 1. tables, strict per row
    for tsv in ("results/main-4.37.tsv", "results/targeted-lean4lean-4.35.tsv", "results/full-lean4lean-4.35.tsv"):
        p = os.path.join(root, tsv)
        for i, line in enumerate(open(p, encoding="utf-8"), 1):
            if line.startswith("#") or i == 1 or line.startswith("run\t") or line.startswith("edition\t"): continue
            cells = line.rstrip("\n").split("\t")
            if "full-lean4lean" in tsv:
                own = ext if "Sutherland" in line else runs.get("l4l-patched-full")
            else:
                own = runs.get(("main-l4l-" if "main-4.37" in tsv else "l4l-") + cells[0])
            for _, cat, written, pred in claims(line, tsv=True):
                if own is None:
                    report("NO-SOURCE", f"{tsv}:{i}", written, f"no record for run {cells[0]}"); continue
                w = own.find(cat, pred) if cat in own.v else None
                if w is None and cat == "hash": w = src.find("hash", pred)
                if w: report("OK", f"{tsv}:{i}", written, w)
                else:
                    g = src.find(cat, pred) if cat in src.v else None
                    report("MISMATCH" if g else "NO-SOURCE", f"{tsv}:{i}", written,
                           f"not in this row's record ({cells[0]})" + (f"; found elsewhere: {g}" if g else ""))
    # 2. README and report: every unit-tagged number must come from some record
    for doc in ("README.md", "code/repro/README.md", "paper/paper.tex"):
        p = os.path.join(root, doc)
        if not os.path.exists(p): continue
        raw = open(p, encoding="utf-8").read(); text = strip_code(raw)
        if doc.endswith(".tex"):
            text = text.replace("~", " ")      # LaTeX ties (3~min~39~s, 1.85~GB) are spaces; same length
        for pos, cat, written, pred in claims(text):
            where = f"{doc}:{lineno(text, pos)}"
            linetxt = text.splitlines()[lineno(text, pos) - 1]
            ex = next((why for f, tok, rx, why in exempt if f == doc and tok == written and rx.search(linetxt)), None)
            if ex: report("EXEMPT", where, written, ex); continue
            named = runs_named(linetxt, runs)
            if named and cat not in ("hash",):
                w = next((r.find(cat, pred) for r in named if cat in r.v and r.find(cat, pred)), None)
                if w: report("OK", where, written, w + " (run named on the line)"); continue
                g = src.find(cat, pred) if cat in src.v else None
                if g and cat in ("dur", "bytes_mem", "kib", "decl", "size"):
                    # the line names runs, but this value is only in another run's record
                    report("MISMATCH", where, written, f"not in the record of the run named on the line; found elsewhere: {g}"); continue
            w = src.find(cat, pred) if cat in src.v else None
            if w: report("OK", where, written, w)
            else: report("NO-SOURCE", where, written, f"no record has this {cat} value")
    if not quiet:
        print(f"\nSUMMARY: {counts['OK']} OK, {counts['EXEMPT']} EXEMPT, {counts['MISMATCH']} MISMATCH, {counts['NO-SOURCE']} NO-SOURCE")
    return bad, counts

def self_test(root):
    tmp = tempfile.mkdtemp()
    try:
        for d in ("results", "paper"):
            shutil.copytree(os.path.join(root, d), os.path.join(tmp, d))
        shutil.copy(os.path.join(root, "README.md"), tmp)
        os.makedirs(os.path.join(tmp, "code/repro"))
        shutil.copy(os.path.join(root, "code/repro/README.md"), os.path.join(tmp, "code/repro"))
        p = os.path.join(tmp, "results/main-4.37.tsv"); t = open(p, encoding="utf-8").read()
        assert "1.85 GB (1,811,272 KiB)" in t
        open(p, "w", encoding="utf-8").write(t.replace("1.85 GB (1,811,272 KiB)", "1.95 GB (1,811,272 KiB)", 1))
        bad1, _ = check(tmp, quiet=True)
        p = os.path.join(tmp, "README.md"); t = open(p, encoding="utf-8").read()
        target = "| accepted | 3 min 39 s"          # the Summary table's "with the change" row
        assert target in t
        shutil.copy(os.path.join(root, "results/main-4.37.tsv"), os.path.join(tmp, "results/main-4.37.tsv"))
        open(p, "w", encoding="utf-8").write(t.replace(target, "| accepted | 3 min 29 s", 1))
        bad2, _ = check(tmp, quiet=True)
        # a reproducer row that names its run: the control's time 1 min 14 s -> 1 min 24 s
        shutil.copy(os.path.join(root, "README.md"), p)
        t = open(p, encoding="utf-8").read()
        target3 = "| accepted, \"checked 34271 declarations\" | 1 min 14 s"
        assert target3 in t
        open(p, "w", encoding="utf-8").write(t.replace(target3, "| accepted, \"checked 34271 declarations\" | 1 min 24 s", 1))
        bad3, _ = check(tmp, quiet=True)
        print(f"SELF-TEST: table peak 1.85 GB -> 1.95 GB: {bad1} failing claim(s); README '3 min 39 s' -> '3 min 29 s': {bad2} failing claim(s); "
              f"README `l4l-reproA_same` '1 min 14 s' -> '1 min 24 s': {bad3} failing claim(s)")
        return bad1 > 0 and bad2 > 0 and bad3 > 0
    finally:
        shutil.rmtree(tmp)

if __name__ == "__main__":
    root = find_root()
    if "--self-test" in sys.argv:
        ok = self_test(root); print("SELF-TEST", "PASSED (all three changes detected)" if ok else "FAILED"); sys.exit(0 if ok else 1)
    bad, _ = check(root)
    sys.exit(1 if bad else 0)
