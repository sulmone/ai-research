"""Recompute coverage and axiom counts from the published experimental records."""

import csv
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[1] / "records"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(test, reason):
    if not test:
        raise ValueError(reason)


def table(folder, file):
    with (RECORDS / folder / file).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def plan(folder):
    rows = [
        json.loads(s)
        for s in (RECORDS / folder / "sources.jsonl").read_text().splitlines()
    ]
    for r in rows:
        check(re.fullmatch("[0-9a-f]{64}", r["sha256"]), r["file"])
    mapping = {r["module"]: r for r in rows}
    check(len(rows) == len(mapping), f"duplicate {folder} source")
    return mapping


def axiom_print(folder, filename):
    text = (RECORDS / folder / filename).read_text()
    return [
        (name, set(map(str.strip, ax.split(","))))
        for name, ax in re.findall(
            r"^'([^']+)' depends on axioms:\s*\[([^\]]+)\]", text, re.MULTILINE
        )
    ]


def dedekind():
    modules = set(plan("dedekind"))
    rows = table("dedekind", "timings.tsv")

    def passed(phase):
        return {r["module"] for r in rows if r["phase"] == phase and r["exit"] == "0"}

    first = passed("check")
    check(
        len(modules) == 5510 and passed("build") == modules, "Dedekind build coverage"
    )
    check(len(first) == 5507 and first <= modules, "Dedekind first stock coverage")
    exceptions = modules - first
    visible = (RECORDS / "dedekind/visible-replay.log").read_text()
    reports = re.findall(
        r"^accepted module-visible replay (\S+) \((\d+) constants",
        visible,
        re.MULTILINE,
    )
    check(
        {m for m, n in reports} == exceptions <= passed("module-replay"),
        "visible replay coverage",
    )
    check(sum(int(n) for m, n in reports) == 187, "visible declarations")
    second = table("dedekind", "second-machine.tsv")
    check(
        len(second) == len(exceptions) and {r["module"] for r in second} == exceptions,
        "second-machine targets",
    )
    frobenius = "ClassFieldTheory.LubinTate.Padic.CompletedChangedStandardFrobenius"
    for r in second:
        check(r["cap_GiB"] == "120", "Dedekind second-machine cap")
        if r["module"] == frobenius:
            check(r["result"] == "OOM" and r["wall_s"] == "647", "Frobenius outcome")
        else:
            check(r["result"] == "PASS", "Dedekind second-machine stock result")
    stock = first | {r["module"] for r in second if r["result"] == "PASS"}
    endpoint = axiom_print("dedekind", "endpoints.log")
    check(
        [ax for name, ax in endpoint]
        == [STANDARD] * 4 + [STANDARD | {"sorryAx"}] * 2 + [STANDARD],
        "Dedekind endpoint/reference axiom sets",
    )
    counts = (RECORDS / "dedekind/endpoints.log").read_text().splitlines()
    matches = [s for s in counts if s.startswith("MATCH ")]
    repeated = (RECORDS / "dedekind/release-comparison.log").read_text().splitlines()
    check(
        len(matches) == 11
        and matches == [s for s in repeated if s.startswith("MATCH ")],
        "Dedekind statement comparison",
    )
    check(
        {(r["module"], r["exit"]) for r in rows if r["phase"] == "control"}
        == {("Positive", "0"), ("PlantedFalse", "1"), ("Counterproof", "0")},
        "Dedekind controls",
    )
    print(
        f"Dedekind: {len(modules)} built; {len(first)} first stock passes; {len(stock)} distinct stock passes across both machines."
    )


def xu():
    modules = plan("xu")
    rows = table("xu", "compile.tsv")
    check(
        len(rows) == len(modules) == 3214
        and {r["module"] for r in rows} == set(modules),
        "Xu build coverage",
    )
    for r in rows:
        check(
            r["result"] == "PASS"
            and not r["blockers"]
            and r["package"] == modules[r["module"]]["pkg"],
            r["module"],
        )
    eligible = {m for m, row in modules.items() if row["pkg"] == "ArtinPrimitiveRoots"}
    check(len(eligible) == 1684, "Xu stock scope")
    kernel = table("xu", "kernel.tsv")
    check(
        len(kernel) == len(eligible) and {r["module"] for r in kernel} == eligible,
        "Xu stock targets",
    )
    passed = sum(r["result"] == "PASS" for r in kernel)
    check(passed == len(eligible), "Xu stock results")
    summary = json.loads((RECORDS / "xu/kernel-snapshot.json").read_text())
    check(
        summary["source"] == "second-machine final ledger"
        and summary["per_module_ledger_available"] is True
        and summary["reported_passed"] == passed
        and summary["reported_attempted"] == len(kernel)
        and summary["eligible"] == len(eligible),
        "Xu stock summary",
    )
    controls = table("xu", "controls.tsv")
    check(
        len(controls) == 10 and all(r["result"] == "PASS" for r in controls),
        "Xu controls",
    )
    check(
        {r["test"] for r in controls if r["rc"] != "0"}
        == {"compare-changed-set", "reject-false-real"},
        "Xu rejections",
    )
    check(
        [ax for n, ax in axiom_print("xu", "endpoints.log")]
        == [STANDARD] * 3 + [STANDARD | {"sorryAx"}],
        "Xu axioms",
    )
    print(
        f"Xu: {len(rows)} built; {passed} of {len(eligible)} Xu modules passed stock replay on the second machine."
    )


def detdlp():
    modules = set(plan("detdlp"))
    theorem = {m for m in modules if m.startswith("Theorems.")}
    comparisons = table("detdlp", "comparisons.tsv")
    phases = table("detdlp", "timings.tsv")
    fixtures = {r["module"] for r in comparisons}
    root = "Theorems.Thm_DetDLP_theorem_1_1_from_appendix_d"
    check(
        len(theorem) == 362 and len(modules - theorem) == 424, "DetDLP reconstruction"
    )
    check(len(phases) == 817 and all(r["exit"] == "0" for r in phases), "DetDLP exits")
    check(
        {r["module"] for r in phases if r["stage"] == "compile"} == modules | fixtures,
        "DetDLP build coverage",
    )
    check(
        [r["module"] for r in phases if r["stage"] == "kernel"] == [root],
        "DetDLP separate stock scope",
    )
    ax = table("detdlp", "axioms.tsv")
    check({r["module"] for r in ax} == theorem, "DetDLP theorem logs")
    for r in ax:
        axioms = set(filter(None, r["axioms"].split(", ")))
        check(axioms <= STANDARD, r["declaration"])
        if r["declaration"] == "DetDLP.theorem_1_1_from_appendix_d":
            check(axioms == STANDARD, "DetDLP root axioms")
    replay = (RECORDS / "detdlp/release-comparisons.log").read_text()
    fresh = dict(
        re.findall(r"^(\S+) MATCH (expression|conversion)$", replay, re.MULTILINE)
    )
    for r in comparisons:
        wanted = "conversion" if "by kernel conversion" in r["match"] else "expression"
        check(
            fresh.get(r["module"].removeprefix("Audit.Compare_")) == wanted, r["module"]
        )
    check(
        Counter(fresh.values()) == {"expression": 23, "conversion": 7},
        "DetDLP fixture counts",
    )
    check(
        fresh[root.removeprefix("Theorems.Thm_")] == "conversion",
        "DetDLP published root type",
    )
    bodies = defaultdict(set)
    for r in table("detdlp", "body-fingerprints.tsv"):
        bodies[(r["declaration"], r["type_hash"])].add(r["body_hash"])
    check(
        len([k for k, v in bodies.items() if len(v) > 1]) == 5,
        "canonical computational definitions",
    )
    print(
        "DetDLP: 786 project modules and 30 fixtures compiled; named root replay passed; 23 expression matches and 7 conversions."
    )


def bridge():
    rows = table("bridge", "kernel.tsv")
    names = {r["module"] for r in rows}
    check(
        len(rows) == len(names) == 270 and all(r["result"] == "ACCEPTED" for r in rows),
        "bridge kernel coverage",
    )

    def objects(label):
        f = RECORDS / f"bridge/objects-{label}.sha256"
        return {
            p.removeprefix("./").removesuffix(".olean").replace("/", "."): h
            for h, p in (s.split("  ") for s in f.read_text().splitlines())
        }

    a, b = objects("first"), objects("second")
    check(
        a.keys() == b.keys() == names and sum(a[m] == b[m] for m in names) == 267,
        "bridge object comparison",
    )
    ax = axiom_print("bridge", "axioms.log")
    env = axiom_print("bridge", "environment.log")
    check(
        len(ax) == len(dict(ax)) == 120 and dict(ax) == dict(env),
        "bridge axiom agreement",
    )
    check(
        sum(s == STANDARD for n, s in ax) == 113 and all(s <= STANDARD for n, s in ax),
        "bridge axiom sets",
    )
    for row in table("bridge", "comparison.tsv"):
        if row["input"] == "source tree":
            source = (RECORDS / "bridge/sources.sha256").read_bytes()
            check(
                hashlib.sha256(source).hexdigest()
                == row["second_list_sha256"]
                == row["first_list_sha256"],
                "bridge source manifest digest",
            )
    print(
        "Bridge: 270 named stock passes; 120 matching axiom records (113 full sets and 7 proper subsets)."
    )


if __name__ == "__main__":
    dedekind()
    xu()
    detdlp()
    bridge()
