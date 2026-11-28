"""Run one pinned project offline with read-only dependencies. Linux, Python 3.11+."""

import argparse
import csv
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parents[1]
PINS = {
    "dedekind": ("4.36.0", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
    "xu": ("4.34.1", "d13f23b723b8a846827a245b89c10fc7d3f11612"),
    "detdlp": ("4.33.1", "0df444a360eaa60ab8c11dca51a86af692955474"),
}
ROOT = "Theorems.Thm_DetDLP_theorem_1_1_from_appendix_d"
PROBES = {
    "dedekind": {
        "DedekindZetaSolution": [
            "DedekindZetaZeroFree.main",
            "DedekindZetaZeroFree.heckeCorollary",
        ]
    },
    "xu": {
        "ArtinPrimitiveRoots.Target": [
            "ArtinPrimitiveRootsConjecture.artin_primitive_roots_infinite"
        ],
        "ArtinPrimitiveRoots.Hecke.Boundary": [
            "ArtinPrimitiveRoots.HeckeBoundary.thm_hecke_zero_free"
        ],
        "ArtinPrimitiveRoots.Reduction": ["ArtinPrimitiveRoots.thm_main"],
    },
    "detdlp": {ROOT: ["DetDLP.theorem_1_1_from_appendix_d"]},
}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args):
    project = args.project
    records = BASE / "records" / project
    rows = [json.loads(s) for s in (records / "sources.jsonl").read_text().splitlines()]
    names = {r["module"] for r in rows}
    if args.module and args.module not in names:
        raise ValueError("select a module from this project's manifest")
    if args.module and args.action not in {"build", "kernel", "visible"}:
        raise ValueError("--module applies to build, kernel and visible")
    if args.imports and (args.action != "build" or not args.module):
        raise ValueError("--imports is for targeted rebuilds only")

    version, pin = PINS[project]
    revision = subprocess.check_output(
        ["git", "-C", args.mathlib, "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != pin:
        raise ValueError(f"expected Mathlib {pin}, got {revision}")
    packages = json.loads((args.mathlib / "lake-manifest.json").read_text())["packages"]
    paths = ["/objects"]
    mounts = []
    libraries = [args.mathlib]
    for package in packages:
        candidates = [
            args.mathlib / ".lake/packages" / package["name"],
            args.mathlib.parent / package["name"],
        ]
        lib = next(
            (d for d in candidates if (d / ".lake/build/lib/lean").is_dir()), None
        )
        if lib is None and package["name"] == "Cli":
            continue  # This package can have no compiled boundary imports.
        if lib is None:
            raise FileNotFoundError(f"missing prebuilt library {package['name']}")
        libraries.append(lib)
    if args.imports:
        paths.append("/prerequisites")
        mounts.extend(["--ro-bind", args.imports, "/prerequisites"])
    for i, lib in enumerate(libraries):
        path = "/cache/" + str(i)
        mounts.extend(["--ro-bind", lib / ".lake/build/lib/lean", path])
        paths.append(path)
    if args.action == "build":
        args.objects.mkdir(parents=True, exist_ok=False)
    if not args.objects.is_dir():
        raise FileNotFoundError(args.objects)
    box = [
        "unshare",
        "-Urn",
        "bwrap",
        "--unshare-pid",
        "--unshare-ipc",
        "--unshare-uts",
        "--die-with-parent",
        "--new-session",
        "--clearenv",
        "--ro-bind",
        "/usr",
        "/usr",
        "--symlink",
        "usr/bin",
        "/bin",
        "--symlink",
        "usr/lib",
        "/lib",
        "--symlink",
        "usr/lib64",
        "/lib64",
        "--dev",
        "/dev",
        "--proc",
        "/proc",
        "--tmpfs",
        "/tmp",
        "--setenv",
        "HOME",
        "/tmp",
        "--setenv",
        "PATH",
        "/tc/bin:/usr/bin",
        "--setenv",
        "LEAN_NUM_THREADS",
        "1",
        "--setenv",
        "OMP_NUM_THREADS",
        "1",
        "--setenv",
        "LEAN_PATH",
        ":".join(paths),
        "--ro-bind",
        args.toolchain,
        "/tc",
        "--ro-bind",
        args.objects,
        "/objects",
        "--chdir",
        "/tmp",
        *mounts,
    ]

    def execute(command, extra=(), stdin=None):
        result = subprocess.run(
            [*box, *extra, *command],
            input=stdin,
            capture_output=True,
            text=True,
            check=False,
        )
        if result.returncode:
            raise RuntimeError(
                f"{command}: exit {result.returncode}\n{result.stdout}{result.stderr}"
            )
        return result.stdout + result.stderr

    actual = execute(["/tc/bin/lean", "--version"])
    if f"version {version}," not in actual:
        raise ValueError(f"expected Lean {version}, got {actual}")
    lean = ["/tc/bin/lean", "-j1"]
    if project != "dedekind":
        lean.append("--trust=0" if project == "xu" else "--trust=1")
    selected = [r for r in rows if args.module is None or r["module"] == args.module]
    if args.action == "build":
        if args.sources is None:
            raise ValueError("build needs --sources")
        for row in selected:
            source = (args.sources / row["file"]).resolve(strict=True)
            if digest(source) != row["sha256"]:
                raise ValueError(f"digest mismatch: {row['file']}")
            relative = Path(row["file"]).relative_to(row["root"])
            opts = [f"-D{k}={json.dumps(v)}" for k, v in row["opts"].items()]
            stem = relative.stem
            with tempfile.TemporaryDirectory(dir=args.objects.parent) as scratch:
                temp = Path(scratch)
                binds = [
                    "--ro-bind",
                    source,
                    "/src/" + str(relative),
                    "--bind",
                    temp,
                    "/new",
                    "--chdir",
                    "/src",
                ]
                execute(
                    [
                        *lean,
                        *opts,
                        "--root=/src",
                        "-o",
                        "/new/" + stem + ".olean",
                        str(relative),
                    ],
                    binds,
                )
                if not (temp / (stem + ".olean")).is_file():
                    raise ValueError(f"missing output: {stem}")
                target = args.objects / relative.parent
                target.mkdir(parents=True, exist_ok=True)
                for obj in temp.iterdir():
                    if (
                        obj.is_symlink()
                        or not obj.is_file()
                        or not obj.name.startswith(stem + ".")
                    ):
                        raise ValueError(f"unexpected output: {obj.name}")
                    obj.rename(target / obj.name)
            print("built", row["module"], flush=True)
    elif args.action == "kernel":
        if args.module is None:
            if project == "xu":
                selected = [r for r in rows if r["pkg"] == "ArtinPrimitiveRoots"]
            if project == "detdlp":
                selected = [r for r in rows if r["module"] == ROOT]
        for row in selected:
            # Stock prefix matching could reach children. Give these exact
            # object parts a disjoint basename in the private namespace.
            original = args.objects / row["module"].replace(".", "/")
            binds = ["--setenv", "LEAN_PATH", "/one:" + ":".join(paths)]
            for suffix in [".olean", ".olean.server", ".olean.private"]:
                part = Path(str(original) + suffix)
                if suffix == ".olean" or part.is_file():
                    binds.extend(["--ro-bind", part, "/one/SelectedReplay" + suffix])
            output = execute(["/tc/bin/leanchecker", "-v", "SelectedReplay"], binds)
            if re.findall(r"^replaying (.*)$", output, re.MULTILINE) != [
                "SelectedReplay"
            ]:
                raise ValueError(f"unexpected replay target: {output}")
            print("accepted", row["module"], flush=True)
    elif args.action == "visible":
        if project != "dedekind" or not args.module:
            raise ValueError("visible needs a named Dedekind module")
        print(
            execute(
                [*lean, "--run", "/probe.lean", args.module],
                ["--ro-bind", BASE / "tools/VisibleReplay.lean", "/probe.lean"],
            ),
            end="",
        )
    else:
        for module, declarations in PROBES[project].items():
            commands = "\n".join("#print axioms " + d for d in declarations)
            output = execute([*lean, "--stdin"], stdin=f"import {module}\n{commands}\n")
            for name in declarations:
                hit = re.search(
                    "'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]+)\]",
                    output,
                )
                if not hit or set(map(str.strip, hit[1].split(","))) != STANDARD:
                    raise ValueError(f"unexpected axioms for {name}: {output}")
            print(output, end="")
        if project == "detdlp":
            if args.sources is None:
                raise ValueError(
                    "inspect needs --sources for the published-type fixtures"
                )
            with (records / "comparisons.tsv").open() as f:
                for row in csv.DictReader(f, delimiter="\t"):
                    stem = row["module"].removeprefix("Audit.Compare_")
                    fixture = args.sources / "Compare" / (stem + ".lean")
                    output = execute(
                        [*lean, "/probe.lean"], ["--ro-bind", fixture, "/probe.lean"]
                    )
                    expected = (
                        "conversion"
                        if "kernel conversion" in row["match"]
                        else "expression"
                    )
                    if "MATCH " + expected not in output:
                        raise ValueError(f"unexpected comparison for {stem}: {output}")
                    print(stem, "MATCH", expected)
        else:
            helper = "CompareDedekind" if project == "dedekind" else "CompareXu"
            arg = [] if project == "dedekind" else ["ArtinPrimitiveRoots.Target"]
            print(
                execute(
                    [*lean, "--run", "/probe.lean", *arg],
                    ["--ro-bind", BASE / "tools" / (helper + ".lean"), "/probe.lean"],
                ),
                end="",
            )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", choices=PINS)
    parser.add_argument("action", choices=["build", "kernel", "inspect", "visible"])
    for flag in ["sources", "objects", "toolchain", "mathlib", "imports"]:
        parser.add_argument(
            "--" + flag,
            type=lambda p: Path(p).resolve(),
            required=flag in {"objects", "toolchain", "mathlib"},
        )
    parser.add_argument("--module", help="exact manifest name for a single-module run")
    run(parser.parse_args())
