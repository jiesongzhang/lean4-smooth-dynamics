"""Verify the flag application in a Lean environment with mathlib.

Pass --flags-only to omit the separate Pesin extension and CenterJoint.

The two arguments name checkouts of lean4-ledrappier-young and
lean4-ergodic-theory. Only the files listed in sources.txt are read from
them. All intermediate files are confined to a temporary directory.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
ROOTS = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
JOBS = max(1, int(os.environ.get("JOBS", "3")))
FLAG_MODULES = [
    "TheoremBBridge.Comparison", "TheoremBBridge.Mass", "TheoremBBridge.Uniform",
    "TheoremBBridge.ConditionalBalls", "TheoremBBridge.FactorDimension",
    "TheoremBBridge.FactorComparison", "TheoremB", "CenterEntropy",
    "CenterFromFlag", "TheoremBBridge.BlockProduct", "TheoremBBridge.WordRate",
    "TheoremBBridge.Rectangles", "TheoremBBridge.FastProjection",
    "TheoremBBridge.LocalTrace", "TheoremBBridge.DiagonalDimension",
    "TheoremBBridge.ShiftDimension", "TheoremBRectangles", "CenterRectangles",
    "TheoremBBridge.BowenGeometry", "TheoremBBridge.BowenDimension", "TheoremBBridge.BowenUniform",
    "TheoremBBridge.BowenPlaques",
    "TheoremBBridge.CountingTransfer", "TheoremBBridge.CountingIncidence", "TheoremBBridge.CountingProduct", "TheoremBBridge.CountingDimension",
    "TheoremBBridge.CrossWord",
]


def module_path(name, ext):
    return Path(*name.split(".")).with_suffix(ext)


def verify(ly, et, work, flags_only):
    modules = FLAG_MODULES if flags_only else [*FLAG_MODULES, "CenterJoint"]
    src = work / "src"
    obj = work / "obj"
    src.mkdir()
    obj.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *ROOTS])),
               LEAN_NUM_THREADS=os.environ.get("MODULE_THREADS", "2"))
    external = {}
    for line in (HERE / "sources.txt").read_text().splitlines():
        digest, package, rel = line.split()
        data = {"ly": ly, "et": et}[package].joinpath(rel).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected contents of {package}/{rel}")
        external[Path(rel)] = data

    # Lean locates a package by its first path component. Both source trees
    # contribute modules to these packages, so present a single directory
    # per package, with links to the already built files.
    for package in ["InvariantGraphs", "ErgodicTheory", "SmoothDynamics",
                    "SmoothDynamicsErgodic"]:
        for root in ROOTS:
            for p in (root / package).rglob("*"):
                if p.is_file() and p.suffix in (".olean", ".private", ".server", ".ir"):
                    dest = obj / p.relative_to(root)
                    dest.parent.mkdir(parents=True, exist_ok=True)
                    if not dest.exists():
                        dest.symlink_to(p)
    deps = {}

    def visit(name):
        if name in deps:
            return
        target = module_path(name, ".olean")
        if name not in modules and any((r / target).is_file() for r in ROOTS):
            return
        path = module_path(name, ".lean")
        if name in modules:
            data = (HERE / path).read_bytes()
        elif path in external:
            data = external[path]
        elif name.startswith("SmoothDynamics"):
            data = (REPO / path).read_bytes()
        else:
            raise FileNotFoundError(f"Missing built dependency {name}")
        out = src / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
        imports = re.findall(r"^(?:public )?(?:meta )?import (?:all )?([.\w]+)",
                             data.decode(), re.M)
        deps[name] = set(imports)
        for imported in imports:
            visit(imported)

    for name in modules:
        visit(name)

    def build(name):
        output = obj / module_path(name, ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        if output.is_symlink():
            raise RuntimeError(f"Conflicting object {output}")
        flags = ["-DwarningAsError=true"] if name in modules else []
        subprocess.run(["lean", *flags, "-o", output, module_path(name, ".lean")],
                       env=env, cwd=src, check=True)

    pending = {}
    print(f"Compiling {len(deps)} modules.", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        while deps:
            for name in sorted(deps):
                if name not in pending and deps[name].isdisjoint(deps):
                    pending[name] = pool.submit(build, name)
            if not pending:
                raise RuntimeError(f"Cyclic imports among {sorted(deps)}")
            done, _ = wait(pending.values(), return_when=FIRST_COMPLETED)
            for n in list(pending):
                if pending[n] in done:
                    pending.pop(n).result()
                    del deps[n]
                    print(f"Built {n}", flush=True)

    tests = ["test/Flags.lean"]
    if not flags_only:
        tests.append("test/Axioms.lean")
    for test in tests:
        subprocess.run(["lean", "-DwarningAsError=true", test],
                       env=env, cwd=HERE, check=True)

    def replay(n):
        subprocess.run(["leanchecker", "-v", n], cwd=src, env=env, check=True)

    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        list(pool.map(replay, modules))
    print(f"PASS. Replayed {len(modules)} application modules.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ly", type=Path)
    parser.add_argument("et", type=Path)
    parser.add_argument("--flags-only", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="ly-graphs-") as tmp:
        verify(args.ly.resolve(), args.et.resolve(), Path(tmp), args.flags_only)
