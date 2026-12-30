"""Check source fidelity, package pins and Lean's axiom reports."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.request import urlopen


REV = "384a0d0e79b08027ae992a3feda8fa75c794806a"
DEFS = "699a9c1dd9ba7e6e7ef842a3ecdd6f53ff4c361effe339d91addbabc17a734d6"
TYPE = "3d0ea10839a532dbac4743d646f683a5f877bbc8357b9826f4961366dd8ee22e"


def definitions(source, names):
    return "".join(re.search(rf"^(?:noncomputable )?def {name} .*?\n  [^\n]+\n",
                             source, re.M).group() for name in names)


def upstream(number):
    url = (f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{REV}"
           f"/FormalConjectures/ErdosProblems/{number}.lean")
    with urlopen(url, timeout=30) as response:
        return response.read().decode()


def check_text(a, b, goal):
    decls = definitions(a, ["coprimeList", "gaps"])
    decls += definitions(b, ["kthPrimorial", "gapSet", "maxGap"])
    for text, expected in [(decls, DEFS), (goal, TYPE)]:
        if hashlib.sha256(text.encode()).hexdigest() != expected:
            raise ValueError("declarations or target differ from the pinned text")


def audit():
    packages = json.loads(Path("lake-manifest.json").read_bytes())["packages"]
    for package in packages:
        path = Path(".lake/packages") / package["name"]
        rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=path, text=True)
        if rev.strip() != package["rev"]:
            raise ValueError(f"wrong revision for {path}")
    names = re.findall(r"^#print axioms (\S+)$", Path("Audit.lean").read_text(), re.M)
    if len(names) != 26 or len(set(names)) != 26:
        raise ValueError("expected 26 different declarations")
    expected = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
    if sys.stdin.read().splitlines() != expected:
        raise ValueError("missing or unexpected axiom output")
    print(f"Verified {len(packages)} package revisions and {len(names)} axiom reports")


if __name__ == "__main__":
    proof = Path("Obstruction.lean").read_bytes().decode()
    checks = Path("Audit.lean").read_bytes().decode()
    if re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b", proof + checks):
        raise ValueError("forbidden Lean token")
    target = checks.split("def PartII : Prop :=\n")[1].split("\n\n")[0] + "\n"
    check_text(proof, proof, target)
    if sys.argv[1:] == ["--upstream"]:
        a, b = upstream(235), upstream(854)
        check_text(a, b, b.split("theorem erdos_854.parts.ii :\n")[1].split(" := by")[0] + "\n")
        print(f"Upstream text matches at {REV}")
    elif sys.argv[1:] == ["--audit"]:
        audit()
    elif len(sys.argv) != 1:
        raise SystemExit("usage: python3 checks/formal.py [--upstream|--audit]")
    print("Five definition texts and part (ii) type match the pinned hashes")
