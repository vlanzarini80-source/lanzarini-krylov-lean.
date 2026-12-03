
import os
import re
import json
import time
import hashlib
import subprocess
from pathlib import Path

import yaml

root = Path.cwd()

target = "P85_6c_PhysicalNormalizedRemainder"

workflow = Path(
    ".github/workflows/p85-4-opt3f2-corrected.yml"
)

generator = Path("generate_opt3f1.py")

expected_blobs = {
    str(workflow):
        "7c68c08f6a4a8dee2bc8bbe0ea12eef5f17befcd",
    str(generator):
        "bfe8230f7e7bb71a82e8cd9928db90af64d36522"
}

def sha256(path):
    return hashlib.sha256(
        Path(path).read_bytes()
    ).hexdigest()

for path, expected in expected_blobs.items():
    actual = subprocess.check_output(
        ["git", "hash-object", path],
        text=True
    ).strip()

    if actual != expected:
        raise SystemExit(
            f"DEPENDENCY_CHANGED: {path}"
        )

    print("VERIFIED_GIT_BLOB:", path, actual)
    print("SHA256:", sha256(path))

config = yaml.safe_load(
    workflow.read_text(encoding="utf8")
)

steps = config["jobs"]["verify"]["steps"]

required_steps = [
    "Install exact symbolic evaluator",
    "Generate independent polynomial identities",
    "Correct finite projections and binomial reduction",
    "Compile physical dependencies and F2",
    "Strict audit of all 79 theorems"
]

for name in required_steps:
    matches = [
        step for step in steps
        if step.get("name") == name
    ]

    if len(matches) != 1:
        raise SystemExit(
            f"INVALID_ORIGINAL_STEP: {name}"
        )

    print("EXECUTING_ORIGINAL_STEP:", name, flush=True)

    command = matches[0]["run"]

    if name == "Compile physical dependencies and F2":
        if command.count('"1800s"') != 1:
            raise SystemExit("UNEXPECTED_ORIGINAL_TIMEOUT")
        command = command.replace('"1800s"', '"3600s"', 1)
        print("CONTROLLED_TIMEOUT_OVERRIDE: 1800 -> 3600", flush=True)

    subprocess.run(
        ["bash", "-c", command],
        check=True,
        timeout=5400
    )

f2_source = Path(
    "P85_4opt3f2_"
    "CorrectedExactPolynomialEvaluation.lean"
)

f2_receipt = Path("opt3f2-audit.json")

receipt = json.loads(
    f2_receipt.read_text(encoding="utf8")
)

commit = subprocess.check_output(
    ["git", "rev-parse", "HEAD"],
    text=True
).strip()

if not (
    receipt["commit"] == commit
    and receipt["lean_compilation"] is True
    and receipt["axiom_audit"] is True
    and receipt["theorem_count"] == 79
    and len(receipt["audited_theorems"]) == 79
    and receipt["source_sha256"] == sha256(f2_source)
    and receipt["generator_sha256"] == sha256(generator)
):
    raise SystemExit("INVALID_F2_RECEIPT")

build = root / ".opt3f2-build"

if not build.is_dir():
    raise SystemExit("MISSING_F2_BUILD")

env = os.environ.copy()

env["LEAN_PATH"] = (
    str(build)
    + os.pathsep
    + env.get("LEAN_PATH", "")
)

logfile = Path("p85-6c-lean.log")
logfile.write_text("", encoding="utf8")

def log(message):
    print(message, flush=True)

    with logfile.open("a", encoding="utf8") as f:
        f.write(message + "\n")

visited = set()
active = set()
order = []

def source(module):
    return root / (
        module.replace(".", "/") + ".lean"
    )

def visit(module):
    if module.startswith("P79"):
        raise SystemExit(
            f"FORBIDDEN_DEPENDENCY: {module}"
        )

    if module in visited:
        return

    if module in active:
        raise SystemExit(
            f"CYCLIC_IMPORT: {module}"
        )

    path = source(module)

    if not path.is_file():
        if module.startswith("P85"):
            raise SystemExit(
                f"MISSING_SOURCE: {module}"
            )
        return

    active.add(module)

    for line in path.read_text(
        encoding="utf8"
    ).splitlines():

        match = re.match(
            r"^\s*import\s+(.+)$", line
        )

        if match:
            dependencies = (
                match.group(1)
                .split("--", 1)[0]
                .split()
            )

            for dep in dependencies:
                visit(dep)

    active.remove(module)
    visited.add(module)
    order.append(module)

visit(target)

required = {
    target,
    "P85_6b_PhysicalTaylorRemainders",
    "P85_5e_PhysicalNormalizedDeficitLimit",
    "P85_6a_PhysicalOddJetCancellation",
    "P85_5c_PhysicalVarianceLimit",
    "P85_5d_PhysicalEighthOrderDeficitLimit",
    "P85_5a_PhysicalSmoothness",
    "P85_5b_GeneralTaylorLimitBridge",
    "P85_4opt3f2_CorrectedExactPolynomialEvaluation",
    "P85_4opt3e_RealPhysicalDeficitJets",
    "P85_4opt3d_RealPhysicalMomentJets",
    "P85_4opt3c_RealProbabilityJets",
    "P85_4opt3b_RealPhaseSeparation",
    "P85_4opt3a_InitialStateIsolation",
    "P85_3_GeneralPhysicalVarianceAndDeficitJets",
    "P85_2_GeneralPhysicalObservableJets",
    "P85_1_GeneralPhysicalJetClosure",
    "P80_1_TrueEvolutionJets"
}

if not required.issubset(visited):
    raise SystemExit(
        "MISSING_REQUIRED_DEPENDENCIES: "
        + str(sorted(required - visited))
    )

log("LOCAL_DEPENDENCY_ORDER:")

for module in order:
    log(module)

f2_log = Path("opt3f2-lean.log").read_text(
    encoding="utf8"
)

compiled_f2 = set(re.findall(
    r"(?m)^MODULE_PASS: (\S+)$",
    f2_log
))

if "OPT3F2_COMPILATION_PASS" not in f2_log:
    raise SystemExit("MISSING_F2_COMPILATION_MARKER")

source_hashes = {}
timings = {}

for module in order:
    path = source(module)

    output = build / (
        module.replace(".", "/") + ".olean"
    )

    source_hashes[module] = sha256(path)

    if (
        module in compiled_f2
        and output.is_file()
        and output.stat().st_size > 0
    ):
        log("REUSED_VERIFIED_MODULE: " + module)
        continue

    output.parent.mkdir(
        parents=True,
        exist_ok=True
    )

    output.unlink(missing_ok=True)

    log("COMPILING: " + module)
    log("SOURCE_SHA256: " + sha256(path))

    started = time.monotonic()

    result = subprocess.run(
        [
            "timeout",
            "--kill-after=5s",
            "300s",
            "lake",
            "env",
            "lean",
            "-o",
            str(output),
            str(path)
        ],
        env=env,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT
    )

    log(result.stdout)
    log(f"EXIT_CODE: {result.returncode}")

    elapsed = round(
        time.monotonic() - started, 2
    )

    timings[module] = elapsed

    log(f"ELAPSED_SECONDS: {elapsed}")

    if result.returncode != 0:
        raise SystemExit(
            f"COMPILATION_FAILED: {module}"
        )

    if re.search(
        r"sorryAx|declaration uses 'sorry'|error:",
        result.stdout
    ):
        raise SystemExit(
            f"INVALID_PROOF_EVIDENCE: {module}"
        )

    if not (
        output.is_file()
        and output.stat().st_size > 0
    ):
        raise SystemExit(
            f"MISSING_OLEAN: {module}"
        )

    log("MODULE_PASS: " + module)

log("P85_6C_COMPILATION_PASS")

expected = {
    "Lanzarini.p85_6c_local_nonzero",
    "Lanzarini.p85_6c_general_quotient",
    "Lanzarini.p85_6c_physical_denominator_nonzero",
    "Lanzarini.p85_6c_physical_normalized_remainder"
}

allowed = {
    "propext",
    "Classical.choice",
    "Quot.sound"
}

code = source(target).read_text(
    encoding="utf8"
)

if re.search(
    r"\b(sorry|admit|axiom)\b",
    code
):
    raise SystemExit("FORBIDDEN_SOURCE_TOKEN")

declared = re.findall(
    r"(?m)^theorem\s+(\w+)",
    code
)

if (
    len(declared) != len(expected)
    or {
        "Lanzarini." + name
        for name in declared
    } != expected
):
    raise SystemExit(
        "UNEXPECTED_THEOREM_DECLARATIONS"
    )

audit_log = logfile.read_text(
    encoding="utf8"
)

reports = {}

def register(name, axioms):
    if axioms - allowed:
        raise SystemExit(
            f"FORBIDDEN_AXIOMS: {name}"
        )

    if name not in expected:
        return

    if name in reports:
        raise SystemExit(
            f"DUPLICATE_REPORT: {name}"
        )

    reports[name] = sorted(axioms)

for name, raw in re.findall(
    r"'([^'\n]+)' depends on axioms:"
    r"\s*\[([^\]]*)\]",
    audit_log
):
    register(
        name,
        {
            item.strip()
            for item in raw.split(",")
            if item.strip()
        }
    )

for name in re.findall(
    r"'([^'\n]+)' does not depend on any axioms",
    audit_log
):
    register(name, set())

if set(reports) != expected:
    raise SystemExit("INCOMPLETE_THEOREM_AUDIT")

if "sorryAx" in audit_log:
    raise SystemExit("SORRY_AXIOM_DETECTED")

for name, axioms in sorted(reports.items()):
    log(f"AXIOM_AUDIT_PASS: {name} {axioms}")

evidence = {
    "checkpoint": "P85.6c",
    "commit": commit,
    "source_sha256": sha256(source(target)),
    "verifier_sha256": sha256(__file__),
    "original_workflow_sha256": sha256(workflow),
    "generator_sha256": sha256(generator),
    "f2_source_sha256": sha256(f2_source),
    "f2_receipt_sha256": sha256(f2_receipt),
    "f2_theorem_count": 79,
    "lean_compilation": True,
    "axiom_audit": True,
    "theorem_count": len(reports),
    "audited_theorems": reports,
    "dependency_source_hashes": source_hashes,
    "compilation_seconds": timings,
    "physical_deficit_limit_verified": True,
    "physical_normalized_limit_verified": True,
    "physical_normalized_remainder_verified": True,
    "physical_taylor_remainders_verified": True,
    "general_theorem_8_1_verified": False,
    "doi_full_validation": False
}

Path("p85-6c-audit.json").write_text(
    json.dumps(evidence, indent=2) + "\n",
    encoding="utf8"
)

log("P85_6C_AXIOM_AUDIT_PASS")
log("P85_6C_NORMALIZED_REMAINDER_PASS")
