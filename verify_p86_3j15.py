
import os
import re
import json
import time
import hashlib
import subprocess
from pathlib import Path

import yaml

root = Path.cwd()

target = "P86_3j15_CoherentAmplitudeConstruction"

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

commit = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
build = root / ".p86-3j15-build"
build.mkdir(exist_ok=True)
env = os.environ.copy()

env["LEAN_PATH"] = (
    str(build)
    + os.pathsep
    + env.get("LEAN_PATH", "")
)

logfile = Path("p86-3j15-lean.log")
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
        if module.startswith(("P85", "P86")):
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

required = {target, "P86_3j14_CoherentCenteringAssembly", "P86_3j13_CoherentNormalization", "P86_3j12_CompleteChainRule", "P86_3j11_FormalChainRule", "P86_3j10_FormalComposition", "P86_3j9_AmplitudeNormalizationBridge", "P86_3j8_FormalNormalization", "P86_3j7_FormalPhysicalTransfer", "P86_3j6_FormalCoherentSolution", "P86_3j5_FormalCoherentCentering", "P86_3j4_QuadraticCoherentComparison", "P86_3j3_ComparisonCentering", "P86_3j2_ComparisonWalkLocality", "P86_3j1_NoncriticalWedgeFoundations", "P86_3i4_Equation8", "P86_3i3b_PhysicalBilateralTaylor", "P86_3i3a_PhysicalWedgeSmooth", "P86_3i3_PhysicalWedgeParity", "P86_3i2_PhysicalCriticalWedge", "P86_3i1_PhysicalWedgeSupport", "P86_3i_LeibnizLeadingSupport", "P86_3h_PhysicalCenteringJets", "P86_3g_PhysicalLeibnizSupport", "P86_3f_PhysicalCoefficientTransfer", "P86_3e_CriticalCoefficientAlgebra", "P86_3d_PhysicalPhaseBridge", "P86_3c_RealWalkTwoTermJets", "P86_3b_PhysicalWedgeJets", "P86_3_OffDiagonalDefectRecurrences", "P86_2_ArbitraryFiniteJacobiLocality", "P86_1_ArbitraryFiniteVarianceJets", "P85_1_GeneralPhysicalJetClosure", "P80_1_TrueEvolutionJets"}

if not required.issubset(visited):
    raise SystemExit(
        "MISSING_REQUIRED_DEPENDENCIES: "
        + str(sorted(required - visited))
    )

for module in order:
    if module == target:
        continue
    path = source(module)
    original = subprocess.check_output(["git", "show", "101f49275b177273836b470338a12628b2a71db2:" + str(path.relative_to(root))])
    if original != path.read_bytes():
        raise SystemExit("BASE_DEPENDENCY_CHANGED: " + module)
log("LOCAL_DEPENDENCY_ORDER:")

for module in order:
    log(module)

compiled_f2 = set()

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

    process = subprocess.Popen(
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

    lines = []
    for line in process.stdout:
        lines.append(line)
        log(line.rstrip("\n"))
    process.wait()
    result = subprocess.CompletedProcess(process.args, process.returncode, "".join(lines))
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

log("P86_3J15_COMPILATION_PASS")

expected = {"Lanzarini.p86_3j15_z_ode","Lanzarini.p86_3j15_z_unique","Lanzarini.p86_3j15_h_ode","Lanzarini.p86_3j15_normalization","Lanzarini.p86_3j15_centering","Lanzarini.p86_3j15_velocity","Lanzarini.p86_3j15_wedge", "Lanzarini.p86_3j15_h_unique", "Lanzarini.p86_3j15_amplitude_step", "Lanzarini.p86_3j15_terminal_step", "Lanzarini.p86_3j15_constructed_wedge"}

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
    "checkpoint": "P86.3j.15 Coherent Amplitude Construction",
    "commit": commit,
    "source_sha256": sha256(source(target)),
    "verifier_sha256": sha256(__file__),
    "original_workflow_sha256": sha256(workflow),
    "generator_sha256": sha256(generator),
    "lean_compilation": True,
    "axiom_audit": True,
    "theorem_count": len(reports),
    "audited_theorems": reports,
    "dependency_source_hashes": source_hashes,
    "compilation_seconds": timings,
    "critical_wedge_derivative_verified": True,
    "critical_wedge_coefficient_verified": True,
    "asymptotic_remainder_verified": True,
    "equation8_verified": True,
    "comparison_walk_locality_verified": True,
    "comparison_centering_verified": True,
    "finite_comparison_asymptotics_verified": True,
    "coherent_algebra_and_truncation_verified": True,
    "finite_moment_boundary_verified": True,
    "terminal_normalized_wedge_verified": True,
    "coefficient_uniqueness_verified": True,
    "finite_normalization_verified": True,
    "signed_squared_walk_transfer_verified": True,
    "formal_reciprocal_mass_verified": True,
    "reciprocal_coefficient_ode_verified": True,
    "linear_coefficient_existence_uniqueness_verified": True,
    "substitution_truncation_transfer_verified": True,
    "formal_chain_rule_verified": True,
    "amplitude_composition_from_ode_verified": True,
    "coherent_normalization_from_amplitude_odes_verified": True,
    "coherent_centering_from_amplitude_odes_verified": True,
    "amplitude_ode_existence_verified": True,
    "amplitude_composition_verified": True,
    "formal_unscaled_wedge_verified": True,
    "formal_quadratic_comparison_verified": False,
    "competing_wedges_verified": False,
    "physical_deficit_limit_verified": False,
    "physical_normalized_limit_verified": False,
    "general_theorem_8_1_verified": False,
    "doi_full_validation": False
}

Path("p86-3j15-audit.json").write_text(
    json.dumps(evidence, indent=2) + "\n",
    encoding="utf8"
)

log("P86_3J15_AXIOM_AUDIT_PASS")
log("P86_3J15_AMPLITUDE_BRIDGE_PASS")
