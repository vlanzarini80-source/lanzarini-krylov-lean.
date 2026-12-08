from pathlib import Path
import hashlib, sys, difflib
p = Path(sys.argv[1]) / "P86_3j_GlobalClosure_Plucker.lean"
ev = Path(sys.argv[2])
old = p.read_text(encoding="utf-8")
edits = [
    ("(fun l hl => by have : l = 0 := by omega; subst l; exact hx0)",
     "(fun l hl => by\n        have e0 : l = 0 := by omega\n        simpa only [e0] using hx0)"),
    ("have hne : ((k+1 : ℕ) : ℂ) ≠ 0 := by positivity",
     "have hne : ((k+1 : ℕ) : ℂ) ≠ 0 := by\n      exact_mod_cast (show k+1 ≠ 0 by omega)")
]
def sha(s): return hashlib.sha256(s.encode("utf-8")).hexdigest()
assert sha(old) == "bf049dda5562edfeccf98a296b2631d3c4e31c37a2c74d5f08f74234bf8f7e73"
new = old
for before,after in edits:
    assert new.count(before) == 1
    new = new.replace(before,after)
assert sha(new) == "175134f2edc198240973e93dfa6595880b933d00d8adbe140c0aee3b548956fd"
p.write_text(new, encoding="utf-8")
(ev / "plucker-original.lean").write_text(old, encoding="utf-8")
(ev / "plucker-candidate.lean").write_text(new, encoding="utf-8")
(ev / "plucker-proof.patch").write_text("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile="original", tofile="candidate")), encoding="utf-8")
print("PLUCKER_PROOF_PATCH_APPLIED", sha(old), sha(new))
