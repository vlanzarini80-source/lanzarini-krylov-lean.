from pathlib import Path
import hashlib, sys, difflib, re
p = Path(sys.argv[1]) / "next/P86_3j_FinalPhysicalCentering.lean"
ev = Path(sys.argv[2])
old = p.read_text(encoding="utf-8")
edits = [
    ("  simp [p86_FJ_phase, p86_FJ_Xhat, p86_FJ_scale, p86_FJ, Complex.ofReal_mul]",
     "  simp [p86_FJ_phase, p86_FJ_Xhat, p86_FJ, Complex.ofReal_mul, pathB, edge] <;> ring"),
    ("""    have he := ih (by omega)
    unfold p86_3c_B at he
    rw [he, h j (by omega)]""",
     """    change pathB N b j ^ 2 * edge N b j ^ 2 =
      (∏ a ∈ Finset.range j, p86_3j17_q A B a) * p86_3j17_q A B j
    rw [ih (by omega), h j (by omega)]"""),
    ("((p86_3j15_h A B)^2 * ((p86_3j15_z A)^2)^j) := by rw [map_mul]; ring",
     "((p86_3j15_h A B)^2 * ((p86_3j15_z A)^2)^j) := by simp only [map_mul] <;> ring")
]
def sha(s): return hashlib.sha256(s.encode("utf-8")).hexdigest()
assert sha(old) == "72c3feacdfc66f7468755f9e2db11f58d8b75c62d91881eb4e63b75e8bd6772f"
new = old
for before,after in edits:
    assert new.count(before) == 1
    new = new.replace(before,after)
assert sha(new) == "5e0fab475878c21a17c394325afd01b3bb31dfa3d1ec0ddf3743f595e2e5cb7d"
headers=lambda s:re.findall(r"(?ms)^theorem\s+.*?:= by",s)
assert headers(old)==headers(new) and len(headers(new))==10
p.write_text(new, encoding="utf-8")
(ev / "physical-centering-original.lean").write_text(old, encoding="utf-8")
(ev / "physical-centering-candidate.lean").write_text(new, encoding="utf-8")
(ev / "physical-centering-proof.patch").write_text("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile="original", tofile="candidate")), encoding="utf-8")
print("PHYSICAL_CENTERING_PROOF_PATCH_APPLIED", sha(old), sha(new), "10 unchanged theorem headers")
