from pathlib import Path
import hashlib, sys, difflib, re
p = Path(sys.argv[1]) / "next/P86_3j_FinalGlobalAssembly.lean"
ev = Path(sys.argv[2])
old = p.read_text(encoding="utf-8")
before = """  · rw [← p86_3b_wedge_iterated N (fun _ => 0) b (init N) i j k 0]
    exact p86_3i2_below_critical N b i j hi (by omega) k (by omega)"""
after = """  · simpa only [W, p86_3i2_wedge, p86_3b_wedge_iterated] using
      (p86_3i2_below_critical N b i j hi (by omega) k (by omega))"""
def sha(s): return hashlib.sha256(s.encode("utf-8")).hexdigest()
assert sha(old) == "44db2ac6dd13bcca8a4b3398ab63cee8c409a5916b14dcdc33abe10610e91ac1"
assert old.count(before) == 1
new = old.replace(before, after)
assert sha(new) == "1fe973f05445993d8c54918bcdcb93ee66697602d3b4b2e4247973e7123016af"
headers = lambda s: re.findall(r"(?ms)^theorem\s+.*?:= by", s)
assert headers(old) == headers(new) and len(headers(new)) == 12
p.write_text(new, encoding="utf-8")
(ev / "global-assembly-original.lean").write_text(old, encoding="utf-8")
(ev / "global-assembly-candidate.lean").write_text(new, encoding="utf-8")
(ev / "global-assembly-proof.patch").write_text("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile="original", tofile="candidate")), encoding="utf-8")
print("GLOBAL_ASSEMBLY_PROOF_PATCH_APPLIED", sha(old), sha(new), "12 unchanged theorem headers")
