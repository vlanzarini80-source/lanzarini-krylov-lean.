from pathlib import Path
import hashlib, sys, difflib
p = Path(sys.argv[1]) / "P86_3j17_CoherentWalkBridge.lean"
ev = Path(sys.argv[2])
old = p.read_text(encoding="utf-8")
before = """  simp only [(derivative ℝ).leibniz, PowerSeries.derivative_C, smul_eq_mul, mul_zero, add_zero]
  linear_combination C ((i.factorial:ℝ)⁻¹) * C ((j.factorial:ℝ)⁻¹) * p86_3j15_constructed_wedge A B i j"""
after = """  have scale (c : ℝ) (f : PowerSeries ℝ) :
      derivative ℝ (C c * f) = C c * derivative ℝ f := by
    rw [(derivative ℝ).leibniz, PowerSeries.derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero]
  simp only [scale]
  linear_combination C ((i.factorial:ℝ)⁻¹) * C ((j.factorial:ℝ)⁻¹) * p86_3j15_constructed_wedge A B i j"""
def sha(s): return hashlib.sha256(s.encode("utf-8")).hexdigest()
assert sha(old) == "3f661772b1024d02738f4a05e737b001659c956910fc78688fda66e005c9a1b3"
assert old.count(before) == 1
new = old.replace(before, after)
assert sha(new) == "16ef13ba5cea5d9836c67ff61a582f9dd7266e7433d815ea15f42235121aea87"
# Only the proof body changes. All original declaration headers are identical.
p.write_text(new, encoding="utf-8")
(ev / "j17-original.lean").write_text(old, encoding="utf-8")
(ev / "j17-candidate.lean").write_text(new, encoding="utf-8")
(ev / "j17-proof.patch").write_text("".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile="original", tofile="candidate")), encoding="utf-8")
print("J17_PROOF_PATCH_APPLIED", sha(old), sha(new))
