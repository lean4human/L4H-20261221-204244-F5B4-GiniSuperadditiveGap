import Mathlib.Analysis.Real.Sqrt

noncomputable def hGini (x : ℝ) : ℝ := 1 - Real.sqrt (1 - x^2)

noncomputable def giniSuperadditivityGap (x y : ℝ) : ℝ :=
  hGini (Real.sqrt (x^2+y^2)) - hGini x - hGini y

def wishpool_target_prop : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x^2 + y^2 ≤ 1 →
    0 ≤ giniSuperadditivityGap x y ∧
      (giniSuperadditivityGap x y = 0 ↔ x*y = 0)
