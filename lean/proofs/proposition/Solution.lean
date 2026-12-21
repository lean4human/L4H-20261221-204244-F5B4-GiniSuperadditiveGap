import Mathlib
import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro x y hx hy hxy
  have hx' : 0 ≤ 1-x^2 := by nlinarith [sq_nonneg y]
  have hy' : 0 ≤ 1-y^2 := by nlinarith [sq_nonneg x]
  have hz' : 0 ≤ 1-x^2-y^2 := by linarith
  let P := Real.sqrt (1-x^2)
  let Q := Real.sqrt (1-y^2)
  let R := Real.sqrt (1-x^2-y^2)
  have P0 : 0 ≤ P := Real.sqrt_nonneg _
  have Q0 : 0 ≤ Q := Real.sqrt_nonneg _
  have R0 : 0 ≤ R := Real.sqrt_nonneg _
  have P2 : P^2 = 1-x^2 := Real.sq_sqrt hx'
  have Q2 : Q^2 = 1-y^2 := Real.sq_sqrt hy'
  have R2 : R^2 = 1-x^2-y^2 := Real.sq_sqrt hz'
  have hprod : (P*Q)^2 = R^2 + (x*y)^2 := by
    rw [mul_pow, P2, Q2, R2]
    ring
  have hPQ0 : 0 ≤ P*Q := mul_nonneg P0 Q0
  have hPQ : R ≤ P*Q := by
    exact (sq_le_sq₀ R0 hPQ0).mp (by linarith only [hprod, sq_nonneg (x*y)])
  have hPQeq : P*Q = R ↔ x*y=0 := by
    constructor
    · intro h
      rw [h] at hprod
      exact sq_eq_zero_iff.mp (by linarith only [hprod])
    · intro h
      rw [h, zero_pow (by decide : 2 ≠ 0), add_zero] at hprod
      exact (sq_eq_sq₀ hPQ0 R0).mp hprod
  have hsum : (P+Q)^2 - (1+R)^2 = 2*(P*Q-R) := by
    nlinarith only [P2, Q2, R2]
  have hle : 1+R ≤ P+Q := by
    exact (sq_le_sq₀ (add_nonneg zero_le_one R0) (add_nonneg P0 Q0)).mp (by linarith only [hsum, hPQ])
  have hsumEq : P+Q=1+R ↔ P*Q=R := by
    constructor
    · intro h
      rw [h, sub_self] at hsum
      linarith only [hsum]
    · intro h
      rw [h, sub_self, mul_zero] at hsum
      exact (sq_eq_sq₀ (add_nonneg P0 Q0) (add_nonneg zero_le_one R0)).mp (by linarith only [hsum])
  have hroot := Real.sq_sqrt (by positivity : 0 ≤ x^2+y^2)
  have hexp : giniSuperadditivityGap x y = P+Q-(1+R) := by
    unfold giniSuperadditivityGap hGini
    rw [hroot]
    change 1-Real.sqrt (1-(x^2+y^2)) - (1-P) - (1-Q) = P+Q-(1+R)
    have e : 1-(x^2+y^2)=1-x^2-y^2 := by ring
    rw [e]
    change 1-R-(1-P)-(1-Q)=P+Q-(1+R)
    ring
  rw [hexp]
  exact ⟨sub_nonneg.mpr hle, (sub_eq_zero.trans hsumEq).trans hPQeq⟩
