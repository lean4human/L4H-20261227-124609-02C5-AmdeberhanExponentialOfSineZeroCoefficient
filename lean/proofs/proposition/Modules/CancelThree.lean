import Mathlib
namespace Sine

lemma cancelPower (t n : ℕ) (nd : ¬ 3 ∣ n)
    (h : (3:ℤ)^(t+3) ∣ (0:ℤ) - (3^t*n : ℕ) • (-153146435763437568 : ℤ)) : False := by
  rw [zero_sub,dvd_neg,nsmul_eq_mul] at h
  push_cast at h
  rw [pow_add,mul_assoc] at h
  have z := (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^t ≠ 0)).mp h
  rw [show (3:ℤ)^3 = 9*3 by decide,
    show (-153146435763437568:ℤ) = 9 * (-17016270640381952) by decide,
    mul_left_comm] at z
  have d := (mul_dvd_mul_iff_left (by decide : (9:ℤ) ≠ 0)).mp z
  have p : Prime (3:ℤ) := by norm_num
  have w := (p.dvd_or_dvd d).resolve_right (by decide)
  exact nd (by exact_mod_cast w)
end Sine
