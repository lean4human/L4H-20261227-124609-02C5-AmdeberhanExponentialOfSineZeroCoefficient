import Target
import Mathlib

namespace Sine
abbrev P := ℝ → ℝ
def poly : ℕ → ℕ → ℕ → ℤ
  | 0, i, _ => if i = 0 then 1 else 0
  | n+1, i, j =>
      poly n i (j+1) + (i:ℤ)*poly n (i-1) (j+1) - (j:ℤ)*poly n (i+1) (j-1)

noncomputable def basis (i j : ℕ) : P := fun x =>
  Real.sin x ^ i * Real.cos x ^ j * Real.exp (Real.sin x)

lemma basis_smooth (i j : ℕ) : ContDiff ℝ ⊤ (basis i j) := by
  unfold basis
  fun_prop

lemma first (i j : ℕ) :
    deriv (basis i j) = basis i (j+1) +
      (i:ℝ) • basis (i-1) (j+1) - (j:ℝ) • basis (i+1) (j-1) := by
  funext x
  have a := (Real.hasDerivAt_sin x).pow i
  have b := (Real.hasDerivAt_cos x).pow j
  have c := (Real.hasDerivAt_sin x).exp
  have d := ((a.mul b).mul c).deriv
  unfold basis
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  refine d.trans ?_
  simp only [Pi.mul_apply,Pi.pow_apply,pow_succ]
  ring

lemma value (n i j : ℕ) : iteratedDeriv n (basis i j) 0 = (poly n i j : ℝ) := by
  induction n generalizing i j with
  | zero =>
    by_cases h : i = 0
    · subst i
      simp [basis,poly]
    · simp [basis,poly,h]
  | succ n ih =>
    have u : ContDiffAt ℝ n (basis i (j+1)) 0 :=
      ((basis_smooth _ _).of_le (by simp)).contDiffAt
    have v : ContDiffAt ℝ n (basis (i-1) (j+1)) 0 :=
      ((basis_smooth _ _).of_le (by simp)).contDiffAt
    have w : ContDiffAt ℝ n (basis (i+1) (j-1)) 0 :=
      ((basis_smooth _ _).of_le (by simp)).contDiffAt
    rw [iteratedDeriv_succ',first]
    refine (iteratedDeriv_sub (u.add (v.const_smul (i:ℝ)))
      (w.const_smul (j:ℝ))).trans ?_
    have h := iteratedDeriv_add u (v.const_smul (i:ℝ))
    erw [h]
    erw [
      iteratedDeriv_const_smul_field (i:ℝ) (basis (i-1) (j+1)),
      iteratedDeriv_const_smul_field (j:ℝ) (basis (i+1) (j-1))]
    simp only [smul_eq_mul,ih,poly]
    push_cast
    rfl

lemma root (n : ℕ) :
    iteratedDeriv n (fun x : ℝ => Real.exp (Real.sin x)) 0 = (poly n 0 0 : ℝ) := by
  have e : basis 0 0 = fun x => Real.exp (Real.sin x) := by funext x; simp [basis]
  rw [← e,value]
end Sine
