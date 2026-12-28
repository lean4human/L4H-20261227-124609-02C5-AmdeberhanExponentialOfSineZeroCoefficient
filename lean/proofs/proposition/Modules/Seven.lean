import ModThree
namespace Sine
def J7 (g : State) : State := step^[7] g + step g - fun i j => g i (j+7)

lemma left7 (g : State) (i j : ℕ) :
    J7 g (i+1) (j) = J7 (S g) i j + 7 * (
      1 * step (step (step (step (step (step (C g)))))) i j +
      -3 * step (step (step (step (step (S g))))) i j +
      -5 * step (step (step (step (C g)))) i j +
      5 * step (step (step (S g))) i j +
      3 * step (step (C g)) i j +
      -1 * step (S g) i j) := by
  change S (step (step (step (step (step (step (step (g)))))))) i j + S (step g) i j - S g i (j+7) = _
  simp only [J7,Function.iterate_succ_apply',Function.iterate_zero_apply,sl,cl,
    stepSub,stepAdd,Pi.add_apply,Pi.sub_apply]
  ring

lemma right7 (g : State) (i j : ℕ) :
    J7 g (i) (j+1) = J7 (C g) i j + 7 * (
      -1 * step (step (step (step (step (step (S g)))))) i j +
      -3 * step (step (step (step (step (C g))))) i j +
      5 * step (step (step (step (S g)))) i j +
      5 * step (step (step (C g))) i j +
      -3 * step (step (S g)) i j +
      -1 * step (C g) i j) := by
  change C (step (step (step (step (step (step (step (g)))))))) i j + C (step g) i j - C g i (j+7) = _
  simp only [J7,Function.iterate_succ_apply',Function.iterate_zero_apply,sl,cl,
    stepSub,stepAdd,Pi.add_apply,Pi.sub_apply]
  ring

lemma seven (g : State) (i j : ℕ) : (7:ℤ) ∣ J7 g i j := by
  induction i generalizing g with
  | succ i ih =>
    rw [left7]
    exact dvd_add (ih _) (dvd_mul_right _ _)
  | zero =>
    induction j generalizing g with
    | succ j ih =>
      rw [right7]
      exact dvd_add (ih _) (dvd_mul_right _ _)
    | zero =>
      refine ⟨-3*g 1 5 - 5*g 0 5 + 15*g 2 3 + 35*g 1 3 - 15*g 3 1 +
        13*g 0 3 - 30*g 2 1 - 9*g 1 1,?_⟩
      simp [J7,Function.iterate_succ_apply',step]
      ring
end Sine
