import Raise
namespace Sine
def S (g : State) : State := fun i j => g (i+1) j
def C (g : State) : State := fun i j => g i (j+1)

lemma stepAdd (g f : State) : step (g+f) = step g + step f := by
  funext i j
  simp [step]
  ring

lemma sl (g : State) : S (step g) = step (S g) + C g := by
  funext i j
  cases i <;> simp [S,C,step] <;> ring

lemma cl (g : State) : C (step g) = step (C g) - S g := by
  funext i j
  cases j <;> simp [S,C,step]; ring

lemma left3 (g : State) (i j : ℕ) :
    (J g - W g) (i+1) j = (J (S g) - W (S g)) i j +
      3*(step (step (C g)) i j - step (S g) i j) := by
  change S (step (step (step g))) i j + S (step g) i j - S g i j -
    (S g i (j+3) - S g i j) = _
  simp only [sl,cl,stepSub,stepAdd,J,W,Pi.add_apply,Pi.sub_apply]
  ring

lemma right3 (g : State) (i j : ℕ) :
    (J g - W g) i (j+1) = (J (C g) - W (C g)) i j -
      3*(step (step (S g)) i j + step (C g) i j) := by
  change C (step (step (step g))) i j + C (step g) i j - C g i j -
    (C g i (j+3) - C g i j) = _
  simp only [sl,cl,stepSub,stepAdd,J,W,Pi.add_apply,Pi.sub_apply]
  ring

lemma cube0 (g : State) : Level 1 (J g - W g) := by
  intro i j
  rw [pow_one]
  induction i generalizing g with
  | succ i ih =>
    rw [left3]
    exact dvd_add (ih _) (dvd_mul_right _ _)
  | zero =>
    induction j generalizing g with
    | succ j ih =>
      rw [right3]
      exact dvd_sub (ih _) (dvd_mul_right _ _)
    | zero =>
      refine ⟨-g 1 1,?_⟩
      simp [J,W,step]
      ring
end Sine
