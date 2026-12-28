import Differ
namespace Sine
abbrev State := ℕ → ℕ → ℤ

def step (g : State) : State := fun i j =>
  g i (j+1) + (i:ℤ)*g (i-1) (j+1) - (j:ℤ)*g (i+1) (j-1)

def W (g : State) : State := fun i j => g i (j+3) - g i j

def E (g : State) : State := fun i j => g (i+1) (j+2)

def delta : ℕ → State → State
  | 0,g => g
  | b+1,g => W (delta b g)

lemma comm (g : State) (i j : ℕ) :
    W (step g) i j = step (W g) i j - 3 * E g i j := by
  cases j <;> simp [W,step,E] <;> ring

lemma commute (g : State) (b i j : ℕ) :
    delta (b+1) (step g) i j =
      step (delta (b+1) g) i j - 3*(b+1:ℤ)*E (delta b g) i j := by
  induction b generalizing i j with
  | zero => simp [delta,comm]
  | succ b ih =>
    rw [delta,W,ih,ih]
    push_cast
    cases j <;> simp [delta,W,E,step] <;> ring

def Filtered (r : ℕ) (g : State) : Prop :=
  ∀ b k : ℕ, 2*k ≤ r+b+1 → ∀ i j, (3:ℤ)^k ∣ delta b g i j

def Level (k : ℕ) (g : State) : Prop := ∀ i j, (3:ℤ)^k ∣ g i j

lemma levelStep {k : ℕ} {g : State} (h : Level k g) : Level k (step g) := by
  intro i j
  exact dvd_sub (dvd_add (h _ _) (dvd_mul_of_dvd_right (h _ _) _))
    (dvd_mul_of_dvd_right (h _ _) _)

lemma keep {r : ℕ} {g : State} (h : Filtered r g) : Filtered r (step g) := by
  intro b k hk i j
  cases b with
  | zero => exact levelStep (g := g) (h 0 k hk) i j
  | succ b =>
    rw [commute]
    apply dvd_sub (levelStep (g := delta (b+1) g) (h (b+1) k hk) i j)
    cases k with
    | zero => simp
    | succ k =>
      rw [pow_succ',mul_assoc]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (h b k (by omega) _ _) _)
end Sine
