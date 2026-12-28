import Shift
namespace Sine
def J (g : State) := step (step (step g)) + step g - g

lemma plusLevel {k : ℕ} {g f : State} (a : Level k g) (b : Level k f) :
    Level k (g+f) := fun i j => dvd_add (a i j) (b i j)
lemma minusLevel {k : ℕ} {g f : State} (a : Level k g) (b : Level k f) :
    Level k (g-f) := fun i j => dvd_sub (a i j) (b i j)
lemma grow {k : ℕ} {g : State} (h : Level k g) (c : ℤ) :
    Level (k+1) (fun i j => 3*c*E g i j) := by
  intro i j
  change (3:ℤ)^(k+1) ∣ 3*c*E g i j
  rw [pow_succ',mul_assoc]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (h _ _) _)

lemma deltaAdd (b : ℕ) (g f : State) :
    delta b (g+f) = delta b g + delta b f := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [delta,ih,delta,delta]
    funext i j
    simp [W]
    ring
lemma deltaSub (b : ℕ) (g f : State) :
    delta b (g-f) = delta b g - delta b f := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [delta,ih,delta,delta]
    funext i j
    simp [W]
    ring

lemma stepSub (g f : State) : step (g-f) = step g - step f := by
  funext i j
  simp [step]
  ring
lemma errorStep {r : ℕ} {g : State} (h : Filtered r g)
    (b k : ℕ) (hk : 2*k ≤ r+b+2) :
    Level k (delta b (step g) - step (delta b g)) := by
  cases b with
  | zero =>
    intro i j
    simp [delta]
  | succ b =>
    cases k with
    | zero => intro i j; simp
    | succ k =>
      have a := grow (g := delta b g) (k := k) (h b k (by omega)) (b+1)
      intro i j
      rw [Pi.sub_apply,Pi.sub_apply,commute,sub_right_comm,sub_self,zero_sub]
      exact dvd_neg.mpr (a i j)

lemma iterateError {r : ℕ} {g : State} (h : Filtered r g)
    (b k : ℕ) (hk : 2*k ≤ r+b+2) (n : ℕ) :
    Level k (delta b (step^[n] g) - step^[n] (delta b g)) := by
  induction n generalizing g with
  | zero => intro i j; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have kept : Filtered r (step^[n] g) := by
      clear ih
      induction n with
      | zero => exact h
      | succ n t => rw [Function.iterate_succ_apply']; exact keep t
    have e := levelStep (ih h)
    rw [stepSub] at e
    have z := plusLevel (errorStep kept b k hk) e
    rwa [sub_add_sub_cancel] at z

lemma raiseJ
    (base : ∀ f : State, Level 1 (J f - W f))
    {r : ℕ} {g : State} (h : Filtered r g) : Filtered (r+1) (J g) := by
  intro b k hk
  have bound : 2*k ≤ r+b+2 := by omega
  have e := plusLevel (iterateError h b k bound 3) (errorStep h b k bound)
  have t : Level k (J (delta b g)) := by
    cases k with
    | zero => intro i j; simp
    | succ k =>
      have d := h b k (by omega)
      choose f hf using d
      have v : delta b g = (3:ℤ)^k • f := by
        funext i j
        exact hf i j
      have scale (u : State) (a : ℤ) : step (a • u) = a • step u := by
        funext i j
        simp [step]
        ring
      have a : Level (k+1) (J (delta b g) - W (delta b g)) := by
        rw [v]
        intro i j
        have u := base f i j
        rw [pow_succ]
        obtain ⟨m,hm⟩ := u
        refine ⟨m,?_⟩
        simp only [J,scale,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,W] at hm ⊢
        linear_combination (3:ℤ)^k * hm
      have w : Level (k+1) (W (delta b g)) := h (b+1) (k+1) (by omega)
      have q := plusLevel a w
      rwa [sub_add_cancel] at q
  have l := plusLevel e t
  change Level k (delta b (J g))
  convert l using 1
  unfold J
  rw [deltaSub,deltaAdd]
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  abel
end Sine
