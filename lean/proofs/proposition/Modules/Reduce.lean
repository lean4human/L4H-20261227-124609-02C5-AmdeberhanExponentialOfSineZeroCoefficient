import Seven
namespace Sine
lemma polyStep (n : ℕ) : poly (n+1) = step (poly n) := by
  funext i j
  rw [poly]
  rfl

lemma polyShift (n k : ℕ) : poly (n+k) = step^[k] (poly n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,polyStep,ih,Function.iterate_succ_apply']

lemma forward {p u : ℕ} (base : ∀ i j, (p:ℤ) ∣ poly u i j + poly 1 i j - poly 0 i j)
    (n i j : ℕ) : (p:ℤ) ∣ poly (n+u) i j + poly (n+1) i j - poly n i j := by
  induction n generalizing i j with
  | zero => simpa using base i j
  | succ n ih =>
    have a := ih i (j+1)
    have b := dvd_mul_of_dvd_right (ih (i-1) (j+1)) (i:ℤ)
    have c := dvd_mul_of_dvd_right (ih (i+1) (j-1)) (j:ℤ)
    rw [Nat.succ_add,polyStep (n+u),polyStep (n+1)]
    have eqn (t : ℕ) : poly (t+1) i j = step (poly t) i j := by rw [polyStep]
    rw [eqn n]
    unfold step
    convert dvd_sub (dvd_add a b) c using 1
    ring

lemma modThree (n : ℕ) :
    (3:ℤ) ∣ poly (n+3) 0 0 + poly (n+1) 0 0 - poly n 0 0 := by
  apply forward
  intro i j
  have h := cube0 (poly 0) i j
  change (3:ℤ)^1 ∣ (J (poly 0) - W (poly 0)) i j at h
  rw [pow_one] at h
  have e : W (poly 0) = 0 := by funext i j; simp [W,poly]
  rw [e,sub_zero] at h
  rw [show poly 3 = step (step (step (poly 0))) by rw [polyStep 2,polyStep 1,polyStep 0],
    polyStep 0]
  exact h

lemma modSeven (n : ℕ) :
    (7:ℤ) ∣ poly (n+7) 0 0 + poly (n+1) 0 0 - poly n 0 0 := by
  apply forward
  intro i j
  have h := seven (poly 0) i j
  have e : (fun i j => poly 0 i (j+7)) = poly 0 := by funext i j; simp [poly]
  unfold J7 at h
  rw [e] at h
  rw [show poly 7 = step^[7] (poly 0) by simpa using polyShift 0 7,polyStep 0]
  exact h
end Sine
