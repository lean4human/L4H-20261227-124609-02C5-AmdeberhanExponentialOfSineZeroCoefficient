import Reduce
import Parity
namespace Sine
def tab3 (n : ℕ) : ℤ :=
  ![1,1,1,0,0,1,0,2] (⟨n%8,Nat.mod_lt _ (by decide)⟩ : Fin 8)

lemma tab3add (m n : ℕ) : tab3 (m+n) = tab3 (m%8+n) := by
  unfold tab3
  simp [Nat.mod_add_mod]

lemma step3 (n : ℕ) : (3:ℤ) ∣ tab3 (n+3) + tab3 (n+1) - tab3 n := by
  have t : ∀ i : Fin 8, (3:ℤ) ∣ tab3 (i.val+3) + tab3 (i.val+1) - tab3 i.val := by decide
  have e : tab3 n = tab3 (n%8) := by simpa using tab3add n 0
  rw [tab3add n 3,tab3add n 1,e]
  exact t ⟨n%8,Nat.mod_lt _ (by decide)⟩

lemma matches3 (n : ℕ) : (3:ℤ) ∣ poly n 0 0 - tab3 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 3
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 3 := ⟨n-3,by omega⟩
    have z := dvd_sub (modThree m) (step3 m)
    convert dvd_add (dvd_sub z (ih (m+1) (by omega))) (ih m (by omega)) using 1
    ring

def tab7 (n : ℕ) : ℤ :=
  ![1,1,1,0,4,6,4,0,0,1,3,5,2,4,0,6,5,5,3,5,4,1,1,0,2,5,1,3,0,1,5,4,4,5,3,6,3,1,0,6,2,4,3,2,1,1,4,5] (⟨n%48,Nat.mod_lt _ (by decide)⟩ : Fin 48)

lemma tab7add (m n : ℕ) : tab7 (m+n) = tab7 (m%48+n) := by
  unfold tab7
  simp [Nat.mod_add_mod]

lemma step7 (n : ℕ) : (7:ℤ) ∣ tab7 (n+7) + tab7 (n+1) - tab7 n := by
  have t : ∀ i : Fin 48, (7:ℤ) ∣ tab7 (i.val+7) + tab7 (i.val+1) - tab7 i.val := by decide
  have e : tab7 n = tab7 (n%48) := by simpa using tab7add n 0
  rw [tab7add n 7,tab7add n 1,e]
  exact t ⟨n%48,Nat.mod_lt _ (by decide)⟩

lemma matches7 (n : ℕ) : (7:ℤ) ∣ poly n 0 0 - tab7 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · interval_cases n <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, n = m + 7 := ⟨n-7,by omega⟩
    have z := dvd_sub (modSeven m) (step7 m)
    convert dvd_add (dvd_sub z (ih (m+1) (by omega))) (ih m (by omega)) using 1
    ring

lemma residue (n : ℕ) (h : poly n 0 0 = 0) : n % 48 = 3 := by
  have o := oddIndex n h
  have a := matches3 n
  have b := matches7 n
  rw [h,zero_sub,dvd_neg] at a b
  have t : ∀ i : Fin 48, i.val % 2 = 1 → (3:ℤ) ∣ tab3 i.val →
      (7:ℤ) ∣ tab7 i.val → i.val = 3 := by decide
  apply t ⟨n%48,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  · change (3:ℤ) ∣ tab3 (n%48)
    unfold tab3 at a ⊢
    simpa only [Nat.mod_mod_of_dvd n (by decide : 8 ∣ 48)] using a
  · change (7:ℤ) ∣ tab7 (n%48)
    unfold tab7 at b ⊢
    simpa only [Nat.mod_mod] using b
end Sine
