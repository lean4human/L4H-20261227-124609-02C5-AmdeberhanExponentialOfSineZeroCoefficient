import CancelThree
import Lift
import Reduce
namespace Sine
lemma filteredBase : Filtered 0 (poly 3) := by
  have a : Filtered 0 (poly 0) := by
    intro b k bound i j
    cases b with
    | zero =>
      rw [show k = 0 by omega,pow_zero]
      exact one_dvd _
    | succ b =>
      have h (m : ℕ) : delta (m+1) (poly 0) = 0 := by
        induction m with
        | zero => funext x y; simp [delta,W,poly]
        | succ m ih =>
          rw [delta,ih]
          funext x y
          simp [W]
      rw [h]
      simp
  rw [polyStep 2,polyStep 1,polyStep 0]
  exact keep (keep (keep a))

lemma factor3 (m : ℕ) (hm : 0 < m) :
    ∃ t n : ℕ, m = 3^t*n ∧ ¬ 3 ∣ n := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 3 ∣ m
    · obtain ⟨k,rfl⟩ := h
      obtain ⟨t,n,e,d⟩ := ih k (by omega) (by omega)
      exact ⟨t+1,n,by rw [pow_succ',mul_assoc,← e],d⟩
    · exact ⟨0,m,by simp,h⟩

lemma abstractLift (g : State) (a : Filtered 0 g) (f : ℕ → ℤ)
    (hf : ∀ k, D k g 0 0 = f k) (v : f 1 = -153146435763437568)
    (m : ℕ) (hm : 0 < m) : f m ≠ 0 := by
  intro zero
  obtain ⟨t,n,rfl,nd⟩ := factor3 m hm
  have h := (liftDR t n a).2 0 (t+3) (by omega) 0 0
  change (3:ℤ)^(t+3) ∣ D (3^t*n) g 0 0 - (3^t*n : ℕ) • D 1 g 0 0 at h
  rw [hf, hf, zero, v] at h
  exact cancelPower t n nd h

lemma dValue (k : ℕ) : D k (poly 3) 0 0 = poly (3+24*k) 0 0 := by
  have b : poly 3 0 0 = 0 := by decide
  simp only [D,T,Pi.sub_apply,← polyShift,b,sub_zero]

lemma nz (value : poly 27 0 0 = -153146435763437568)
    (m : ℕ) (hm : 0 < m) : poly (3+24*m) 0 0 ≠ 0 := by
  refine abstractLift (poly 3) filteredBase (fun k => poly (3+24*k) 0 0) dValue ?_ m hm
  rw [show 3+24*1=27 by decide]
  exact value
end Sine
