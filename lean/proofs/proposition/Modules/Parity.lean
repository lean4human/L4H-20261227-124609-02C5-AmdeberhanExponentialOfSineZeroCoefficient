import Shift
namespace Sine
lemma evenShift (n i j : ℕ) : poly n i (j+2) ≡ poly n i j [ZMOD 2] := by
  induction n generalizing i j with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly,poly]
    have p : (↑(j+2) : ℤ) ≡ j [ZMOD 2] := by
      rw [Int.modEq_iff_dvd]
      omega
    apply Int.ModEq.sub
    · exact (ih i (j+1)).add ((ih (i-1) (j+1)).mul_left _)
    · cases j with
      | zero =>
        have h := p.mul_right (poly n (i+1) (0+2-1))
        simpa using h
      | succ k => exact p.mul (ih (i+1) k)

lemma vanishTwo (n i j : ℕ) (hi : 2 ≤ i) : (2:ℤ) ∣ poly n i j := by
  induction n generalizing i j with
  | zero => simp [poly,show i ≠ 0 by omega]
  | succ n ih =>
    rw [poly]
    apply dvd_sub _ (dvd_mul_of_dvd_right (ih (i+1) (j-1) (by omega)) _)
    apply dvd_add (ih i (j+1) hi)
    by_cases h : i = 2
    · subst i
      exact dvd_mul_of_dvd_left (by norm_num) _
    · exact dvd_mul_of_dvd_right (ih (i-1) (j+1) (by omega)) _

lemma parityEven (n : ℕ) : poly (n+4) 0 0 ≡ poly (n+2) 0 0 [ZMOD 2] := by
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp (evenShift n 0 2)
  obtain ⟨v,hv⟩ := vanishTwo n 2 0 le_rfl
  rw [Int.modEq_iff_dvd]
  refine ⟨u+3*poly n 1 2-3*v+2*poly n 0 2-poly n 1 0,?_⟩
  simp [poly]
  linarith

lemma oddIndex (n : ℕ) (h : poly n 0 0 = 0) : n % 2 = 1 := by
  have t (m : ℕ) : poly (2*m+2) 0 0 ≡ 1 [ZMOD 2] := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2*(m+1)+2=2*m+4 by omega]
      exact (parityEven _).trans ih
  by_cases u : n < 2
  · interval_cases n <;> simp [poly] at *
  · by_contra v
    have q := t (n/2-1)
    rw [show 2*(n/2-1)+2=n by omega,h] at q
    exact (by decide : ¬ (0:ℤ) ≡ 1 [ZMOD 2]) q
end Sine
