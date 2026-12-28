import Target
import Nonzero
import Residue
import Rows

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  rw [Sine.root, Int.cast_eq_zero]
  constructor
  · intro h
    have r := Sine.residue n h
    by_contra ne
    have eq : n = 3 + 24 * (n / 24) := by omega
    have pos : 0 < n / 24 := by omega
    apply Sine.nz Sine.value27 _ pos
    rw [← eq]
    exact h
  · rintro rfl
    decide
