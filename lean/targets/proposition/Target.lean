import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, iteratedDeriv n (fun x : ℝ => Real.exp (Real.sin x)) 0 = 0 ↔ n = 3
