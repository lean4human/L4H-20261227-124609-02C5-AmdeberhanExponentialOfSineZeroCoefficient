import ModThree
namespace Sine
lemma filtAdd {r : ℕ} {g f : State} (a : Filtered r g) (b : Filtered r f) :
    Filtered r (g+f) := by
  intro i k hk
  rw [deltaAdd]
  exact plusLevel (a i k hk) (b i k hk)

lemma filtSub {r : ℕ} {g f : State} (a : Filtered r g) (b : Filtered r f) :
    Filtered r (g-f) := by
  intro i k hk
  rw [deltaSub]
  exact minusLevel (a i k hk) (b i k hk)

lemma triple {r : ℕ} {g : State} (a : Filtered r g) :
    Filtered (r+2) (g+g+g) := by
  intro i k hk
  rw [deltaAdd,deltaAdd]
  intro u v
  cases k with
  | zero => simp
  | succ k =>
    obtain ⟨z,hz⟩ := a i k (by omega) u v
    refine ⟨z,?_⟩
    simp only [Pi.add_apply,hz,pow_succ]
    ring
lemma filtWeaken {r : ℕ} {g : State} (h : Filtered (r+1) g) : Filtered r g :=
  fun i k hk => h i k (by omega)

def U (g : State) := step^[8] g - g
def V (g : State) := step^[24] g - g

lemma jump8 {r : ℕ} {g : State} (h : Filtered r g) : Filtered (r+1) (U g) := by
  have a := raiseJ cube0 h
  have b := raiseJ cube0 (keep h)
  have c := raiseJ cube0 (keep (keep h))
  have d := raiseJ cube0 (keep (keep (keep h)))
  have e := raiseJ cube0 (keep (keep (keep (keep (keep h)))))
  have t := filtWeaken (triple (filtSub (keep h) h))
  have f := filtAdd (filtSub (filtAdd (filtAdd e b) c) (filtAdd d (filtAdd a a))) t
  convert f using 1
  unfold U J
  simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
  abel

lemma uSub (g f : State) : U (g-f) = U g - U f := by
  simp only [U,Function.iterate_succ_apply',Function.iterate_zero_apply,stepSub]
  abel

lemma jump24 {r : ℕ} {g : State} (h : Filtered r g) : Filtered (r+3) (V g) := by
  have a := jump8 h
  have b := jump8 a
  have f := filtAdd (filtAdd (triple a) (filtWeaken (triple b))) (jump8 b)
  have e : U (U g) = (step^[16] g - step^[8] g) - (step^[8] g - g) := by
    simp only [U,Function.iterate_succ_apply',Function.iterate_zero_apply,stepSub]
  have d : U (U (U g)) = ((step^[24] g - step^[16] g) - (step^[16] g - step^[8] g))
      - ((step^[16] g - step^[8] g) - (step^[8] g - g)) := by
    simp only [U,Function.iterate_succ_apply',Function.iterate_zero_apply,stepSub]
  rw [d,e] at f
  convert f using 1
  unfold V U
  abel
end Sine
