import Jump
namespace Sine
def T (n : ℕ) (g : State) := step^[24*n] g
def D (n : ℕ) (g : State) := T n g - g
def R (n : ℕ) (g : State) := D n g - n • D 1 g

lemma Tadd (n m : ℕ) (g : State) : T (n+m) g = T n (T m g) := by
  unfold T
  rw [Nat.mul_add,Function.iterate_add_apply]
lemma Tsub (n : ℕ) (g f : State) : T n (g-f) = T n g - T n f := by
  unfold T
  generalize 24*n = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,stepSub]
lemma Dsub (n : ℕ) (g f : State) : D n (g-f) = D n g - D n f := by
  unfold D
  rw [Tsub]
  abel

lemma Dsum (n m : ℕ) (g : State) :
    D (n+m) g = D n g + D m g + D n (D m g) := by
  unfold D
  rw [Tadd,Tsub]
  abel
lemma Rsum (n m : ℕ) (g : State) :
    R (n+m) g = R n g + R m g + D n (D m g) := by
  unfold R
  rw [Dsum,add_smul]
  abel

lemma scaled {r s : ℕ} {g : State} (a : Filtered r g) (h : s ≤ r) : Filtered s g :=
  fun i k hk => a i k (by omega)
lemma zeroFilt (r : ℕ) : Filtered r 0 := by
  intro b k bound i j
  clear bound
  have e : delta b 0 = 0 := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [delta,ih]
      funext i j
      simp [W]
  rw [e]
  simp
lemma baseD {r : ℕ} {g : State} (a : Filtered r g) (n : ℕ) :
    Filtered (r+3) (D n g) := by
  induction n with
  | zero =>
    have e : D 0 g = 0 := by simp [D,T]
    rw [e]
    exact zeroFilt _
  | succ n ih =>
    rw [Dsum]
    have t : Filtered (r+3) (D 1 g) := jump24 a
    rw [show D n (D 1 g) = D 1 (D n g) by
      have u := Dsum n 1 g
      rw [Nat.add_comm,Dsum 1 n,add_comm (D 1 g)] at u
      exact (add_left_cancel u).symm]
    exact filtAdd (filtAdd ih t) (scaled (jump24 ih) (by omega))

lemma baseR {r : ℕ} {g : State} (a : Filtered r g) (n : ℕ) :
    Filtered (r+6) (R n g) := by
  induction n with
  | zero =>
    simp [R,D,T]
    exact zeroFilt _
  | succ n ih =>
    rw [Rsum,show R 1 g = 0 by simp [R],add_zero]
    exact filtAdd ih (baseD (baseD a 1) n)

lemma cubeD (n : ℕ) (g : State) :
    D (3*n) g = (D n g+D n g+D n g) + (D n (D n g)+D n (D n g)+D n (D n g)) +
      D n (D n (D n g)) := by
  rw [show 3*n=n+n+n by omega,Dsum,Dsum n n,Dsum n n (D n g)]
  abel

lemma cubeR (n : ℕ) (g : State) :
    R (3*n) g = (R n g+R n g+R n g) + (D n (D n g)+D n (D n g)+D n (D n g)) +
      D n (D n (D n g)) := by
  unfold R
  rw [cubeD,mul_smul,show (3:ℕ)=1+1+1 by rfl,add_smul,add_smul,one_smul]
  abel

lemma liftDR (t n : ℕ) {r : ℕ} {g : State} (a : Filtered r g) :
    Filtered (r+3+2*t) (D (3^t*n) g) ∧ Filtered (r+6+2*t) (R (3^t*n) g) := by
  induction t generalizing r g with
  | zero => simpa using And.intro (baseD a n) (baseR a n)
  | succ t ih =>
    rw [pow_succ',mul_assoc,cubeD,cubeR]
    have b := (ih a).1
    have c := (ih b).1
    have d := (ih c).1
    constructor
    · exact filtAdd (filtAdd (scaled (triple b) (by omega)) (scaled (triple c) (by omega)))
        (scaled d (by omega))
    · exact filtAdd (filtAdd (scaled (triple (ih a).2) (by omega)) (scaled (triple c) (by omega)))
        (scaled d (by omega))
end Sine
