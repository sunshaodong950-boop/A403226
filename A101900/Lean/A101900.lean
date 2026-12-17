import Init

/-!
Every inversion in a 231 (A101900).
The proof uses only Lean's built-in library. Positions and value ranks in
a permutation are both read backwards, so the new letter is always the head
and rank 0 denotes the largest value.
-/

namespace A101900
open Classical
noncomputable section
set_option maxHeartbeats 1000000

abbrev V := Nat → Int
def sm : Nat → V → Int
  | 0, _ => 0
  | n+1, f => sm n f + f n

theorem sc {n : Nat} {f g : V} (h : ∀ i, i < n → f i = g i) : sm n f = sm n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sm, sm, ih (fun i hi => h i (by omega)), h n (by omega)]

@[simp] theorem sz (n : Nat) : sm n (fun _ => 0) = 0 := by
  induction n <;> simp_all [sm]

theorem sf (n : Nat) (f : V) : sm (n+1) f = f 0 + sm n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [sm]
  | succ n ih => rw [sm, ih, sm n.succ]; omega

theorem sa (n : Nat) (f g : V) :
    sm n (fun i => f i + g i) = sm n f + sm n g := by
  induction n <;> simp_all [sm] <;> omega

theorem sl (n : Nat) (a : Int) (f : V) :
    sm n (fun i => a * f i) = a * sm n f := by
  induction n <;> simp_all [sm, Int.mul_add]

theorem sr (n : Nat) (a : Int) (f : V) :
    sm n (fun i => f i * a) = sm n f * a := by
  induction n <;> simp_all [sm, Int.add_mul]

def e : V | 0 => 1 | _+1 => 0
def S (v : V) : V | 0 => 0 | n+1 => v n
def tail (v : V) : V := fun i => v (i+1)
def plus (v w : V) : V := fun i => v i + w i
def scale (a : Int) (v : V) : V := fun i => a * v i

/- A state marks the ranks of surviving right-to-left maxima.
   A marked y forbids exactly the insertion gap y+1. -/
abbrev St := Nat → Prop
abbrev Test := St → Int
def empty : St := fun _ => False
def up (s : St) : St | 0 => False | i+1 => s i
def two (s : St) : St | 0 => True | 1 => False | i+2 => s i
def ok (s : St) : Nat → Prop | 0 => True | i+1 => ¬s i
def put (s : St) (d : Nat) : St := fun i => i = d ∨ i < d ∧ s i

def step (n : Nat) (p : Test) (s : St) : Int :=
  sm (n+1) fun d => if ok s d then p (put s d) else 0

/-- Feed v k units of weight into the empty state at level k.
    At level n evaluate the terminal weight p. -/
def run (v : V) : Nat → Test → Int
  | 0, p => v 0 * p empty
  | n+1, p => v (n+1) * p empty + run v n (step n p)

def one : Test := fun _ => 1
def F (v : V) (n : Nat) := run v n one
def B (v : V) : V | 0 => v 0 | n+1 => F (tail v) n

theorem runAdd (v w : V) (n : Nat) (p : Test) :
    run (plus v w) n p = run v n p + run w n p := by
  induction n generalizing p <;> simp_all [run, plus, Int.add_mul] <;> omega

theorem runScale (a : Int) (v : V) (n : Nat) (p : Test) :
    run (scale a v) n p = a * run v n p := by
  induction n generalizing p <;> simp_all [run, scale, Int.mul_assoc, Int.mul_add]

theorem testAdd (v : V) (n : Nat) (p q : Test) :
    run v n (fun s => p s + q s) = run v n p + run v n q := by
  induction n generalizing p q with
  | zero => simp [run, Int.mul_add]
  | succ n ih =>
    have h : step n (fun s => p s + q s) = fun s => step n p s + step n q s := by
      funext s
      unfold step
      rw [← sa]
      apply sc
      intro i _
      split <;> simp
    rw [run, h, ih, run, run, Int.mul_add]
    omega

theorem testScale (v : V) (n : Nat) (a : Int) (p : Test) :
    run v n (fun s => p s * a) = run v n p * a := by
  induction n generalizing p with
  | zero => simp [run, Int.mul_assoc]
  | succ n ih =>
    have h : step n (fun s => p s * a) = fun s => step n p s * a := by
      funext s
      unfold step
      rw [← sr]
      apply sc
      intro i _
      split <;> simp
    rw [run, h, ih, run, Int.add_mul, Int.mul_assoc]

theorem constantTest (v : V) (n : Nat) (a : Int) :
    run v n (fun _ => a) = F v n * a := by
  simpa [one, F] using testScale v n a one

theorem runExt (v w : V) (n : Nat) (p : Test)
    (h : ∀ i, i ≤ n → v i = w i) : run v n p = run w n p := by
  induction n generalizing p with
  | zero => rw [run, run, h 0 (by omega)]
  | succ n ih => rw [run, run, h (n+1) (by omega), ih _ (fun i hi => h i (by omega))]

theorem upEmpty : up empty = empty := by funext i; cases i <;> rfl
theorem reset (s : St) : put s 0 = two empty := by
  funext i
  cases i with
  | zero => simp [put, two]
  | succ i => cases i <;> simp [put, two, empty]

theorem upPut (s : St) (d : Nat) : put (up s) (d+1) = up (put s d) := by
  funext i
  cases i <;> simp [up, put]

theorem twoPut (s : St) (d : Nat) : put (two s) (d+2) = two (put s d) := by
  funext i
  match i with
  | 0 | 1 | _+2 => simp [two, put]

theorem stepUp (n : Nat) (p : Test) (s : St) :
    step (n+1) p (up s) = p (two empty) + step n (p ∘ up) s := by
  unfold step
  rw [sf]
  simp only [ok, reset, if_true, upPut, Function.comp_apply]
  congr 1
  apply sc
  intro i _
  cases i <;> simp [ok, up]

theorem stepTwo (n : Nat) (p : Test) (s : St) :
    step (n+2) p (two s) = p (two empty) + step n (p ∘ two) s := by
  unfold step
  rw [sf, sf (n+1)]
  simp only [ok, reset, if_true, twoPut, Function.comp_apply]
  simp only [two, not_true, if_false, Int.zero_add]
  congr 1
  apply sc
  intro i _
  cases i <;> simp [ok, two]

/-- After the last zero, gap 1 stays blocked. Remove the two lowest gaps. -/
def suffixRun (w : V) : Nat → Test → Int
  | 0, p => w 0 * p (two empty)
  | n+1, p => run (tail w) n (p ∘ two)

theorem suffixSplit (w : V) (n : Nat) (p : Test) :
    suffixRun w n (step (n+1) p) =
    B w n * p (two empty) + suffixRun w (n+1) p - w (n+1) * p (two empty) := by
  cases n with
  | zero =>
    have h : step 1 p (two empty) = p (two empty) := by
      simp [step, sm, ok, reset, two]
    simp [suffixRun, h, B, run, tail]
  | succ n =>
    have h : step (n+2) p ∘ two =
        fun s => p (two empty) + step n (p ∘ two) s := funext (stepTwo n p)
    rw [suffixRun, h, testAdd, constantTest, B, suffixRun, run]
    simp only [tail, Function.comp_apply]
    omega

theorem splitLast (v : V) (n : Nat) (p : Test) :
    run v (n+1) p = run (tail v) n (p ∘ up) + suffixRun (F v) n p := by
  induction n generalizing p with
  | zero => simp [run, tail, upEmpty, suffixRun, F, step, sm, ok, reset, one]
  | succ n ih =>
    have h : step (n+1) p ∘ up =
        fun s => p (two empty) + step n (p ∘ up) s := funext (stepUp n p)
    have prev : F v (n+1) = F (tail v) n + B (F v) n := by
      unfold F
      rw [ih one]
      cases n <;> simp [B, suffixRun, one, Function.comp_def, F]
    rw [run, ih, h, testAdd, constantTest, suffixSplit, run (tail v) (n+1)]
    simp only [Function.comp_apply, upEmpty, tail, prev, Int.add_mul]
    omega

theorem fundamental (v : V) : F v = plus (B v) (S (B (F v))) := by
  funext n
  cases n with
  | zero => simp [F, run, one, plus, B, S]
  | succ n =>
    change run v (n+1) one = F (tail v) n + B (F v) n
    rw [splitLast]
    cases n <;> simp [suffixRun, B, F, one, Function.comp_def]


#print axioms fundamental
end
end A101900
