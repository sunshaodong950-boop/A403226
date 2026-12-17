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
  | succ n ih => rw [sm, ih, sm]; omega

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
      cases n <;> simp [B, suffixRun, one, Function.comp_def, F] <;> rfl
    rw [run, ih, h, testAdd, constantTest, suffixSplit, run]
    simp only [Function.comp_apply, upEmpty, tail, prev, Int.add_mul]
    omega

theorem fundamental (v : V) : F v = plus (B v) (S (B (F v))) := by
  funext n
  cases n with
  | zero => simp [F, run, one, plus, B, S]
  | succ n =>
    change run v (n+1) one = F (tail v) n + B (F v) n
    rw [splitLast]
    cases n <;> simp [suffixRun, B, F, one, Function.comp_def] <;> rfl

/- Lower triangular operators. All identities below are pointwise, so
   no topology or infinite series is required. -/
theorem Fadd (v w : V) : F (plus v w) = plus (F v) (F w) :=
  funext fun n => runAdd v w n one
theorem Fscale (a : Int) (v : V) : F (scale a v) = scale a (F v) :=
  funext fun n => runScale a v n one
theorem Badd (v w : V) : B (plus v w) = plus (B v) (B w) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact runAdd (tail v) (tail w) n one
theorem Sadd (v w : V) : S (plus v w) = plus (S v) (S w) := by
  funext n
  cases n <;> simp [plus, S]
theorem BS (v : V) : B (S v) = S (F v) := by
  funext n
  cases n <;> rfl

def G : Nat → V → V
  | 0 => B
  | k+1 => fun v => tail (G k (S v))

def X (k : Nat) (v : V) := S (G k v)
theorem G1 (v : V) : G 1 v = F v := by change tail (B (S v)) = _; rw [BS]; rfl

theorem Gext (k : Nat) (v w : V) (n : Nat)
    (h : ∀ i, i ≤ n → v i = w i) : G k v n = G k w n := by
  induction k generalizing n v w with
  | zero =>
    cases n with
    | zero => exact h 0 (by omega)
    | succ n => exact runExt (tail v) (tail w) n one (fun i hi => h (i+1) (by omega))
  | succ k ih =>
    apply ih (S v) (S w) (n+1)
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)

theorem Xext (k : Nat) (v w : V) (n : Nat)
    (h : ∀ i, i < n → v i = w i) : X k v n = X k w n := by
  cases n with
  | zero => rfl
  | succ n => exact Gext k v w n (fun i hi => h i (by omega))

theorem Gadd (k : Nat) (v w : V) :
    G k (plus v w) = plus (G k v) (G k w) := by
  induction k generalizing v w with
  | zero => exact Badd v w
  | succ k ih => change tail (G k (S (plus v w))) = _; rw [Sadd, ih]; rfl

theorem Xadd (k : Nat) (v w : V) :
    X k (plus v w) = plus (X k v) (X k w) := by
  unfold X
  rw [Gadd, Sadd]

theorem GS (k : Nat) (v : V) : G k (S v) = S (G (k+1) v) := by
  funext n
  cases n with
  | succ n => rfl
  | zero =>
    have h : G k (plus (S v) (S v)) 0 = G k (S v) 0 := by
      apply Gext
      intro i hi
      have : i = 0 := by omega
      simp [this, plus, S]
    rw [Gadd] at h
    simp only [plus, S] at h ⊢
    omega

theorem XS (k : Nat) (v : V) : X k (S v) = S (X (k+1) v) := by
  unfold X
  rw [GS]

theorem recur (k : Nat) (v : V) :
    G (k+1) v = plus (G k v) (X k (G (k+1) v)) := by
  induction k generalizing v with
  | zero => rw [G1]; exact fundamental v
  | succ k ih =>
    have h := ih (S v)
    rw [GS, GS k, XS, ← Sadd] at h
    exact congrArg tail h

theorem xRecur (k : Nat) (v : V) :
    X (k+2) v = plus (X (k+1) v) (X k (X (k+2) v)) := by
  change S (G (k+2) v) = plus _ (X k (S (G (k+2) v)))
  rw [XS, recur (k+1) v, Sadd]
  rw [← recur (k+1) v]
  rfl

theorem uniq (k : Nat) (a u v : V) (hu : u = plus a (X k u))
    (hv : v = plus a (X k v)) : u = v := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    exact (congrFun hu n).trans ((congrArg (fun x => a n + x)
      (Xext k u v n ih)).trans (congrFun hv n).symm)

theorem intertwine0 (v : V) : F (X 0 v) = X 1 (F v) := by
  funext n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih =>
    have h : X 0 (F (X 0 v)) n = X 0 (X 1 (F v)) n :=
      Xext 0 _ _ n (fun i hi => ih i hi v)
    have h' : X 1 (X 0 (F v)) n = X 0 (X 1 (F v)) n := by
      change S (G 1 (X 0 (F v))) n = X 0 (S (G 1 (F v))) n
      rw [XS, G1, G1]
      cases n with
      | zero => rfl
      | succ n => exact ih n (by omega) (F v)
    have hb : B (X 0 v) = X 1 (B v) := by
      rw [X, G, BS, X, G1]
    have left := congrFun (fundamental (X 0 v)) n
    change F (X 0 v) n = B (X 0 v) n + X 0 (F (X 0 v)) n at left
    rw [left, hb, h, ← h']
    have right := congrArg (X 1) (fundamental v)
    rw [Xadd] at right
    exact (congrFun right n).symm

theorem comm01 (v : V) : X 0 (X 1 v) = X 1 (X 0 v) := by
  change X 0 (S (G 1 v)) = S (G 1 (X 0 v))
  rw [XS, G1, G1, intertwine0]

def Comm (i j : Nat) := ∀ v, X i (X j v) = X j (X i v)

theorem commNext (i j : Nat) (ha : Comm i j) (hb : Comm i (j+1)) :
    Comm i (j+2) := by
  intro v
  apply uniq j (X (j+1) (X i v))
  · have h := congrArg (X i) (xRecur j v)
    rw [Xadd, ha, hb] at h
    exact h
  · exact xRecur j (X i v)

theorem commAll (i : Nat) (a : Comm i 0) (b : Comm i 1) (j : Nat) : Comm i j := by
  suffices h : Comm i j ∧ Comm i (j+1) from h.1
  induction j with
  | zero => exact ⟨a, b⟩
  | succ j ih => exact ⟨ih.2, commNext i j ih.1 ih.2⟩

theorem intertwine (k : Nat) (v : V) : F (X k v) = X (k+1) (F v) := by
  have h := commAll 1 (fun w => (comm01 w).symm) (fun _ => rfl) k v
  change S (G 1 (X k v)) = X k (S (G 1 v)) at h
  rw [XS, G1, G1] at h
  exact congrArg tail h

def col (k : Nat) := G (k+1) e

theorem zeroRun (n : Nat) (p : Test) : run (fun _ => 0) n p = 0 := by
  have h : scale 0 e = (fun _ => 0) := by funext i; simp [scale]
  simpa [h] using runScale 0 e n p

theorem Be : B e = e := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact zeroRun n one

theorem columns (k : Nat) : col (k+1) = F (col k) := by
  induction k with
  | zero =>
    have h : col 0 = F e := G1 e
    apply uniq 1 (col 0)
    · exact recur 1 e
    · have hv : col 0 = plus e (X 0 (col 0)) := by
        have ht := recur 0 e
        rw [show G 0 e = e from Be] at ht
        exact ht
      have hh := congrArg F hv
      rw [Fadd, intertwine, ← h] at hh
      exact hh
  | succ k ih =>
    apply uniq (k+2) (col (k+1))
    · exact recur (k+2) e
    · have hh := congrArg F (recur (k+1) e)
      rw [Fadd, intertwine] at hh
      unfold col at ih
      rw [← ih] at hh
      exact hh

def unit (k : Nat) : V := fun i => if i = k then 1 else 0

theorem unitS (k : Nat) : unit (k+1) = S (unit k) := by
  funext i
  cases i <;> simp [unit, S]

theorem unit0 : unit 0 = e := by funext i; cases i <;> simp [unit, e]

theorem shifted (k r n : Nat) :
    G r (unit k) (n+k) = G (r+k) e n := by
  induction k generalizing r with
  | zero => rw [unit0]; rfl
  | succ k ih =>
    rw [unitS, GS]
    change G (r+1) (unit k) (n+k) = _
    rw [ih, show r+1+k = r+(k+1) by omega]

theorem entry (k n : Nat) : F (unit k) (n+k) = col k n := by
  rw [← G1, shifted, Nat.add_comm 1 k]; rfl

theorem before (k n : Nat) (p : Test) (h : n < k) : run (unit k) n p = 0 := by
  rw [← zeroRun n p]
  apply runExt
  intro i hi
  simp [unit, show i ≠ k by omega]

theorem atUnit (n : Nat) (p : Test) : run (unit n) n p = p empty := by
  cases n with
  | zero => simp [run, unit]
  | succ n => rw [run, before _ _ _ (by omega)]; simp [unit]

theorem expand (v : V) (n : Nat) (p : Test) :
    run v n p = sm (n+1) (fun j => run (unit j) n p * v j) := by
  induction n generalizing p with
  | zero => simp [sm, run, unit, Int.mul_comm]
  | succ n ih =>
    rw [sm, atUnit, run, ih]
    have h : sm (n+1) (fun j => run (unit j) (n+1) p * v j) =
        sm (n+1) (fun j => run (unit j) n (step n p) * v j) := by
      apply sc
      intro i hi
      rw [run]
      simp [unit, show n+1 ≠ i by omega]
    rw [h, Int.mul_comm (v (n+1)), Int.add_comm]

def R (n k : Nat) := F (unit k) n
theorem positive (n k : Nat) :
    R (n+(k+1)) (k+1) = sm (n+1) (fun j => R n j * R (j+k) k) := by
  unfold R
  rw [entry, columns]
  change run (col k) n one = _
  rw [expand]
  apply sc
  intro j _
  rw [entry]; rfl

def alt (n : Nat) : Int := (-1)^n

theorem alternating : F alt = e := by
  have ht : tail alt = scale (-1) alt := by
    funext n; simp [tail, alt, scale, Int.pow_succ, Int.mul_comm]
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [F, run, alt, one, e]
    | succ n =>
      have h : B (F alt) n = B e n := Gext 0 _ _ n (fun i hi => ih i (by omega))
      have eqn := congrFun (fundamental alt) (n+1)
      change F alt (n+1) = F (tail alt) n + B (F alt) n at eqn
      rw [eqn, ht, Fscale, h, Be, scale, ih n (by omega)]
      cases n <;> simp [e]

/- Hanna's signed recurrence. Positive columns are indexed by offset
   n and column k+1 so the upper sum index is always exactly n. -/
structure Hanna (T : Nat → Nat → Int) : Prop where
  start : T 0 0 = 1
  row : ∀ n, sm (n+2) (T (n+1)) = 0
  column : ∀ n k, T (n+(k+1)) (k+1) =
    sm (n+1) (fun j => T n j * T (j+k) k)

def U (n k : Nat) : Int := alt (n-k) * R n k

theorem altSq (n : Nat) : alt n * alt n = 1 := by
  induction n with
  | zero => simp [alt]
  | succ n ih =>
    have h : alt (n+1) = -alt n := by simp [alt, Int.pow_succ]
    rw [h, Int.neg_mul_neg, ih]

theorem signs (n j : Nat) (h : j ≤ n) : alt (n-j) * alt j = alt n := by
  have add (a b : Nat) : alt a * alt b = alt (a+b) := by
    induction b with
    | zero => simp [alt]
    | succ b ih =>
      unfold alt at *
      rw [Int.pow_succ, ← Int.mul_assoc, ih, ← Int.pow_succ, Nat.add_assoc]
  rw [add, Nat.sub_add_cancel h]

theorem signRow (n j : Nat) (h : j ≤ n) : alt (n-j) = alt n * alt j := by
  calc
    _ = alt (n-j) * (alt j * alt j) := by rw [altSq, Int.mul_one]
    _ = _ := by rw [← Int.mul_assoc, signs n j h]

theorem hannaU : Hanna U := by
  constructor
  · simp [U, R, F, run, unit, alt, one]
  · intro n
    have h := expand alt (n+1) one
    change F alt (n+1) = sm (n+2) (fun j => R (n+1) j * alt j) at h
    rw [alternating] at h
    have hz : sm (n+2) (fun j => R (n+1) j * alt j) = 0 := h.symm
    calc
      _ = sm (n+2) (fun j => alt (n+1) * (R (n+1) j * alt j)) := by
        apply sc
        intro j hj
        unfold U
        rw [signRow _ _ (by omega), Int.mul_assoc, Int.mul_comm (alt j)]
      _ = 0 := by rw [sl, hz, Int.mul_zero]
  · intro n k
    unfold U
    rw [Nat.add_sub_cancel, positive, ← sl]
    apply sc
    intro j hj
    rw [Nat.add_sub_cancel, ← signs n j (by omega), Int.mul_assoc, Int.mul_assoc,
        Int.mul_left_comm (alt j)]

theorem unique (T : Nat → Nat → Int) (h : Hanna T) (m : Nat) :
    ∀ k, k ≤ m → T m k = U m k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      intro k hk
      have : k = 0 := by omega
      rw [this, h.start, hannaU.start]
    | succ m =>
      have pos : ∀ k, k ≤ m → T (m+1) (k+1) = U (m+1) (k+1) := by
        intro k hk
        rw [show m+1 = m-k+(k+1) by omega, h.column, hannaU.column]
        apply sc
        intro j hj
        rw [ih (m-k) (by omega) j (by omega), ih (j+k) (by omega) k (by omega)]
      intro k hk
      cases k with
      | succ k => exact pos k (by omega)
      | zero =>
        have ht := h.row m
        have hu := hannaU.row m
        rw [sf] at ht hu
        have heq : sm (m+1) (fun j => T (m+1) (j+1)) =
            sm (m+1) (fun j => U (m+1) (j+1)) := sc (fun j hj => pos j (by omega))
        rw [heq] at ht
        omega

/- Permutations as reversed words of decreasing value ranks.
   For x ... y with y < x the inversion ends at x in ordinary order.
   A witness either lies between x and y with rank below y, or occurs
   after y in the reversed word with rank strictly between y and x. -/
abbrev Word := List Nat
def Fits (x : Nat) (p : Word) : Prop :=
  ∀ (l : Word) (y : Nat) (r : Word), p = l ++ y :: r → y < x →
    (∃ z ∈ l, z < y) ∨ (∃ z ∈ r, y < z ∧ z < x)

def Good : Word → Prop
  | [] => True
  | x :: p => Fits x p ∧ Good p

def state (p : Word) : St := fun y =>
  ∃ l r : Word, p = l ++ y :: r ∧ ∀ z ∈ l, y ≤ z

def bump (d x : Nat) := if x < d then x else x+1
def ins (p : Word) (d : Nat) := d :: p.map (bump d)

theorem bump_lt (d x y : Nat) : bump d x < bump d y ↔ x < y := by
  unfold bump; split <;> split <;> omega

theorem low (d x : Nat) : bump d x < d ↔ x < d := by
  unfold bump; split <;> omega

theorem splitMap {f : Nat → Nat} {p a b : Word} {y : Nat}
    (h : p.map f = a ++ y :: b) :
    ∃ l x r, p = l ++ x :: r ∧ l.map f = a ∧ f x = y ∧ r.map f = b := by
  obtain ⟨l,t,ht,hl,he⟩ := List.map_eq_append_iff.mp h
  obtain ⟨x,r,hr,hx,hb⟩ := List.map_eq_cons_iff.mp he
  exact ⟨l,x,r,by rw [ht,hr],hl,hx,hb⟩

theorem fitsMap (d x : Nat) (p : Word) : Fits (bump d x) (p.map (bump d)) ↔ Fits x p := by
  constructor
  · intro h l y r hp hy
    have ht := h (l.map (bump d)) (bump d y) (r.map (bump d))
      (by simp [hp]) ((bump_lt d y x).mpr hy)
    rcases ht with ⟨z,hz,hlt⟩ | ⟨z,hz,h1,h2⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact Or.inl ⟨w,hw,(bump_lt _ _ _).mp hlt⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      exact Or.inr ⟨w,hw,(bump_lt _ _ _).mp h1,(bump_lt _ _ _).mp h2⟩
  · intro h a y b hp hy
    obtain ⟨l,z,r,hl,rfl,rfl,rfl⟩ := splitMap hp
    rcases h l z r hl ((bump_lt _ _ _).mp hy) with ⟨w,hw,hlt⟩ | ⟨w,hw,h1,h2⟩
    · exact Or.inl ⟨bump d w,List.mem_map.mpr ⟨w,hw,rfl⟩,(bump_lt _ _ _).mpr hlt⟩
    · exact Or.inr ⟨bump d w,List.mem_map.mpr ⟨w,hw,rfl⟩,
        (bump_lt _ _ _).mpr h1,(bump_lt _ _ _).mpr h2⟩

theorem goodMap (d : Nat) (p : Word) : Good (p.map (bump d)) ↔ Good p := by
  induction p <;> simp_all [Good, fitsMap]

theorem stateIns (p : Word) (d : Nat) : state (ins p d) = put (state p) d := by
  funext y
  apply propext
  constructor
  · rintro ⟨l,r,h,hmin⟩
    cases l with
    | nil => exact Or.inl (List.cons.inj h).1.symm
    | cons a l =>
      obtain ⟨ha,hb⟩ := List.cons.inj h
      obtain ⟨u,x,v,hu,rfl,rfl,rfl⟩ := splitMap hb
      have hd := hmin a (by simp)
      have hx : x < d := by unfold bump at hd; split at hd <;> omega
      rw [show bump d x = x by simp [bump,hx]] at hmin ⊢
      refine Or.inr ⟨hx,u,v,hu,?_⟩
      intro z hz
      have hh := hmin (bump d z) (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨_,hz,rfl⟩)))
      unfold bump at hh; split at hh <;> omega
  · rintro (rfl | ⟨hy,l,r,h,hm⟩)
    · exact ⟨[],_,rfl,by simp⟩
    · refine ⟨d :: l.map (bump d), r.map (bump d), by simp [ins,h,bump,hy], ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        have := hm w hw
        unfold bump; split <;> omega

theorem afterHead (a b : Word) (h : Good (a ++ b)) : Good b := by
  induction a with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

theorem predecessor (p l r : Word) (y : Nat) (hg : Good p)
    (hp : p = l ++ y :: r) (hm : ∀ z ∈ l, y ≤ z)
    (hc : y+1 ∈ p) : y+1 ∈ r := by
  rw [hp, List.mem_append, List.mem_cons] at hc
  rcases hc with h | h | h
  · obtain ⟨a,b,hl⟩ := List.mem_iff_append.mp h
    rw [hp,hl,List.append_assoc,List.cons_append] at hg
    have ht := afterHead a _ hg
    rcases ht.1 b y r rfl (by omega) with ⟨z,hz,hlt⟩ | ⟨z,_,h1,h2⟩
    · have := hm z (by simp [hl,hz])
      omega
    · omega
  · omega
  · exact h

theorem fitsIns (n d : Nat) (p : Word) (hg : Good p)
    (hc : ∀ i, i < n → i ∈ p) (hd : d ≤ n) :
    Fits d (p.map (bump d)) ↔ ok (state p) d := by
  constructor
  · intro hf
    cases d with
    | zero => trivial
    | succ y =>
      rintro ⟨l,r,h,hm⟩
      have hy : bump (y+1) y = y := by simp [bump]
      rcases hf (l.map (bump (y+1))) y (r.map (bump (y+1)))
          (by simp [h,hy]) (by omega) with ⟨z,hz,hlt⟩ | ⟨z,_,h1,h2⟩
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        have := hm w hw
        unfold bump at hlt; split at hlt <;> omega
      · omega
  · intro hok a z b h hz
    obtain ⟨l,y,r,hl,rfl,rfl,rfl⟩ := splitMap h
    have hy := (low d y).mp hz
    by_cases hmin : ∀ w ∈ l, y ≤ w
    · have hne : d ≠ y+1 := by
        intro he; subst d; exact hok ⟨l,r,hl,hmin⟩
      have hr := predecessor p l r y hg hl hmin (hc _ (by omega))
      exact Or.inr ⟨bump d (y+1),List.mem_map.mpr ⟨_,hr,rfl⟩,
        (bump_lt _ _ _).mpr (by omega),(low _ _).mpr (by omega)⟩
    · apply Or.inl
      apply Classical.byContradiction
      intro hn
      apply hmin
      intro w hw
      exact Nat.le_of_not_gt (fun hlt =>
        hn ⟨bump d w,List.mem_map.mpr ⟨_,hw,rfl⟩,(bump_lt _ _ _).mpr hlt⟩)

theorem insertRule (n d : Nat) (p : Word) (hc : ∀ i, i < n → i ∈ p) (hd : d ≤ n) :
    Good (ins p d) ↔ Good p ∧ ok (state p) d := by
  rw [ins, Good, goodMap]
  exact ⟨fun h => ⟨h.2,(fitsIns n d p h.2 hc hd).mp h.1⟩,
    fun h => ⟨(fitsIns n d p h.1 hc hd).mpr h.2,h.1⟩⟩

/- Exact enumeration, including completeness and absence of duplicates. -/
def IsPerm (n : Nat) (p : Word) := p.Nodup ∧ ∀ i, i ∈ p ↔ i < n
def shrink (d x : Nat) := if x < d then x else x-1

theorem undo (d x : Nat) : shrink d (bump d x) = x := by
  unfold shrink bump
  split <;> (try split) <;> omega

theorem redo (d x : Nat) (hx : x ≠ d) : bump d (shrink d x) = x := by
  unfold bump shrink
  split <;> (try split) <;> omega

theorem mapND {α β : Type} (f : α → β) (p : List α) (h : p.Nodup)
    (hf : ∀ x ∈ p, ∀ y ∈ p, f x = f y → x = y) : (p.map f).Nodup := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
      have heq := hf y (by simp [hy]) x (by simp) he
      exact hx (heq ▸ hy)
    · exact ih ht (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))

theorem permIns {n d : Nat} {p : Word} (hp : IsPerm n p) (hd : d ≤ n) :
    IsPerm (n+1) (ins p d) := by
  constructor
  · rw [ins, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨x,_,hx⟩ := List.mem_map.mp h
      unfold bump at hx; split at hx <;> omega
    · apply mapND _ _ hp.1
      intro x _ y _ h
      simpa only [undo] using congrArg (shrink d) h
  · intro i
    rw [ins, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨x,hx,rfl⟩)
      · omega
      · have := (hp.2 x).mp hx
        unfold bump; split <;> omega
    · intro hi
      by_cases h : i = d
      · exact Or.inl h
      · exact Or.inr ⟨shrink d i,(hp.2 _).mpr (by unfold shrink; split <;> omega),redo d i h⟩

theorem peel {n d : Nat} {q : Word} (hp : IsPerm (n+1) (d::q)) :
    ∃ p, IsPerm n p ∧ d ≤ n ∧ ins p d = d::q := by
  obtain ⟨hn,hq⟩ := List.nodup_cons.mp hp.1
  have hd := (hp.2 d).mp (by simp)
  have hne : ∀ x ∈ q, x ≠ d := fun x hx he => hn (he ▸ hx)
  refine ⟨q.map (shrink d),⟨?_,?_⟩,by omega,?_⟩
  · apply mapND _ _ hq
    intro x hx y hy he
    simpa only [redo _ _ (hne x hx),redo _ _ (hne y hy)] using congrArg (bump d) he
  · intro i
    rw [List.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have := (hp.2 x).mp (by simp [hx])
      have h := hne x hx
      unfold shrink; split <;> omega
    · intro hi
      refine ⟨bump d i,?_,undo d i⟩
      have := (hp.2 (bump d i)).mpr (by unfold bump; split <;> omega)
      rcases List.mem_cons.mp this with he | he
      · unfold bump at he; split at he <;> omega
      · exact he
  · rw [ins,List.map_map]
    have hh : q.map (bump d ∘ shrink d) = q.map id :=
      List.map_congr_left (fun x hx => redo d x (hne x hx))
    rw [hh,List.map_id]

def children (n : Nat) (p : Word) := (List.range (n+1)).map (ins p)
def perms : Nat → List Word
  | 0 => [[]]
  | n+1 => (perms n).flatMap (children n)

theorem memPerms (n : Nat) (p : Word) : p ∈ perms n ↔ IsPerm n p := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [perms, IsPerm]
    | cons d q =>
      constructor
      · simp [perms]
      · intro h; have := (h.2 d).mp (by simp); omega
  | succ n ih =>
    rw [perms,List.mem_flatMap]
    constructor
    · rintro ⟨q,hq,hm⟩
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
      exact permIns ((ih q).mp hq) (Nat.le_of_lt_succ (List.mem_range.mp hd))
    · intro hp
      cases p with
      | nil => have := (hp.2 0).mpr (by omega); simp at this
      | cons d q =>
        obtain ⟨p,hp',hd,he⟩ := peel hp
        exact ⟨p,(ih p).mpr hp',List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),he⟩⟩

theorem insInj {p q : Word} {a b : Nat} (h : ins p a = ins q b) : p = q ∧ a = b := by
  obtain ⟨hab,he⟩ := List.cons.inj h
  subst b
  have hh := congrArg (List.map (shrink a)) he
  have comp : shrink a ∘ bump a = id := funext (undo a)
  exact ⟨by simpa [List.map_map,comp] using hh,rfl⟩

theorem permsND (n : Nat) : (perms n).Nodup := by
  induction n with
  | zero => simp [perms]
  | succ n ih =>
    rw [perms]
    generalize perms n = ps at ih ⊢
    induction ps with
    | nil => simp
    | cons p ps inner =>
      obtain ⟨hp,ht⟩ := List.nodup_cons.mp ih
      rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
      refine ⟨mapND (ins p) _ List.nodup_range (fun _ _ _ _ he => (insInj he).2),
        inner ht,?_⟩
      intro x hx y hy he
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨q,hq,hq'⟩ := List.mem_flatMap.mp hy
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hq'
      exact hp ((insInj he).1.symm ▸ hq)

/- Sum terminal weights over just the qualifying permutations. -/
def total (f : Word → Int) : List Word → Int
  | [] => 0
  | p::ps => f p + total f ps

theorem totalAppend (f : Word → Int) (ps qs : List Word) :
    total f (ps ++ qs) = total f ps + total f qs := by
  induction ps <;> simp_all [total,Int.add_assoc]

theorem totalRange (p : Word) (f : Word → Int) (m : Nat) :
    total f ((List.range m).map (ins p)) = sm m (fun d => f (ins p d)) := by
  induction m with
  | zero => simp [total,sm]
  | succ m ih => rw [List.range_succ,List.map_append,totalAppend,ih,sm]; simp [total]

def weight (t : Test) (p : Word) := if Good p then t (state p) else 0

theorem totalChildren (n : Nat) (t : Test) (p : Word) (hp : IsPerm n p) :
    total (weight t) (children n p) = weight (step n t) p := by
  rw [children,totalRange]
  by_cases h : Good p
  · rw [weight, if_pos h,step]
    apply sc
    intro d hd
    have he := insertRule n d p (fun i hi => (hp.2 i).mpr hi) (by omega)
    simp [weight, he,h,stateIns]
  · have hh : weight (step n t) p = 0 := if_neg h
    rw [hh, ← sz (n+1)]
    apply sc
    intro d hd
    have he := insertRule n d p (fun i hi => (hp.2 i).mpr hi) (by omega)
    simp [weight,he,h]

theorem totalStep (n : Nat) (t : Test) (ps : List Word) (h : ∀ p ∈ ps, IsPerm n p) :
    total (weight t) (ps.flatMap (children n)) = total (weight (step n t)) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,totalAppend,totalChildren n t p (h p (by simp)),
      ih (fun q hq => h q (by simp [hq])),total]

theorem countRun (n : Nat) (t : Test) :
    total (weight t) (perms n) = run e n t := by
  induction n generalizing t with
  | zero =>
    have hh : state [] = empty := by funext i; simp [state, empty]
    simp [perms,total,weight,Good,hh,run,e]
  | succ n ih =>
    rw [perms,totalStep n t _ (fun p hp => (memPerms n p).mp hp),ih,run]
    simp [e]

def count (n : Nat) := ((perms n).filter (fun p => decide (Good p))).length

theorem totalOne (ps : List Word) :
    total (weight one) ps = (((ps.filter (fun p => decide (Good p))).length : Nat) : Int) := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    by_cases hp : Good p <;> simp [total,weight,hp,one,ih] <;> omega

theorem counted (n : Nat) : R n 0 = (count n : Int) := by
  rw [R,unit0,F,← countRun,totalOne]
  rfl

/-- The full statement, for every size and every solution of the
    signed triangular recurrence, including the empty permutation. -/
theorem baril_weiner (T : Nat → Nat → Int) (h : Hanna T) (n : Nat) :
    (count n : Int) = (-1 : Int)^n * T n 0 ∧ count n = (T n 0).natAbs := by
  have ht : T n 0 = alt n * (count n : Int) := by
    rw [unique T h n 0 (by omega),U,counted,Nat.sub_zero]
  have ha : (alt n).natAbs = 1 := by
    clear ht
    induction n with
    | zero => simp [alt]
    | succ n ih =>
      have hn : alt (n+1) = -alt n := by simp [alt,Int.pow_succ]
      rw [hn,Int.natAbs_neg]
      exact ih
  constructor
  · change _ = alt n * T n 0
    rw [ht,← Int.mul_assoc,altSq,Int.one_mul]
  · rw [ht,Int.natAbs_mul,ha,Nat.one_mul]
    omega

#print axioms hannaU
#print axioms unique
#print axioms insertRule
#print axioms memPerms
#print axioms permsND
#print axioms counted
#print axioms baril_weiner

end
end A101900
