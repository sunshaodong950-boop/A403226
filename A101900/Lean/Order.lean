import A101900

/-!
Bridge from the insertion convention to ordinary one-line permutations.
Values are numbered 0 through n-1 in increasing order.
-/
namespace A101900
open Classical
noncomputable section

/-- Each inversion y ... x extends to a 231, with y either the first
    or the second member of the triple. -/
def Covered (p : Word) : Prop :=
  ∀ (a : Word) (y : Nat) (b : Word) (x : Nat) (c : Word),
    p = a ++ y :: (b ++ x :: c) → x < y →
      (∃ z ∈ b, y < z) ∨ (∃ z ∈ a, x < z ∧ z < y)

theorem good_iff (p : Word) :
    Good p ↔ ∀ (c : Word) (x : Nat) (b : Word) (y : Nat) (a : Word),
    p = c ++ x :: (b ++ y :: a) → y < x →
      (∃ z ∈ b, z < y) ∨ (∃ z ∈ a, y < z ∧ z < x) := by
  constructor
  · intro h c x b y a hp hy
    rw [hp] at h
    exact (afterHead c _ h).1 b y a rfl hy
  · induction p with
    | nil => intro _; trivial
    | cons x p ih =>
      intro h
      constructor
      · intro b y a he
        exact h [] x b y a (by simp [he])
      · apply ih
        intro c z b y a he
        exact h (x::c) z b y a (by simp [he])

def revRank (n x : Nat) := n-1-x
def turn (n : Nat) (p : Word) := p.reverse.map (revRank n)

theorem rev_lt {n x y : Nat} (hx : x < n) (hy : y < n) :
    revRank n x < revRank n y ↔ y < x := by unfold revRank; omega

theorem turn_mem {n z : Nat} {p : Word} :
    z ∈ turn n p ↔ ∃ t ∈ p, revRank n t = z := by
  simp [turn,List.mem_map]

theorem reverseND (p : Word) (hp : p.Nodup) : p.reverse.Nodup := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hp
    rw [List.reverse_cons,List.Nodup,List.pairwise_append]
    refine ⟨ih ht,by simp,?_⟩
    intro a ha b hb he
    have hbx : b = x := by simpa using hb
    have hm : a ∈ xs := List.mem_reverse.mp ha
    exact hx ((he.trans hbx) ▸ hm)

theorem turn_perm {n : Nat} {p : Word} (hp : IsPerm n p) : IsPerm n (turn n p) := by
  constructor
  · apply mapND _ _ (reverseND p hp.1)
    intro x hx y hy he
    have h1 := (hp.2 x).mp (List.mem_reverse.mp hx)
    have h2 := (hp.2 y).mp (List.mem_reverse.mp hy)
    unfold revRank at he
    omega
  · intro i
    rw [turn_mem]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have := (hp.2 t).mp ht
      unfold revRank; omega
    · intro hi
      exact ⟨revRank n i,(hp.2 _).mpr (by unfold revRank; omega),by unfold revRank; omega⟩

theorem turn_turn {n : Nat} {p : Word} (hp : IsPerm n p) : turn n (turn n p) = p := by
  unfold turn
  rw [← List.map_reverse,List.reverse_reverse,List.map_map]
  have h : p.map (revRank n ∘ revRank n) = p.map id := by
    apply List.map_congr_left
    intro x hx
    have := (hp.2 x).mp hx
    simp only [Function.comp_apply,id,revRank]
    omega
  rw [h,List.map_id]

theorem turn_split (n : Nat) (a : Word) (x : Nat) (b : Word) (y : Nat) (c : Word) :
    turn n (a ++ x :: (b ++ y :: c)) =
      turn n c ++ revRank n y :: (turn n b ++ revRank n x :: turn n a) := by
  simp [turn,List.reverse_append,List.append_assoc]

theorem ordinary {n : Nat} {p : Word} (hp : IsPerm n p) :
    Good p ↔ Covered (turn n p) := by
  rw [good_iff]
  constructor
  · intro h a y b x c he hxy
    have bound (z : Nat) (hz : z ∈ a ++ y :: (b ++ x :: c)) : z < n :=
      ((turn_perm hp).2 z).mp (he.symm ▸ hz)
    have hx := bound x (by simp)
    have hy := bound y (by simp)
    have eqn := congrArg (turn n) he
    rw [turn_turn hp, turn_split] at eqn
    rcases h _ _ _ _ _ eqn ((rev_lt hy hx).mpr hxy) with ⟨z,hz,hz'⟩ | ⟨z,hz,h1,h2⟩
    · obtain ⟨t,ht,rfl⟩ := turn_mem.mp hz
      have hb := bound t (by simp [ht])
      exact Or.inl ⟨t,ht,(rev_lt hb hy).mp hz'⟩
    · obtain ⟨t,ht,rfl⟩ := turn_mem.mp hz
      have hb := bound t (by simp [ht])
      exact Or.inr ⟨t,ht,(rev_lt hb hx).mp h2,(rev_lt hy hb).mp h1⟩
  · intro h c x b y a he hyx
    have bound (z : Nat) (hz : z ∈ c ++ x :: (b ++ y :: a)) : z < n :=
      (hp.2 z).mp (he.symm ▸ hz)
    have hx := bound x (by simp)
    have hy := bound y (by simp)
    have eqn := congrArg (turn n) he
    rw [turn_split] at eqn
    rcases h _ _ _ _ _ eqn ((rev_lt hx hy).mpr hyx) with ⟨z,hz,hz'⟩ | ⟨z,hz,h1,h2⟩
    · obtain ⟨t,ht,rfl⟩ := turn_mem.mp hz
      have hb := bound t (by simp [ht])
      exact Or.inl ⟨t,ht,(rev_lt hy hb).mp hz'⟩
    · obtain ⟨t,ht,rfl⟩ := turn_mem.mp hz
      have hb := bound t (by simp [ht])
      exact Or.inr ⟨t,ht,(rev_lt hb hy).mp h2,(rev_lt hx hb).mp h1⟩

#print axioms ordinary

end
end A101900
