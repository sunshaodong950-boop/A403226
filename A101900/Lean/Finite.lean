import Order
import Mathlib.Data.Finset.Card

namespace A101900
open Classical
noncomputable section

/-- A finite set in reverse position and reverse value order. -/
def qualifying (n : ℕ) : Finset Word :=
  ⟨↑((perms n).filter (fun p => decide (Good p))), by
    change ((perms n).filter (fun p => decide (Good p))).Nodup
    exact (permsND n).filter _⟩

theorem mem_qualifying (n : ℕ) (p : Word) :
    p ∈ qualifying n ↔ IsPerm n p ∧ Good p := by
  change p ∈ (perms n).filter (fun q => decide (Good q)) ↔ _
  simp only [List.mem_filter, memPerms, decide_eq_true_eq]

theorem card_qualifying (n : ℕ) : (qualifying n).card = count n := rfl

theorem finset_result (T : ℕ → ℕ → ℤ) (h : Hanna T) (n : ℕ) :
    (qualifying n).card = (T n 0).natAbs := by
  rw [card_qualifying]
  exact (baril_weiner T h n).2

/-- Qualifying permutations in ordinary one-line notation. -/
def solutions (n : ℕ) : Finset Word := (qualifying n).image (turn n)

theorem solutions_spec (n : ℕ) (p : Word) :
    p ∈ solutions n ↔ IsPerm n p ∧ Covered p := by
  rw [solutions, Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨hp,hg⟩ := (mem_qualifying n q).mp hq
    exact ⟨turn_perm hp,(ordinary hp).mp hg⟩
  · rintro ⟨hp,hc⟩
    refine ⟨turn n p,(mem_qualifying _ _).mpr ⟨turn_perm hp,?_⟩,turn_turn hp⟩
    rw [ordinary (turn_perm hp),turn_turn hp]
    exact hc

theorem solutions_card (n : ℕ) : (solutions n).card = count n := by
  rw [solutions,← card_qualifying]
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  have h := congrArg (turn n) he
  rw [turn_turn ((mem_qualifying _ _).mp hp).1,turn_turn ((mem_qualifying _ _).mp hq).1] at h
  exact h

/-- This statement does not depend on how the finite set was generated.
    Its only hypotheses specify Hanna's triangle and the set to count. -/
theorem A101900_theorem (T : ℕ → ℕ → ℤ) (hT : Hanna T) (n : ℕ) (s : Finset Word)
    (hs : ∀ p, p ∈ s ↔ IsPerm n p ∧ Covered p) :
    (s.card : ℤ) = (-1 : ℤ)^n * T n 0 ∧ s.card = (T n 0).natAbs := by
  have he : s = solutions n :=
    Finset.ext (fun p => (hs p).trans (solutions_spec n p).symm)
  rw [he,solutions_card]
  exact baril_weiner T hT n

/-- Existence on both sides and equality for every size. -/
theorem all_sizes :
    Hanna U ∧ ∀ n, (∀ p, p ∈ solutions n ↔ IsPerm n p ∧ Covered p) ∧
      ((solutions n).card : ℤ) = (-1 : ℤ)^n * U n 0 ∧
      (solutions n).card = (U n 0).natAbs :=
  ⟨hannaU,fun n => ⟨solutions_spec n,A101900_theorem U hannaU n _ (solutions_spec n)⟩⟩

#print axioms solutions_spec
#print axioms A101900_theorem
#print axioms all_sizes

end
end A101900
