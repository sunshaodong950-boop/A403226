import A101900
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

#print axioms mem_qualifying
#print axioms finset_result

end
end A101900
