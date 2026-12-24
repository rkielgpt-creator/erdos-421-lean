module

public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Finset.Card
public import Lean.Elab.Tactic.Omega


@[expose] public section

/-! Exact counts of standard monomials in each homogeneous degree for a
principal plane monomial ideal. The count is min(k+1,a+b), the elementary
Hilbert-function calculation needed by the local determinant method. -/

namespace Erdos421
open Finset

def standardPlaneLayer (a b k : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal k).filter (fun xy => ¬(a ≤ xy.1 ∧ b ≤ xy.2))

theorem divisible_plane_layer_card (a b k : ℕ) :
    ((antidiagonal k).filter (fun xy => a ≤ xy.1 ∧ b ≤ xy.2)).card =
      if a + b ≤ k then k - (a + b) + 1 else 0 := by
  by_cases hab : a + b ≤ k
  · rw [if_pos hab]
    calc
      _ = (antidiagonal (k - (a + b))).card := by
        symm
        apply card_bij (fun xy _ => (xy.1 + a, xy.2 + b))
        · intro xy hxy
          have hsum := mem_antidiagonal.mp hxy
          apply mem_filter.mpr
          refine ⟨mem_antidiagonal.mpr ?_, ?_, ?_⟩ <;> dsimp <;> omega
        · intro xy hxy zw hzw heq
          have hx := congrArg Prod.fst heq
          have hy := congrArg Prod.snd heq
          apply Prod.ext <;> dsimp at hx hy ⊢ <;> omega
        · intro xy hxy
          obtain ⟨hsum, ha, hb⟩ := mem_filter.mp hxy
          have hsum' := mem_antidiagonal.mp hsum
          refine ⟨(xy.1 - a, xy.2 - b), mem_antidiagonal.mpr ?_, ?_⟩
          · dsimp
            omega
          · apply Prod.ext <;> dsimp <;> omega
      _ = k - (a + b) + 1 := Finset.Nat.card_antidiagonal _
  · rw [if_neg hab]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro xy hxy
    obtain ⟨hsum, ha, hb⟩ := mem_filter.mp hxy
    have hsum' := mem_antidiagonal.mp hsum
    omega

theorem standard_plane_layer_card (a b k : ℕ) :
    (standardPlaneLayer a b k).card = min (k + 1) (a + b) := by
  have h := card_filter_add_card_filter_not
    (s := antidiagonal k) (fun xy : ℕ × ℕ => a ≤ xy.1 ∧ b ≤ xy.2)
  rw [divisible_plane_layer_card, Finset.Nat.card_antidiagonal] at h
  change ((antidiagonal k).filter (fun xy => ¬(a ≤ xy.1 ∧ b ≤ xy.2))).card = _
  split_ifs at h <;> omega

theorem standard_plane_layer_card_le (a b k : ℕ) :
    (standardPlaneLayer a b k).card ≤ a + b := by
  rw [standard_plane_layer_card]
  exact min_le_right _ _

end Erdos421
