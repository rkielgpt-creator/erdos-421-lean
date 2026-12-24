module

public import Erdos421.LocalDeterminants
public import Erdos421.PlaneHilbertFunction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring


@[expose] public section

/-! Degree-weight lower bounds with bounded multiplicity, and their use in
local determinant divisibility. The standard plane monomials of an ideal
(X^a Y^b) have at most a+b representatives at every weight. -/

namespace Erdos421
noncomputable section
open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem bounded_weight_sum_lower_bound (w r : ι → ℕ) (d : ℕ) (hd : 0 < d)
    (hr : ∀ i, r i < d) (hinj : Function.Injective (fun i => (w i, r i))) :
    (Fintype.card ι) ^ 2 ≤ 2 * d * (∑ i, w i) + 3 * d * Fintype.card ι := by
  classical
  let code : ι → ℕ := fun i => d * w i + r i
  have hcode : Function.Injective code := by
    intro i j hij
    apply hinj
    apply Prod.ext
    · have h := congrArg (fun n => n / d) hij
      simpa only [code, Nat.mul_add_div hd, Nat.div_eq_of_lt (hr i),
        Nat.div_eq_of_lt (hr j), Nat.add_zero] using h
    · have h := congrArg (fun n => n % d) hij
      simpa only [code, Nat.mul_add_mod, Nat.mod_eq_of_lt (hr i),
        Nat.mod_eq_of_lt (hr j)] using h
  have hlo := Nat.mul_le_mul_right 2 (sum_distinct_naturals_lower_bound code hcode)
  rw [sum_range_id_mul_two] at hlo
  have hhi : (∑ i, code i) ≤ d * (∑ i, w i) + d * Fintype.card ι := by
    dsimp [code]
    rw [sum_add_distrib, ← mul_sum]
    apply Nat.add_le_add_left
    simpa only [sum_const, card_univ, smul_eq_mul, Nat.mul_comm] using
      (sum_le_sum (s := univ) (fun i _ => (hr i).le))
  have hsq : Fintype.card ι * (Fintype.card ι - 1) + Fintype.card ι =
      (Fintype.card ι) ^ 2 := by
    cases Fintype.card ι <;> simp [Nat.succ_eq_add_one, pow_two]
    ring
  have hdcard := Nat.mul_le_mul_right (Fintype.card ι) hd
  nlinarith

omit [DecidableEq ι] in
theorem standard_plane_weight_sum_lower_bound (a b : ℕ) (hab : 0 < a + b)
    (e : ι → ℕ × ℕ) (he : Function.Injective e)
    (hs : ∀ i, ¬(a ≤ (e i).1 ∧ b ≤ (e i).2)) :
    (Fintype.card ι) ^ 2 ≤
      2 * (a + b) * (∑ i, ((e i).1 + (e i).2)) + 3 * (a + b) * Fintype.card ι := by
  let w : ι → ℕ := fun i => (e i).1 + (e i).2
  let r : ι → ℕ := fun i => if (e i).1 < a then (e i).1 else a + (e i).2
  apply bounded_weight_sum_lower_bound w r (a + b) hab
  · intro i
    have h := hs i
    dsimp [r]
    split_ifs <;> omega
  · intro i j hij
    have hw := congrArg Prod.fst hij
    have hr := congrArg Prod.snd hij
    dsimp [w, r] at hw hr
    apply he
    apply Prod.ext
    all_goals
      split_ifs at hr <;> omega

theorem standard_plane_generator_divisibility {R : Type*} [CommRing R] [Fintype κ]
    (A : Matrix ι κ R) (B : Matrix κ ι R) (p : R)
    (a b : ℕ) (hab : 0 < a + b) (e : κ → ℕ × ℕ) (he : Function.Injective e)
    (hs : ∀ j, ¬(a ≤ (e j).1 ∧ b ≤ (e j).2))
    (hcol : ∀ i j, p ^ ((e j).1 + (e j).2) ∣ A i j)
    (E : ℕ) (hE : 2 * (a + b) * E + 3 * (a + b) * Fintype.card ι ≤
      (Fintype.card ι) ^ 2) : p ^ E ∣ (A * B).det := by
  apply determinant_weighted_generators A B p (fun j => (e j).1 + (e j).2) E hcol
  intro f hf
  have h := standard_plane_weight_sum_lower_bound a b hab
    (fun i => e (f i)) (he.comp hf) (fun i => hs (f i))
  nlinarith

end
end Erdos421
