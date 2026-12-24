module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring


@[expose] public section

namespace Erdos421
open Set Real

/-- The degree-dependent CCDN terms attain their maximum at an endpoint.
Convexity is applied to the logarithm after replacing degree by its reciprocal. -/
theorem degree_term_le_endpoints {a d b N : ℝ} (ha : 0 < a)
    (had : a ≤ d) (hdb : d ≤ b) (hN : 1 ≤ N) (r : ℕ) :
    d ^ r * N ^ (1 / d) ≤
      max (a ^ r * N ^ (1 / a)) (b ^ r * N ^ (1 / b)) := by
  have hd : 0 < d := ha.trans_le had
  have hb : 0 < b := hd.trans_le hdb
  have hlog : 0 ≤ log N := log_nonneg hN
  have hf : ConvexOn ℝ (Ioi 0)
      (fun t : ℝ => (r : ℝ) * (-log t) + log N * t) := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy u v hu hv huv
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy hu hv huv
    simp only [smul_eq_mul] at hc ⊢
    have hm := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    nlinarith
  have hmid : d⁻¹ ∈ Icc b⁻¹ a⁻¹ :=
    ⟨(inv_le_inv₀ hb hd).mpr hdb, (inv_le_inv₀ hd ha).mpr had⟩
  have hm := hf.le_max_of_mem_Icc (inv_pos.mpr hb) (inv_pos.mpr ha) hmid
  have hexp (x : ℝ) (hx : 0 < x) :
      exp ((r : ℝ) * (-log x⁻¹) + log N * x⁻¹) = x ^ r * N ^ (1 / x) := by
    rw [log_inv, neg_neg, exp_add, exp_nat_mul, exp_log hx]
    rw [rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hN)]
    simp only [one_div]
  have hh := Real.exp_le_exp.mpr hm
  rw [Real.exp_monotone.map_max, hexp d hd, hexp b hb, hexp a ha, max_comm] at hh
  exact hh

end Erdos421
