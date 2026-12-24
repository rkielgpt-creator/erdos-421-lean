module

public import Erdos421.CertificateStructure


@[expose] public section

namespace Erdos421
open Finset Filter Topology

theorem log_199_over_100_lower : (2 / 3 : ℝ) ≤ Real.log (199 / 100 : ℝ) := by
  have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)
  norm_num at h
  have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < (7 / 5 : ℝ) ^ 2)
    (by norm_num : (7 / 5 : ℝ) ^ 2 ≤ 199 / 100)
  rw [Real.log_pow] at hmono
  norm_num at hmono
  linarith

/-- Logarithmic scale bound with the manuscript's constant `1.5`. -/
theorem collision_scale_bound {B : Finset ℕ} {c d x : ℕ} (hx : 1 ≤ x)
    (hB : ∀ n ∈ B, n ≤ x) (hstrong : (199 / 100 : ℝ) * x ≤ c)
    (heq : product B = product (Icc c d)) :
    ((d + 1 - c : ℕ) : ℝ) ≤ (3 / 2 : ℝ) *
      ((B.card : ℝ) - ((d + 1 - c : ℕ) : ℝ)) * Real.log x := by
  have hxp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hcp : (0 : ℝ) < c := lt_of_lt_of_le (by positivity) hstrong
  have hprod : c ^ (Icc c d).card ≤ x ^ B.card := by
    exact (pow_le_product (fun n (hn : n ∈ Icc c d) => (mem_Icc.mp hn).1)).trans
      (heq ▸ product_le_pow hB)
  have hprod' : (c : ℝ) ^ (Icc c d).card ≤ (x : ℝ) ^ B.card := by exact_mod_cast hprod
  have hlog := Real.log_le_log (pow_pos hcp _) hprod'
  rw [Real.log_pow, Real.log_pow, Nat.card_Icc] at hlog
  have hc := Real.log_le_log (show (0 : ℝ) < (199 / 100 : ℝ) * x by positivity) hstrong
  rw [Real.log_mul (by norm_num : (199 / 100 : ℝ) ≠ 0) hxp.ne'] at hc
  have hm : (0 : ℝ) ≤ (d + 1 - c : ℕ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left (log_199_over_100_lower.trans
    (show Real.log (199 / 100 : ℝ) ≤ Real.log c - Real.log x by linarith)) hm
  nlinarith

/-- Actual type II lower blocks satisfy the logarithmic scale bound whenever
they contain a prime and the upper interval is short. -/
theorem certificate_scale_bound (P : SweepParameters) (hP : LocalScales P)
    {B : Finset ℕ} (hB : IsBlock (sweepFinal P) B) {c d : ℕ} (hcd : c ≤ d)
    (hbelow : Below B (Icc c d)) (heq : product B = product (Icc c d))
    (hprime : ∃ p ∈ B, p.Prime) (hshort : ((d + 1 - c : ℕ) : ℝ) ≤ P.gapScale d) :
    ((d + 1 - c : ℕ) : ℝ) ≤ (3 / 2 : ℝ) *
      ((B.card : ℝ) - ((d + 1 - c : ℕ) : ℝ)) * Real.log (B.max' hB.1) := by
  have hstrong := certificate_prime_crossing_strong P hP hB hcd hbelow heq hprime hshort
  have hstart := final_kept_above_start P (hB.2.1 _ (B.max'_mem hB.1))
  have h1 : 1 ≤ B.max' hB.1 := by have := hP.start_three; omega
  exact collision_scale_bound h1 (fun n hn => B.le_max' _ hn) hstrong.le heq

end Erdos421
