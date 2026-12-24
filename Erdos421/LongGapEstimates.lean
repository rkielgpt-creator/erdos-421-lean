module

public import Erdos421.LongGaps
public import Erdos421.Scales
public import Mathlib.NumberTheory.Bertrand


@[expose] public section

namespace Erdos421
open Finset Filter Topology

theorem rpow_lt_of_eighth_power {a b θ : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hab : a < b ^ (8 : ℕ)) (hθ : θ ≤ 1 / 8) : a ^ θ < b := by
  apply lt_of_pow_lt_pow_left₀ 8 hb
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ a) θ 8]
  have h : a ^ (θ * (8 : ℝ)) ≤ a := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le ha (show θ * (8 : ℝ) ≤ 1 by linarith)
  simpa only [Nat.cast_ofNat] using h.trans_lt hab

theorem three_rpow_small {θ : ℝ} (hθ : θ ≤ 1 / 8) : (3 : ℝ) ^ θ < 5 / 4 :=
  rpow_lt_of_eighth_power (by norm_num) (by norm_num) (by norm_num) hθ

theorem four_rpow_small {θ : ℝ} (hθ : θ ≤ 1 / 8) : (4 : ℝ) ^ θ < 4 / 3 :=
  rpow_lt_of_eighth_power (by norm_num) (by norm_num) (by norm_num) hθ

theorem long_gap_prefix_margin {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8)
    {N : ℕ} (hN : 1 ≤ N) {G : PrimeGap} (hlo : N ≤ 4 * G.left) (hhi : G.left ≤ N)
    (hlong : 2 * (G.left : ℝ) ^ θ ≤ G.width)
    {r : ℕ} (hr : r ≤ ⌊(N : ℝ) ^ θ / 4⌋₊) :
    ((G.left + r : ℕ) : ℝ) + ((G.left + r : ℕ) : ℝ) ^ θ < G.right := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hpowpos := Real.rpow_pos_of_pos hNpos θ
  have hpowN : (N : ℝ) ^ θ ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1
      (show θ ≤ (1 : ℝ) by linarith)
  have hr' : (r : ℝ) ≤ (N : ℝ) ^ θ / 4 :=
    (Nat.cast_le.mpr hr).trans (Nat.floor_le (by positivity))
  have hpN : (G.left : ℝ) ≤ N := Nat.cast_le.mpr hhi
  have hn3 : ((G.left + r : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by push_cast; linarith
  have hnPow := Real.rpow_le_rpow (Nat.cast_nonneg (G.left + r)) hn3 hθ0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hNpos.le] at hnPow
  have hthree := mul_lt_mul_of_pos_right (three_rpow_small hθ) hpowpos
  have hpPos : (0 : ℝ) < G.left := Nat.cast_pos.mpr G.left_prime.pos
  have hpPowPos := Real.rpow_pos_of_pos hpPos θ
  have hN4 : (N : ℝ) ≤ 4 * (G.left : ℝ) := by exact_mod_cast hlo
  have hN4Pow := Real.rpow_le_rpow hNpos.le hN4 hθ0
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hpPos.le] at hN4Pow
  have hfour := mul_lt_mul_of_pos_right (four_rpow_small hθ) hpPowPos
  dsimp only [PrimeGap.width] at hlong
  push_cast at hnPow ⊢
  linarith

theorem long_gap_prefix_count {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8)
    (S : Finset PrimeGap) {N : ℕ} (hN : 1 ≤ N)
    (hlo : ∀ G ∈ S, N ≤ 4 * G.left) (hhi : ∀ G ∈ S, G.left ≤ N)
    (hlong : ∀ G ∈ S, 2 * (G.left : ℝ) ^ θ ≤ G.width) :
    S.card * ⌊(N : ℝ) ^ θ / 4⌋₊ ≤ exceptionalCount θ (3 * N) := by
  apply gap_count_from_exceptional_prefixes
  · intro G hG
    have hpowN : (N : ℝ) ^ θ ≤ N := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ N by exact_mod_cast hN) (show θ ≤ (1 : ℝ) by linarith)
    have hf := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) ^ θ / 4 by positivity)
    have hfloor : ⌊(N : ℝ) ^ θ / 4⌋₊ ≤ N := by
      have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have : (⌊(N : ℝ) ^ θ / 4⌋₊ : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have := hhi G hG
    omega
  · intro G hG r _ hr
    exact long_gap_prefix_margin hθ0 hθ hN (hlo G hG) (hhi G hG) (hlong G hG) hr

theorem long_gap_count_scaled {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8)
    (S : Finset PrimeGap) {N : ℕ} (hN : 1 ≤ N) (hlarge : 8 ≤ (N : ℝ) ^ θ)
    (hlo : ∀ G ∈ S, N ≤ 4 * G.left) (hhi : ∀ G ∈ S, G.left ≤ N)
    (hlong : ∀ G ∈ S, 2 * (G.left : ℝ) ^ θ ≤ G.width) :
    (S.card : ℝ) * (N : ℝ) ^ θ ≤ 8 * exceptionalCount θ (3 * N) := by
  have hcount := long_gap_prefix_count hθ0 hθ S hN hlo hhi hlong
  have hcount' : (S.card : ℝ) * ⌊(N : ℝ) ^ θ / 4⌋₊ ≤ exceptionalCount θ (3 * N) :=
    by exact_mod_cast hcount
  have hf := Nat.lt_floor_add_one ((N : ℝ) ^ θ / 4)
  have hfloor : (N : ℝ) ^ θ / 8 ≤ ⌊(N : ℝ) ^ θ / 4⌋₊ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg S.card)
  linarith

theorem long_gap_mass_from_exceptional {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1 / 8)
    (S : Finset PrimeGap) {N : ℕ} (hN : 1 ≤ N) (hlarge : 8 ≤ (N : ℝ) ^ θ)
    (hlo : ∀ G ∈ S, N ≤ 4 * G.left) (hhi : ∀ G ∈ S, G.left ≤ N)
    (hlong : ∀ G ∈ S, 2 * (G.left : ℝ) ^ θ ≤ G.width) :
    gapMass S N ≤ exceptionalCount θ N + 16 * exceptionalCount θ (3 * N) := by
  have hmass := gap_mass_le_exceptional_add_ceiling hθ0 S N
  have hcount := long_gap_count_scaled hθ0 hθ S hN hlarge hlo hhi hlong
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (N : ℝ) ^ θ by positivity)
  have hceil : (⌈(N : ℝ) ^ θ⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ θ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg S.card)
  have hmass' : (gapMass S N : ℝ) ≤ (exceptionalCount θ N : ℝ) +
      (S.card : ℝ) * ⌈(N : ℝ) ^ θ⌉₊ := by exact_mod_cast hmass
  have : (gapMass S N : ℝ) ≤ (exceptionalCount θ N : ℝ) +
      16 * exceptionalCount θ (3 * N) := by linarith
  exact_mod_cast this

theorem PrimeGap.right_le_two_mul_left (G : PrimeGap) : G.right ≤ 2 * G.left := by
  obtain ⟨p, hp, hleft, hright⟩ := Nat.exists_prime_lt_and_le_two_mul G.left G.left_prime.ne_zero
  have hGp : G.right ≤ p := by
    by_contra h
    exact G.no_prime p hleft (by omega) hp
  exact hGp.trans hright

theorem gap_meeting_shell_left_bounds {G : PrimeGap} {N n : ℕ}
    (hn : n ∈ Ioc (N / 2) N) (hG : G.Contains n) : N ≤ 4 * G.left ∧ G.left ≤ N := by
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
  have hB := G.right_le_two_mul_left
  have := hG.1
  have := hG.2
  omega

end Erdos421
