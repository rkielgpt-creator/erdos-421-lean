module

public import Erdos421.LongGapLimits


@[expose] public section

namespace Erdos421
open Finset Filter Topology

theorem exceptional_exponent_antitone {γ θ : ℝ} (hγθ : γ ≤ θ) {n : ℕ} (hn : 1 ≤ n) :
    Exceptional θ n → Exceptional γ n := by
  intro hθ hγ
  obtain ⟨p, hp, hnp, hpn⟩ := hγ
  apply hθ
  refine ⟨p, hp, hnp, hpn.trans ?_⟩
  have hpow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn) hγθ
  linarith

theorem exceptionalCount_exponent_antitone {γ θ : ℝ} (hγθ : γ ≤ θ) (N : ℕ) :
    exceptionalCount θ N ≤ exceptionalCount γ N := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨hnI, hnE⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnI, exceptional_exponent_antitone hγθ (mem_Icc.mp hnI).1 hnE⟩

theorem jiaBound_mono {γ θ : ℝ} (hγθ : γ ≤ θ) (hJ : JiaBound γ) : JiaBound θ := by
  obtain ⟨B, C, hB, hC, N₀, hN₀, hbound⟩ := hJ
  exact ⟨B, C, hB, hC, N₀, hN₀, fun N hN =>
    (Nat.cast_le.mpr (exceptionalCount_exponent_antitone hγθ N)).trans (hbound N hN)⟩

noncomputable def primesUpperHalf (N : ℕ) : Finset ℕ :=
  (Ioc (N / 2) N).filter Nat.Prime

/-- Cover possible short-interval starts by exceptional starts and short terminal
intervals preceding primes. This supplies a lower bound for the prime count. -/
theorem prime_supply_cover {θ : ℝ} (hθ : 0 ≤ θ) {N K : ℕ}
    (hsmall : (N : ℝ) ^ θ ≤ (N : ℝ) / 4) (hK : (N : ℝ) ^ θ ≤ K) :
    (Ioc (N / 2) (3 * N / 4)).card ≤ exceptionalCount θ N + (primesUpperHalf N).card * K := by
  classical
  have hsub : Ioc (N / 2) (3 * N / 4) ⊆ exceptionalNumbers θ N ∪
      (primesUpperHalf N).biUnion (fun p => Ico (p - K) p) := by
    intro n hn
    obtain ⟨hnlo, hnhi⟩ := mem_Ioc.mp hn
    have hnN : n ≤ N := by omega
    by_cases hE : Exceptional θ n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hnN⟩, hE⟩)
    · have hex : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ θ := by
        simpa only [Exceptional, not_not] using hE
      obtain ⟨p, hp, hnp, hpn⟩ := hex
      have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr hnN) hθ
      have hn4 : 4 * n ≤ 3 * N := by omega
      have hn4' : 4 * (n : ℝ) ≤ 3 * N := by exact_mod_cast hn4
      have hpN : p ≤ N := by
        have : (p : ℝ) ≤ N := by linarith
        exact_mod_cast this
      have hpnK : p ≤ n + K := by
        have : (p : ℝ) ≤ (n : ℝ) + K := by linarith
        exact_mod_cast this
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpN⟩, hp⟩, mem_Ico.mpr ⟨by omega, hnp⟩⟩
  have hcover := (card_le_card hsub).trans (card_union_le _ _)
  have htail : ((primesUpperHalf N).biUnion (fun p => Ico (p - K) p)).card ≤
      (primesUpperHalf N).card * K := by
    calc
      _ ≤ ∑ p ∈ primesUpperHalf N, (Ico (p - K) p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ primesUpperHalf N, K := by
        apply sum_le_sum
        intro p _
        simp only [Nat.card_Ico]
        omega
      _ = _ := by simp
  exact hcover.trans (Nat.add_le_add_left htail _)

/-- A quantitative lower bound, using only the number of exceptional starts. -/
theorem prime_supply_lower_bound {θ : ℝ} (hθ : 0 ≤ θ) {N : ℕ} (hN : 16 ≤ N)
    (hsmall : (N : ℝ) ^ θ ≤ (N : ℝ) / 4)
    (hE : (exceptionalCount θ N : ℝ) ≤ (N : ℝ) / 16) :
    (N : ℝ) ^ (1 - θ) / 16 ≤ (primesUpperHalf N).card := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpowpos := Real.rpow_pos_of_pos hNpos θ
  have hpowone : (1 : ℝ) ≤ (N : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) hθ
  have hceil : (⌈(N : ℝ) ^ θ⌉₊ : ℝ) ≤ 2 * (N : ℝ) ^ θ := (by
    have h : (⌈(N : ℝ)^θ⌉₊ : ℝ) ≤ (N : ℝ)^θ + 1 := by
      exact (Nat.cast_le.mpr (Nat.ceil_le_floor_add_one _)).trans (by push_cast; linarith [Nat.floor_le hpowpos.le])
    linarith)
  have hcover := prime_supply_cover hθ hsmall (Nat.le_ceil ((N : ℝ) ^ θ))
  have hlen : N ≤ 4 * (Ioc (N / 2) (3 * N / 4)).card + 4 := by
    simp only [Nat.card_Ioc]
    omega
  have hlen' : (N : ℝ) ≤ 4 * (Ioc (N / 2) (3 * N / 4)).card + 4 := by exact_mod_cast hlen
  have hc' : ((Ioc (N / 2) (3 * N / 4)).card : ℝ) ≤
      (exceptionalCount θ N : ℝ) + (primesUpperHalf N).card * (⌈(N : ℝ) ^ θ⌉₊ : ℝ) := by
    exact_mod_cast hcover
  have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hπ : (0 : ℝ) ≤ (primesUpperHalf N).card := Nat.cast_nonneg _
  have hmass : (N : ℝ) / 16 ≤ (primesUpperHalf N).card * (N : ℝ) ^ θ := by nlinarith
  have hrpow : (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ = N := by
    rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
  apply (mul_le_mul_iff_right₀ hpowpos).mp
  nlinarith

/-- Jia at any exponent strictly between zero and one gives enough prime supply
for elementary localization arguments; this does not prove the Jia hypothesis. -/
theorem eventually_prime_supply_of_jia {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hJ : JiaBound θ) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - θ) / 16 ≤ (primesUpperHalf N).card := by
  have hpower : Tendsto (fun N : ℕ => (N : ℝ) ^ (θ - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 1 - θ by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    convert h using 1
    funext N
    simp only [Function.comp_apply, neg_sub]
  have hsmall := hpower.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hE := (exceptional_density_zero_of_jia hJ).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  filter_upwards [eventually_ge_atTop 16, hsmall, hE] with N hN hs he
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs' : (N : ℝ) ^ θ ≤ (N : ℝ) / 4 := by
    rw [Real.rpow_sub hNpos, Real.rpow_one] at hs
    have := (div_lt_iff₀ hNpos).mp hs
    linarith
  have he' := (div_lt_iff₀ hNpos).mp he
  exact prime_supply_lower_bound hθ0 hN hs' (by linarith)

end Erdos421
