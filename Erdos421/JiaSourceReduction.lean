module

public import Erdos421.JiaDyadicReduction
public import Erdos421.PrimeSupply


@[expose] public section

namespace Erdos421
noncomputable section
open Finset Filter Topology

def openPrimeExceptional (θ : ℝ) (n : ℕ) : Prop :=
  ¬ ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < (n : ℝ) + (n : ℝ) ^ θ

def jiaOpenExceptions (θ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Ioo N (2 * N)).filter (openPrimeExceptional θ)

/-- The prime-existence consequence of Jia's cited short-interval theorem,
with its parameter order and open endpoints explicit. UNPROVED source input.
The published quantitative lower bound for the number of primes is stronger. -/
def JiaShortIntervalBound : Prop :=
  ∃ B₀ : ℝ, ∀ B : ℝ, B₀ ≤ B → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ C : ℝ, 0 < C ∧
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ((jiaOpenExceptions (1 / 20 + δ) N).card : ℝ) ≤
          C * (N : ℝ) * (Real.log N) ^ (-B)

theorem dyadicExceptions_subset_jiaOpen {γ θ : ℝ} (hγθ : γ ≤ θ) (N : ℕ) :
    dyadicExceptionalNumbers θ N ⊆ jiaOpenExceptions γ N := by
  classical
  intro n hn
  obtain ⟨hbox, he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hbox, ?_⟩
  intro hp
  obtain ⟨p, hprime, hnp, hpn⟩ := hp
  apply he
  refine ⟨p, hprime, hnp, hpn.le.trans ?_⟩
  have hx := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by have := (mem_Ioo.mp hbox).1; omega)) hγθ
  linarith

/-- Choose a permitted short-interval exponent below 1/16, weaken the source's
logarithmic exponent to twelve, and preserve the exceptional-set direction. -/
theorem jiaDyadicBound_of_short_intervals (hJ : JiaShortIntervalBound) :
    JiaDyadicBound (1 / 16 : ℝ) := by
  obtain ⟨B₀, hsource⟩ := hJ
  let B := max B₀ 12
  have hB : (12 : ℝ) ≤ B := le_max_right _ _
  obtain ⟨δ₀, hδ₀, hδsource⟩ := hsource B (le_max_left _ _)
  let δ : ℝ := min (δ₀ / 2) (1 / 160)
  have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδsmall : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hγθ : (1 / 20 : ℝ) + δ ≤ 1 / 16 := by
    have := min_le_right (δ₀ / 2) (1 / 160 : ℝ)
    change δ ≤ 1 / 160 at this
    linarith
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ := hδsource δ hδpos hδsmall
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlog.eventually_ge_atTop 1)
  refine ⟨C, hC, max N₀ N₁, hN₀.trans (le_max_left _ _), ?_⟩
  intro N hN
  have hlocal := hbound N ((le_max_left _ _).trans hN)
  have hlogN := hN₁ N ((le_max_right _ _).trans hN)
  have hpow : (Real.log N) ^ (-B) ≤ ((Real.log N) ^ (12 : ℕ))⁻¹ := by
    have he := Real.rpow_le_rpow_of_exponent_le hlogN (show -B ≤ -(12 : ℝ) by linarith)
    have hnonneg : 0 ≤ Real.log N := by linarith
    rw [Real.rpow_neg hnonneg (12 : ℝ)] at he
    have heq := Real.rpow_natCast (Real.log N) 12
    norm_num only [Nat.cast_ofNat] at heq
    rw [heq] at he
    exact he
  have hcount : ((dyadicExceptionalNumbers (1 / 16) N).card : ℝ) ≤
      ((jiaOpenExceptions (1 / 20 + δ) N).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (dyadicExceptions_subset_jiaOpen hγθ N))
  have hmul := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le (Nat.cast_nonneg N))
  exact (hcount.trans hlocal).trans (by simpa only [div_eq_mul_inv] using hmul)

theorem jiaBound_of_short_intervals (hJ : JiaShortIntervalBound) : JiaBound (1 / 16 : ℝ) :=
  jiaBound_of_dyadic (jiaDyadicBound_of_short_intervals hJ)

end
end Erdos421
