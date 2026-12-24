module

public import Erdos421.FinalCollisions
public import Erdos421.Statement
public import Mathlib.Data.Nat.Nth


@[expose] public section

namespace Erdos421
open Finset Filter Topology

theorem densityOne_infinite {A : Set ℕ} (hdensity : DensityOne A) : A.Infinite := by
  classical
  by_contra h
  have hfinite : A.Finite := Set.not_infinite.mp h
  let M := hfinite.toFinset.card
  have hcount : ∀ N, countingFunction A N ≤ M := by
    intro N
    apply Finset.card_le_card
    intro n hn
    exact hfinite.mem_toFinset.mpr (mem_filter.mp hn).2
  have hhalf : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) < (countingFunction A N : ℝ) / N :=
    hdensity.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hhalf
  let N := N₀ + 2 * M + 1
  have hNpos : 0 < N := by omega
  have hNlarge : 2 * M < N := by omega
  have hratio := hN₀ N (by omega)
  have hprod := (lt_div_iff₀ (Nat.cast_pos.mpr hNpos)).mp hratio
  have hc : (countingFunction A N : ℝ) ≤ M := Nat.cast_le.mpr (hcount N)
  have hNlarge' : (2 : ℝ) * M < N := by exact_mod_cast hNlarge
  linarith

theorem sequence_interval_is_block {d : ℕ → ℕ} (hmono : StrictMono d)
    {u v : ℕ} (huv : u < v) : IsBlock (Set.range d) ((Ico u v).image d) := by
  refine ⟨⟨d u, mem_image.mpr ⟨u, mem_Ico.mpr ⟨le_rfl, huv⟩, rfl⟩⟩, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    exact ⟨i, rfl⟩
  · intro a ha b hb n hn han hnb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
    obtain ⟨k, rfl⟩ := hn
    have hik := hmono.le_iff_le.mp han
    have hkj := hmono.le_iff_le.mp hnb
    exact mem_image.mpr ⟨k, mem_Ico.mpr
      ⟨(mem_Ico.mp hi).1.trans hik, hkj.trans_lt (mem_Ico.mp hj).2⟩, rfl⟩

theorem sequence_interval_product {d : ℕ → ℕ} (hmono : StrictMono d) (u v : ℕ) :
    product ((Ico u v).image d) = segment d u v := by
  unfold product segment
  exact Finset.prod_image (fun _ _ _ _ h => hmono.injective h)

theorem sequence_intervals_below {d : ℕ → ℕ} (hmono : StrictMono d)
    {u v a b : ℕ} (hva : v ≤ a) : Below ((Ico u v).image d) ((Ico a b).image d) := by
  intro n hn m hm
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
  exact hmono ((mem_Ico.mp hi).2.trans_le (hva.trans (mem_Ico.mp hj).1))

theorem no_disjoint_collisions_of_blocks {d : ℕ → ℕ} (hmono : StrictMono d)
    (hfree : ∀ B₁ B₂, IsBlock (Set.range d) B₁ → IsBlock (Set.range d) B₂ →
      Below B₁ B₂ → product B₁ ≠ product B₂) : NoDisjointCollisions d := by
  intro u v a b huv hva hab heq
  apply hfree _ _ (sequence_interval_is_block hmono huv)
    (sequence_interval_is_block hmono hab) (sequence_intervals_below hmono hva)
  simpa only [sequence_interval_product hmono] using heq

/-- A reduction with exactly the remaining construction hypotheses: elementary
scale conditions and density of the explicitly defined final set. -/
theorem main_of_sweep_density (P : SweepParameters) (hP : LocalScales P)
    (hdensity : DensityOne (sweepFinal P)) : MainStatement := by
  classical
  have hinfinite := densityOne_infinite hdensity
  let d := Nat.nth (fun n => n ∈ sweepFinal P)
  have hrange : Set.range d = sweepFinal P := Nat.range_nth_of_infinite hinfinite
  have hmono : StrictMono d := Nat.nth_strictMono hinfinite
  have hd0 : d 0 ∈ sweepFinal P := by rw [← hrange]; exact ⟨0, rfl⟩
  have hmin : 2 ≤ d 0 := by
    have := final_kept_above_start P hd0
    have := hP.start_three
    omega
  apply main_of_sequence d hmono hmin (by simpa only [hrange] using hdensity)
  apply no_disjoint_collisions_of_blocks hmono
  intro B₁ B₂ hB₁ hB₂ hbelow
  rw [hrange] at hB₁ hB₂
  exact sweepFinal_no_block_collision P hP hB₁ hB₂ hbelow

end Erdos421
