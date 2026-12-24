module

public import Erdos421.Core


@[expose] public section

namespace Erdos421
open Finset

/-- Half-open index convention: factors with u ≤ i < v. -/
def segment (d : ℕ → ℕ) (u v : ℕ) : ℕ := ∏ i ∈ Ico u v, d i

theorem segment_pos {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (u v : ℕ) :
    0 < segment d u v := Finset.prod_pos (fun i _ => hd i)

theorem segment_gt_one {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i)
    {u v : ℕ} (huv : u < v) : 1 < segment d u v := by
  have := Finset.prod_lt_prod_of_nonempty₀
    (f := fun _ : ℕ => (1 : ℕ)) (g := d)
    (fun _ _ => Nat.zero_lt_one) (fun i _ => by change 1 < d i; have := hd i; omega)
    (Finset.nonempty_Ico.mpr huv)
  simpa [segment] using this

theorem segment_one_le {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i) (u v : ℕ) :
    1 ≤ segment d u v :=
  segment_pos (fun i => by have := hd i; omega) u v

theorem segment_append (d : ℕ → ℕ) {u v w : ℕ} (huv : u ≤ v) (hvw : v ≤ w) :
    segment d u v * segment d v w = segment d u w :=
  Finset.prod_Ico_consecutive d huv hvw

/-- Strict containment of index intervals strictly increases the product. -/
theorem segment_strict_containment {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i)
    {u v a b : ℕ} (huv : u ≤ v) (hav : a ≤ u) (hvb : v ≤ b)
    (hproper : a < u ∨ v < b) : segment d u v < segment d a b := by
  have hsplit : segment d a b =
      segment d a u * segment d u v * segment d v b := by
    rw [segment_append d hav huv, segment_append d (hav.trans huv) hvb]
  have hl := segment_one_le hd a u
  have hr := segment_one_le hd v b
  have hm := segment_pos (d := d) (fun i => by have := hd i; omega) u v
  rw [hsplit]
  rcases hproper with h | h
  · have hstrict := segment_gt_one hd h
    calc
      segment d u v < segment d a u * segment d u v := by nlinarith
      _ ≤ segment d a u * segment d u v * segment d v b :=
        by simpa using Nat.mul_le_mul_left (segment d a u * segment d u v) hr
  · have hstrict := segment_gt_one hd h
    have hlm : segment d u v ≤ segment d a u * segment d u v := by nlinarith
    have hlmpos : 0 < segment d a u * segment d u v := lt_of_lt_of_le hm hlm
    calc
      segment d u v ≤ segment d a u * segment d u v := hlm
      _ < segment d a u * segment d u v * segment d v b :=
        by simpa using Nat.mul_lt_mul_of_pos_left hstrict hlmpos

private theorem cancellation_ordered {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i)
    {u v a b : ℕ} (huv : u < v) (hab : a < b) (hua : u ≤ a)
    (hne : (u, v) ≠ (a, b)) (heq : segment d u v = segment d a b) :
    ∃ r s t w, r < s ∧ s ≤ t ∧ t < w ∧ segment d r s = segment d t w := by
  have hua' : u < a := by
    by_contra h
    have hueq : u = a := by omega
    subst a
    have hvb : v ≠ b := by intro hvb; exact hne (by simp [hvb])
    rcases lt_or_gt_of_ne hvb with h | h
    · have := segment_strict_containment hd huv.le le_rfl h.le (Or.inr h)
      omega
    · have := segment_strict_containment hd hab.le le_rfl h.le (Or.inr h)
      omega
  have hvb : v < b := by
    by_contra h
    have := segment_strict_containment (u := a) (v := b) (a := u) (b := v)
      hd hab.le hua (by omega) (Or.inl hua')
    omega
  by_cases hva : v ≤ a
  · exact ⟨u, v, a, b, huv, hva, hab, heq⟩
  · have hav : a < v := by omega
    refine ⟨u, a, v, b, hua', hav.le, hvb, ?_⟩
    have hleft := segment_append d hua hav.le
    have hright := segment_append d hav.le hvb.le
    have hcommon := segment_pos (d := d) (fun i => by have := hd i; omega) a v
    apply Nat.eq_of_mul_eq_mul_right hcommon
    calc
      segment d u a * segment d a v = segment d u v := hleft
      _ = segment d a b := heq
      _ = segment d a v * segment d v b := hright.symm
      _ = segment d v b * segment d a v := Nat.mul_comm _ _

/-- Manuscript: cancel any distinct colliding intervals to separated nonempty intervals. -/
theorem cancellation_to_disjoint {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i)
    {u v a b : ℕ} (huv : u < v) (hab : a < b)
    (hne : (u, v) ≠ (a, b)) (heq : segment d u v = segment d a b) :
    ∃ r s t w, r < s ∧ s ≤ t ∧ t < w ∧ segment d r s = segment d t w := by
  rcases le_total u a with h | h
  · exact cancellation_ordered hd huv hab h hne heq
  · exact cancellation_ordered hd hab huv h (Ne.symm hne) heq.symm

def NoDisjointCollisions (d : ℕ → ℕ) : Prop :=
  ∀ u v a b, u < v → v ≤ a → a < b → segment d u v ≠ segment d a b

/-- Eliminating separated collisions is sufficient for the requested Icc product injectivity. -/
theorem consecutive_products_injective {d : ℕ → ℕ} (hd : ∀ i, 2 ≤ d i)
    (hfree : NoDisjointCollisions d) :
    {uv : ℕ × ℕ | uv.1 ≤ uv.2}.InjOn
      (fun uv => ∏ i ∈ Finset.Icc uv.1 uv.2, d i) := by
  intro ⟨u, v⟩ huv ⟨a, b⟩ hab heq
  change u ≤ v at huv
  change a ≤ b at hab
  by_contra hne
  have hne' : (u, v + 1) ≠ (a, b + 1) := by
    intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply hne
    simp only [Prod.mk.injEq] at *
    constructor <;> omega
  have heq' : segment d u (v + 1) = segment d a (b + 1) := by
    have hI (u v : ℕ) : Ico u (v+1) = Icc u v := by ext n; simp
    simpa only [segment, hI] using heq
  obtain ⟨r, s, t, w, hrs, hst, htw, hprod⟩ :=
    cancellation_to_disjoint hd (by omega) (by omega) hne' heq'
  exact hfree r s t w hrs hst htw hprod

end Erdos421
