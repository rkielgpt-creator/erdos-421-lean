module

public import Mathlib.Data.Set.Lattice
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith


@[expose] public section

namespace Erdos421

def finalKept (K : ℕ → Set ℕ) : Set ℕ := {n | ∀ t, n ∈ K t}

/-- Generic stability theorem for a monotone deletion process.
    The construction must separately establish the local deletion hypothesis. -/
theorem stable_below_cutoff {K : ℕ → Set ℕ} {cutoff : ℕ → ℝ}
    (hmono : Antitone K) (hcutoff : Monotone cutoff)
    (hlocal : ∀ t n : ℕ, (n : ℝ) < cutoff t → n ∈ K t → n ∈ K (t + 1))
    {t n : ℕ} (hn : (n : ℝ) < cutoff t) :
    n ∈ K t ↔ n ∈ finalKept K := by
  constructor
  · intro hnt u
    by_cases hut : u ≤ t
    · exact hmono hut hnt
    · have htu : t ≤ u := by omega
      clear hut
      induction u, htu using Nat.le_induction with
      | base => exact hnt
      | succ u htu ih =>
        exact hlocal u n (hn.trans_le (hcutoff htu)) ih
  · intro hnfinal
    exact hnfinal t

/-- Both kept endpoints of a low region survive once the cutoff has passed them. -/
theorem low_endpoints_permanent {K : ℕ → Set ℕ} {cutoff : ℕ → ℝ}
    (hmono : Antitone K) (hcutoff : Monotone cutoff)
    (hlocal : ∀ t n : ℕ, (n : ℝ) < cutoff t → n ∈ K t → n ∈ K (t + 1))
    {t a b : ℕ} (hab : a ≤ b) (ha : a ∈ K t) (hb : b ∈ K t)
    (hbelow : (b : ℝ) < cutoff t) : a ∈ finalKept K ∧ b ∈ finalKept K := by
  constructor
  · apply (stable_below_cutoff hmono hcutoff hlocal _).mp ha
    exact (Nat.cast_le.mpr hab).trans_lt hbelow
  · exact (stable_below_cutoff hmono hcutoff hlocal hbelow).mp hb

end Erdos421
