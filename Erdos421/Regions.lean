module

public import Erdos421.Core
public import Mathlib.Data.Nat.Prime.Infinite


@[expose] public section

/-!
Prime-bounded deleted intervals and the geometric part of the upper-block lemma.
The family may be infinite, so the same statements apply to finite sweep states
and to a final family once its endpoint and covering invariants are established.
-/

namespace Erdos421
open Finset

structure PrimeRegion where
  left : ℕ
  right : ℕ
  left_prime : left.Prime
  right_prime : right.Prime
  ordered : left < right

def PrimeRegion.Contains (R : PrimeRegion) (n : ℕ) : Prop :=
  R.left < n ∧ n < R.right

structure PrimeGap extends PrimeRegion where
  no_prime : ∀ n, left < n → n < right → ¬ n.Prime

def PrimeGap.Contains (G : PrimeGap) (n : ℕ) : Prop := G.toPrimeRegion.Contains n

def regionKept (n₀ : ℕ) (S : Set PrimeRegion) : Set ℕ :=
  {n | n₀ ≤ n ∧ ∀ R ∈ S, ¬ R.Contains n}

def EndpointsKept (n₀ : ℕ) (S : Set PrimeRegion) : Prop :=
  ∀ R ∈ S, R.left ∈ regionKept n₀ S ∧ R.right ∈ regionKept n₀ S

def PrimeGap.Intact (G : PrimeGap) (A : Set ℕ) : Prop :=
  ∀ n, G.Contains n → n ∈ A

theorem primes_not_consecutive {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3 : 3 ≤ p) (hpq : p < q) : p + 1 < q := by
  have := hp.eq_two_or_odd
  have := hq.eq_two_or_odd
  omega

/-- A prime-bounded interval cannot cut partway through an ordinary prime gap. -/
theorem region_covers_gap_of_meets {R : PrimeRegion} {G : PrimeGap} {n : ℕ}
    (hR : R.Contains n) (hG : G.Contains n) :
    R.left ≤ G.left ∧ G.right ≤ R.right := by
  constructor
  · by_contra h
    exact G.no_prime R.left (by omega)
      (lt_trans hR.1 hG.2) R.left_prime
  · by_contra h
    exact G.no_prime R.right (lt_trans hG.1 hR.2)
      (by omega) R.right_prime

theorem PrimeRegion.ext_endpoints {R Q : PrimeRegion}
    (hl : R.left = Q.left) (hr : R.right = Q.right) : R = Q := by
  cases R
  cases Q
  cases hl
  cases hr
  rfl

theorem PrimeGap.ext_endpoints {G H : PrimeGap}
    (hl : G.left = H.left) (hr : G.right = H.right) : G = H := by
  cases G with
  | mk R hR =>
    cases H with
    | mk Q hQ =>
      have h := PrimeRegion.ext_endpoints hl hr
      cases h
      rfl

/-- The selected gap is unique even if several certificates exist at one stage. -/
theorem PrimeGap.eq_of_common_point {G H : PrimeGap} {n : ℕ}
    (hG : G.Contains n) (hH : H.Contains n) : G = H := by
  have hGH := region_covers_gap_of_meets hG hH
  have hHG := region_covers_gap_of_meets hH hG
  exact PrimeGap.ext_endpoints (le_antisymm hGH.1 hHG.1) (le_antisymm hHG.2 hGH.2)

theorem gap_all_or_nothing {n₀ : ℕ} {S : Set PrimeRegion} {G : PrimeGap}
    (hstart : n₀ ≤ G.left) {n : ℕ} (hn : G.Contains n)
    (hkept : n ∈ regionKept n₀ S) : G.Intact (regionKept n₀ S) := by
  intro m hm
  refine ⟨by have := hm.1; omega, ?_⟩
  intro R hR hRm
  obtain ⟨hl, hr⟩ := region_covers_gap_of_meets hRm hm
  exact hkept.2 R hR ⟨lt_of_le_of_lt hl hn.1, lt_of_lt_of_le hn.2 hr⟩

/-- Intact gaps above the initial cutoff have both endpoints kept. -/
theorem intact_gap_endpoints {n₀ : ℕ} {S : Set PrimeRegion} {G : PrimeGap}
    (h3 : 3 ≤ n₀) (hstart : n₀ ≤ G.left)
    (hintact : G.Intact (regionKept n₀ S)) :
    G.left ∈ regionKept n₀ S ∧ G.right ∈ regionKept n₀ S := by
  have hgap := primes_not_consecutive G.left_prime G.right_prime
    (h3.trans hstart) G.ordered
  constructor
  · refine ⟨hstart, ?_⟩
    intro R hR hdel
    have hk := hintact (G.left + 1) ⟨by omega, hgap⟩
    have hright : R.right = G.left + 1 := by
      have hnot := hk.2 R hR
      change ¬ (R.left < G.left + 1 ∧ G.left + 1 < R.right) at hnot
      have := hdel.1
      have := hdel.2
      omega
    have := primes_not_consecutive G.left_prime R.right_prime
      (h3.trans hstart) hdel.2
    omega
  · refine ⟨le_trans hstart (Nat.le_of_lt G.ordered), ?_⟩
    intro R hR hdel
    have hk := hintact (G.right - 1) ⟨by omega, by omega⟩
    have hleft : R.left = G.right - 1 := by
      have hnot := hk.2 R hR
      change ¬ (R.left < G.right - 1 ∧ G.right - 1 < R.right) at hnot
      have := hdel.1
      have := hdel.2
      omega
    have := primes_not_consecutive R.left_prime G.right_prime
      (by omega) hdel.1
    omega

/-- A region meeting a kept block's span has both bounding primes in the block. -/
theorem region_endpoints_in_block {n₀ : ℕ} {S : Set PrimeRegion}
    (hends : EndpointsKept n₀ S) {B : Finset ℕ}
    (hB : IsBlock (regionKept n₀ S) B) {a b n : ℕ}
    (ha : a ∈ B) (hb : b ∈ B) (han : a ≤ n) (hnb : n ≤ b)
    {R : PrimeRegion} (hR : R ∈ S) (hn : R.Contains n) :
    R.left ∈ B ∧ R.right ∈ B := by
  have hka := hB.2.1 a ha
  have hkb := hB.2.1 b hb
  have hl : a ≤ R.left := by
    have := hka.2 R hR
    change ¬ (R.left < a ∧ a < R.right) at this
    have := hn.2
    omega
  have hr : R.right ≤ b := by
    have := hkb.2 R hR
    change ¬ (R.left < b ∧ b < R.right) at this
    have := hn.1
    omega
  exact ⟨hB.2.2 a ha b hb R.left (hends R hR).1 hl (by have := hn.1; omega),
    hB.2.2 a ha b hb R.right (hends R hR).2 (by have := hn.2; omega) hr⟩

/-- A block without prime elements contains every integer between its endpoints. -/
theorem prime_free_block_interval {n₀ : ℕ} {S : Set PrimeRegion}
    (hends : EndpointsKept n₀ S) {B : Finset ℕ}
    (hB : IsBlock (regionKept n₀ S) B) (hfree : ∀ p ∈ B, ¬ p.Prime)
    {a b n : ℕ} (ha : a ∈ B) (hb : b ∈ B) (han : a ≤ n) (hnb : n ≤ b) :
    n ∈ B := by
  apply hB.2.2 a ha b hb n _ han hnb
  refine ⟨le_trans (hB.2.1 a ha).1 han, ?_⟩
  intro R hR hn
  exact hfree R.left
    (region_endpoints_in_block hends hB ha hb han hnb hR hn).1 R.left_prime

theorem prime_free_block_eq_Icc {n₀ : ℕ} {S : Set PrimeRegion}
    (hends : EndpointsKept n₀ S) {B : Finset ℕ}
    (hB : IsBlock (regionKept n₀ S) B) (hfree : ∀ p ∈ B, ¬ p.Prime) :
    B = Icc (B.min' hB.1) (B.max' hB.1) := by
  ext n
  constructor
  · intro hn
    exact mem_Icc.mpr ⟨B.min'_le n hn, B.le_max' n hn⟩
  · intro hn
    exact prime_free_block_interval hends hB hfree (B.min'_mem hB.1)
      (B.max'_mem hB.1) (mem_Icc.mp hn).1 (mem_Icc.mp hn).2

/-- The geometric conclusion of the manuscript's upper-block lemma. -/
theorem collision_upper_is_interval {n₀ : ℕ} {S : Set PrimeRegion}
    (hends : EndpointsKept n₀ S) {B₁ B₂ : Finset ℕ}
    (hB₂ : IsBlock (regionKept n₀ S) B₂) (hpos : ∀ n ∈ B₁, 0 < n)
    (hbelow : Below B₁ B₂) (heq : product B₁ = product B₂) :
    B₂ = Icc (B₂.min' hB₂.1) (B₂.max' hB₂.1) :=
  prime_free_block_eq_Icc hends hB₂ (upper_has_no_prime hpos hbelow heq)

/-- A prime-free interval above a known prime lies between consecutive primes. -/
theorem prime_free_interval_in_gap {n₀ c d : ℕ} (hprime : n₀.Prime)
    (hstart : n₀ ≤ c) (hcd : c ≤ d)
    (hfree : ∀ n, c ≤ n → n ≤ d → ¬ n.Prime) :
    ∃ G : PrimeGap, n₀ ≤ G.left ∧ G.left < c ∧ d < G.right := by
  classical
  let P := (range (c + 1)).filter Nat.Prime
  have hmem : n₀ ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩
  have hP : P.Nonempty := ⟨n₀, hmem⟩
  let p := P.max' hP
  have hpP : p ∈ P := P.max'_mem hP
  have hp : p.Prime := (mem_filter.mp hpP).2
  have hpc : p < c := by
    have hle : p ≤ c := by have := mem_range.mp (mem_filter.mp hpP).1; omega
    have hne : p ≠ c := by intro heq; exact hfree c le_rfl hcd (heq ▸ hp)
    omega
  have hbase : n₀ ≤ p := P.le_max' n₀ hmem
  have hex := Nat.exists_infinite_primes (c + 1)
  let q := Nat.find hex
  have hqspec : c + 1 ≤ q ∧ q.Prime := Nat.find_spec hex
  have hdq : d < q := by
    by_contra h
    exact hfree q (by omega) (by omega) hqspec.2
  refine ⟨⟨⟨p, q, hp, hqspec.2, by omega⟩, ?_⟩, hbase, hpc, hdq⟩
  intro n hpn hnq hnprime
  change p < n at hpn
  change n < q at hnq
  by_cases hnc : n ≤ c
  · have hnP : n ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), hnprime⟩
    have := P.le_max' n hnP
    omega
  · have : q ≤ n := Nat.find_min' hex ⟨by omega, hnprime⟩
    omega

/-- Upper blocks lie in an intact ordinary prime gap of the same kept set. -/
theorem collision_upper_in_intact_gap {n₀ : ℕ} {S : Set PrimeRegion}
    (hprime : n₀.Prime) (hends : EndpointsKept n₀ S) {B₁ B₂ : Finset ℕ}
    (hB₂ : IsBlock (regionKept n₀ S) B₂) (hpos : ∀ n ∈ B₁, 0 < n)
    (hbelow : Below B₁ B₂) (heq : product B₁ = product B₂) :
    ∃ G : PrimeGap, n₀ ≤ G.left ∧ G.Intact (regionKept n₀ S) ∧
      ∀ n ∈ B₂, G.Contains n := by
  let c := B₂.min' hB₂.1
  let d := B₂.max' hB₂.1
  have hc : c ∈ B₂ := B₂.min'_mem hB₂.1
  have hd : d ∈ B₂ := B₂.max'_mem hB₂.1
  have hcd : c ≤ d := B₂.le_max' c hc
  have hfree := upper_has_no_prime hpos hbelow heq
  obtain ⟨G, hstart, hGc, hdG⟩ := prime_free_interval_in_gap hprime
    (hB₂.2.1 c hc).1 hcd (fun n hcn hnd =>
      hfree n (prime_free_block_interval hends hB₂ hfree hc hd hcn hnd))
  have hinside : ∀ n ∈ B₂, G.Contains n := by
    intro n hn
    exact ⟨lt_of_lt_of_le hGc (B₂.min'_le n hn),
      lt_of_le_of_lt (B₂.le_max' n hn) hdG⟩
  exact ⟨G, hstart, gap_all_or_nothing hstart (hinside c hc) (hB₂.2.1 c hc),
    hinside⟩

/-- A prime-free lower block satisfies the same geometric conclusion. -/
theorem prime_free_block_in_intact_gap {n₀ : ℕ} {S : Set PrimeRegion}
    (hprime : n₀.Prime) (hends : EndpointsKept n₀ S) {B : Finset ℕ}
    (hB : IsBlock (regionKept n₀ S) B) (hfree : ∀ p ∈ B, ¬ p.Prime) :
    ∃ G : PrimeGap, n₀ ≤ G.left ∧ G.Intact (regionKept n₀ S) ∧
      ∀ n ∈ B, G.Contains n := by
  let c := B.min' hB.1
  let d := B.max' hB.1
  have hc : c ∈ B := B.min'_mem hB.1
  have hd : d ∈ B := B.max'_mem hB.1
  obtain ⟨G, hstart, hGc, hdG⟩ := prime_free_interval_in_gap hprime
    (hB.2.1 c hc).1 (B.le_max' c hc) (fun n hcn hnd =>
      hfree n (prime_free_block_interval hends hB hfree hc hd hcn hnd))
  have hinside : ∀ n ∈ B, G.Contains n := by
    intro n hn
    exact ⟨lt_of_lt_of_le hGc (B.min'_le n hn),
      lt_of_le_of_lt (B.le_max' n hn) hdG⟩
  exact ⟨G, hstart, gap_all_or_nothing hstart (hinside c hc) (hB.2.1 c hc),
    hinside⟩

end Erdos421
