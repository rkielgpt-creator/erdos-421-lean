module
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section

namespace Polynomial
open Finset

/-- Compatibility lemma for coefficient evaluation of a finite sum. -/
theorem finset_sum_coeff {R ι : Type*} [Semiring R]
    (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  exact map_sum (Polynomial.lcoeff R n) f s

/-- Compatibility lemma for evaluation of a finite sum. -/
theorem eval_finset_sum {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  exact map_sum (Polynomial.evalRingHom x) f s

end Polynomial

namespace Nat
/-- Compatibility for the old interval notation. -/
theorem Ico_succ_right (a b : ℕ) : Finset.Ico a b.succ = Finset.Icc a b := by
  ext n; simp
end Nat
