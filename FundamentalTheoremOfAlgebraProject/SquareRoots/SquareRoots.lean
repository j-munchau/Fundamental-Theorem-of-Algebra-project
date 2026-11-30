import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import FundamentalTheoremOfAlgebraProject.TheoremStatement.OurRealClosedField
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Tactic.Algebra.Basic
import FundamentalTheoremOfAlgebraProject.ElementaryResults.ElementaryResults

open Polynomial
open scoped Polynomial
open scoped IntermediateField

variable {R C : Type*} [Field R] [Field C] [Algebra R C]

variable {i : C}

lemma nonneg_square_root [LinearOrder R] [IsStrictOrderedRing R]
      (hs : ∀ {x : R}, 0 ≤ x -> IsSquare x) {x : R} (h: 0 ≤ x) : ∃ r :
      R, 0 ≤ r ∧ x = r ^ 2 := by
  obtain ⟨r, hr⟩ := hs h
  refine ⟨|r|, abs_nonneg r, ?_⟩
  rw [sq_abs, pow_two]
  exact hr

lemma exists_sq_sub_sq_and_two_mul [LinearOrder R] [IsStrictOrderedRing R]
      (hs : ∀ {z : R}, 0 ≤ z → IsSquare z) (a b : R) :
      ∃ x y, x ^ 2 - y ^ 2 = a ∧ 2 * x * y = b := by
  obtain ⟨r, hr_nonneg, hr_sq⟩ := nonneg_square_root hs (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have ha_sq_le : a ^ 2 ≤ r ^ 2 := le_of_add_le_of_nonneg_left hr_sq.le (sq_nonneg b)
  obtain ⟨ha_lower, ha_upper⟩ := abs_le_of_sq_le_sq' ha_sq_le hr_nonneg
  have h_add_nonneg :  0 ≤ (r + a) / 2 :=
    div_nonneg (neg_le_iff_add_nonneg'.mp ha_lower) zero_le_two
  have h_sub_nonneg : 0 ≤ (r - a) / 2 :=
    div_nonneg (sub_nonneg_of_le ha_upper) zero_le_two
  obtain ⟨x, hx⟩ := hs h_add_nonneg
  obtain ⟨y, hy⟩ := hs h_sub_nonneg
  rw [← pow_two] at hx hy
  have h_diff_sq : x ^ 2 - y ^ 2 = a := by
    rw [← hx, ← hy]
    ring
  have h_prod_sq : (2 * x * y) ^ 2 = b ^ 2 := by
    calc
      (2 * x * y) ^ 2 = 4 * x ^ 2 * y ^ 2 := by ring
      _ = r ^ 2 - a ^ 2 := by rw [← hx, ← hy]; ring
      _ = b ^ 2 := (eq_sub_of_add_eq' hr_sq).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h_prod_sq with hb | hb
  · exact ⟨x, y, h_diff_sq, hb⟩
  · refine ⟨-x, y, ?_, ?_⟩
    · simpa only [neg_sq] using h_diff_sq
    · rw [mul_neg, neg_mul, hb, neg_neg]

theorem complex_isSquare [OurRealClosedField R] (hsq : i ^ 2 = -1) (gen : R⟮i⟯ = ⊤) (z : C) :
        IsSquare z := by
  obtain ⟨_, _, hs⟩ := OurRealClosedField.nonNegSquare (R := R)
  obtain ⟨a, b, hab⟩ := complexRepresentation hsq gen z
  obtain ⟨x, y, h_diff_sq, h_prod⟩ := exists_sq_sub_sq_and_two_mul hs a b
  refine ⟨x • 1 + y • i, ?_⟩
  symm
  rw [← sq]
  calc
    (x • 1 + y • i) ^ 2 = x ^ 2 • 1 + (2 * x * y) • i + y ^ 2 • i ^ 2 := by algebra
    _ = (x ^ 2 - y ^ 2) • (1 : C) + (2 * x * y) • i := by rw [hsq]; algebra
    _ = z := by rw [h_diff_sq, h_prod, hab.symm]
