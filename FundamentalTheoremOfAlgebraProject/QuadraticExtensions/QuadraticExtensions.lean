import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.RatFunc.IntermediateField
import FundamentalTheoremOfAlgebraProject.TheoremStatement.OurRealClosedField
import FundamentalTheoremOfAlgebraProject.ElementaryResults.ElementaryResults
import FundamentalTheoremOfAlgebraProject.SquareRoots.SquareRoots

open scoped IntermediateField
open scoped Polynomial
open Polynomial

variable {K : Type*} [Field K] [NeZero (2 : K)]

lemma quadratic_has_root
      (hs : ∀ x : K, IsSquare x) (p : K[X]) (hdeg : p.natDegree = 2) :
      ∃ x, p.IsRoot x := by
  let a := p.coeff 2
  let b := p.coeff 1
  let c := p.coeff 0
  have hp_eq : p = C a * X ^ 2 + C b * X + C c := by
    simpa [hdeg, Finset.sum_range_succ, a, b, c,
    add_comm, add_left_comm, add_assoc] using
    p.as_sum_range_C_mul_X_pow
  have hp : p ≠ 0 := by
    intro hp
    simp [hp] at hdeg
  have ha : a ≠ 0 := by
    change p.coeff 2 ≠ 0
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by
    have h4_eq_2mul2 : (4 : K) = 2 * 2 := by ring
    rw [h4_eq_2mul2]
    exact mul_ne_zero h2 h2
  obtain ⟨d, hd⟩ := hs (b ^ 2 - 4 * a * c)
  rw [← pow_two] at hd
  refine ⟨(-b + d) / (2 * a), ?_⟩
  rw [Polynomial.IsRoot.def, hp_eq]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  calc
    a * ((-b + d) / (2 * a)) ^ 2 +
        b * ((-b + d) / (2 * a)) + c = (d ^ 2 - (b ^ 2 - 4 * a * c)) / (4 * a) := by
      field_simp
      ring
    _ = 0 := by rw [hd, sub_self, zero_div]

variable {L : Type*} [Field L] [Algebra K L]

lemma no_quadratic_extensions_char_ne_2
     (hs : ∀ x : K, IsSquare x) :
     Module.finrank K L ≠ 2 := by
  intro hdeg
  sorry


variable {R C L : Type*} [Field R] [Field C] [Field L]
        [Algebra R C] [Algebra C L]

variable {i : C}

theorem no_quadratic_extensions [OurRealClosedField R]
        (sq : i ^ 2 = -1) (gen : R⟮i⟯ = ⊤) :
        Module.finrank C L ≠ 2 := by
  sorry
