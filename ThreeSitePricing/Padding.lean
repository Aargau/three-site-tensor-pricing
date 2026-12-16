import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scalar details of height matching and the d = 29 example

The sum of squares formula for the tensor and the estimate on its local
price are separate mathematical inputs. This file handles scalar inequalities.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Padding

def normSq (q m : ℕ) : ℕ :=
  3*q*(q+1) + 3 + 3*m^4 + (q^3 - q)*m^2 + m^8

theorem height_match {m M : ℕ} (q : ℕ) (h : m ≤ M) :
    ∃ a b c d : ℕ, normSq q m + 1 + (a^2+b^2+c^2+d^2) = normSq q M + 1 := by
  have hle : normSq q m ≤ normSq q M := by
    unfold normSq
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))) (Nat.pow_le_pow_left h 8)
  obtain ⟨a,b,c,d,he⟩ := Nat.sum_four_squares (normSq q M - normSq q m)
  refine ⟨a,b,c,d,?_⟩
  rw [he]
  omega

theorem common_value : normSq 26 30 + 1 = 656118227110 := by decide

theorem loss_bound {P : ℝ}
    (hP : P ≤ 3 / 2 * Real.log (28 + 27 / 256 + 1 / 2^32)) :
    4626 / 100000 < 3 / 2 * Real.log 29 - P := by
  let b : ℝ := 28 + 27 / 256 + 1 / 2^32
  have hb : 0 < b := by unfold b; norm_num
  have h := Real.log_le_sub_one_of_pos (div_pos hb (by norm_num : (0 : ℝ) < 29))
  rw [Real.log_div hb.ne' (by norm_num)] at h
  unfold b at h
  linarith only [h,hP]

end Padding
