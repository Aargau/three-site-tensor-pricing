import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The strip argument for the W tensor

Point (i,j) stands for i v + j u with u,v independent.
All distances below include the factor log 2. The joining inequality,
translation invariance on tiles, the endpoint bound and the two triangle
upper bounds are inputs. The sets, induction and limiting argument are proved.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Strip

abbrev Point := ℕ × ℕ
abbrev Region := Finset Point

def tile (n : ℕ) : Region := ({n, n+1} : Finset ℕ) ×ˢ Finset.range 2
def strip (n : ℕ) : Region := Finset.range (n+1) ×ˢ Finset.range 2
def lower : Region := {(0,0), (0,1), (1,0)}
def upper : Region := {(0,1), (1,0), (1,1)}

def Joining (P : Region → ℝ) (cost : Point → Point → ℝ) : Prop :=
  ∀ (A B : Region) (i j : Point), A ∩ B = {i,j} → i ≠ j →
    P (A ∪ B) + cost i j ≤ P A + P B

private theorem overlap (n : ℕ) : strip n ∩ tile n = {(n,0), (n,1)} := by
  ext ⟨i,j⟩
  simp only [strip, tile, Finset.mem_inter, Finset.mem_product, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem cover (n : ℕ) : strip n ∪ tile n = strip (n+1) := by
  ext ⟨i,j⟩
  simp only [strip, tile, Finset.mem_union, Finset.mem_product, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton]
  omega

theorem finite_chain {P : Region → ℝ} {cost : Point → Point → ℝ} {u : ℝ}
    (join : Joining P cost) (side : ∀ n, cost (n,0) (n,1) = u)
    (translate : ∀ n, P (tile n) = P (tile 0)) (n : ℕ) :
    P (strip (n+1)) + n*u ≤ ((n : ℝ)+1)*P (tile 0) := by
  induction n with
  | zero =>
    have heq : strip (0+1) = tile 0 := by decide
    simp [heq]
  | succ n ih =>
    have h := join _ _ _ _ (overlap (n+1)) (by simp)
    rw [cover, side, translate (n+1)] at h
    rw [Nat.cast_succ]
    linarith only [ih,h]

theorem tile_lower {P : Region → ℝ} {cost : Point → Point → ℝ} {u v : ℝ}
    (join : Joining P cost) (side : ∀ n, cost (n,0) (n,1) = u)
    (translate : ∀ n, P (tile n) = P (tile 0))
    (ends : ∀ n : ℕ, ((n : ℝ)+1)*v ≤ P (strip (n+1))) :
    u + v ≤ P (tile 0) := by
  by_contra! h
  have hpos : 0 < u + v - P (tile 0) := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (u / (u + v - P (tile 0)))
  have hlarge := (div_lt_iff₀ hpos).mp hn
  linarith only [hlarge, hpos, finite_chain join side translate n, ends n]

theorem sharp_triangles {P : Region → ℝ} {cost : Point → Point → ℝ} {u v z : ℝ}
    (join : Joining P cost) (side : ∀ n, cost (n,0) (n,1) = u)
    (translate : ∀ n, P (tile n) = P (tile 0))
    (ends : ∀ n : ℕ, ((n : ℝ)+1)*v ≤ P (strip (n+1)))
    (diagonal : cost (0,1) (1,0) = z)
    (h₁ : P lower ≤ (u+v+z)/2) (h₂ : P upper ≤ (u+v+z)/2) :
    P lower = (u+v+z)/2 ∧ P upper = (u+v+z)/2 := by
  have hi : lower ∩ upper = {(0,1), (1,0)} := by decide
  have hu : lower ∪ upper = tile 0 := by decide
  have h := join _ _ _ _ hi (by decide)
  rw [hu, diagonal] at h
  have ht := tile_lower join side translate ends
  constructor <;> linarith

end Strip
