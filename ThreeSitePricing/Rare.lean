import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The rare-letter estimate and the order of limits

The inputs are real word counts satisfying a partition and an exponential
upper tail, and the folded exponential inequality. The tensor maps, the
binomial moment bound, and the existence of the right slope are separate inputs.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology Real

namespace Rare

private theorem decay {x : ℝ} (hx : x < 0) :
    Tendsto (fun n : ℕ => exp (n * x)) atTop (𝓝 0) := by
  simp_rw [exp_nat_mul]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos x).le (exp_lt_one_iff.mpr hx)

/-- The partition and the bound on the exceptional fraction need only hold
eventually. Counts are coerced to the reals before applying this result. -/
def CountBound (d c : ℝ) (g b : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, g n + b n = d ^ n ∧ b n ≤ d ^ n * exp (-(n : ℝ) * c)

/-- The displayed moment bound suffices for the exponential tail.
The strict inequality for the base follows from 1 + x ≤ exp x at ±s. -/
theorem count_of_moment {d τ : ℝ} {g b : ℕ → ℝ} (hd : 0 < d) (hτ : 1 / d < τ)
    (hsum : ∀ᶠ n : ℕ in atTop, g n + b n = d ^ n)
    (hmoment : ∀ s : ℝ, 0 < s → ∀ᶠ n : ℕ in atTop,
      b n ≤ d ^ n * (exp (-(s * τ)) * (1 + (exp s - 1) / d)) ^ n) :
    ∃ c : ℝ, 0 < c ∧ CountBound d c g b := by
  have ht : 1 < τ * d := (div_lt_iff₀ hd).mp hτ
  have htd : 0 < τ * d := zero_lt_one.trans ht
  obtain ⟨s, hs, hs'⟩ := exists_between (show 0 < 1 - 1 / (τ * d) by
    rw [sub_pos, div_lt_iff₀ htd, one_mul]; exact ht)
  have hgap : 1 < (1 - s) * (τ * d) := by
    rw [← div_lt_iff₀ htd]
    linarith
  have hpos : 0 < 1 - s := by linarith [div_pos zero_lt_one htd]
  have hexp : (1 - s) * exp s ≤ 1 := by
    rw [← le_div_iff₀ (exp_pos s), one_div, ← exp_neg]
    linarith [add_one_le_exp (-s)]
  have hsub : exp s - 1 < s * τ * d := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith only [hexp, mul_lt_mul_of_pos_left hgap hs]
  let r := exp (-(s * τ)) * (1 + (exp s - 1) / d)
  have hr : 0 < r := by
    have : 0 < exp s - 1 := by linarith [add_one_le_exp s]
    exact mul_pos (exp_pos _) (add_pos zero_lt_one (div_pos this hd))
  have hr' : r < 1 := by
    unfold r
    rw [exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_one]
    linarith [(div_lt_iff₀ hd).mpr hsub, add_one_le_exp (s * τ)]
  refine ⟨-log r, neg_pos.mpr (log_neg hr hr'), ?_⟩
  filter_upwards [hsum, hmoment s hs] with n hn hbn
  refine ⟨hn, ?_⟩
  rw [neg_mul_neg, exp_nat_mul, exp_log hr]
  exact hbn

/-- Fold after replacing the cutoff by its upper bound τn. -/
def FoldBound (w τ t P : ℝ) (g b : ℕ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, g n * exp (-(n : ℝ) * (1 + 3 * τ) * t / w) -
    b n * exp (2 * n * t / w) ≤ exp (n * P / w)

/-- A finite normalization. No logarithm of a difference or zero count is used. -/
private theorem normalize {d w τ t c P g b : ℝ} {n : ℕ} (hd : 0 < d)
    (hsum : g + b = d ^ n) (htail : b ≤ d ^ n * exp (-(n : ℝ) * c))
    (hfold : g * exp (-(n : ℝ) * (1 + 3 * τ) * t / w) -
      b * exp (2 * n * t / w) ≤ exp (n * P / w)) :
    1 ≤ exp (n * ((P + (1 + 3 * τ) * t) / w - log d)) +
      exp (n * (-c)) + exp (n * (3 * (1 + τ) * t / w - c)) := by
  let z := exp (n * ((1 + 3 * τ) * t / w - log d))
  have hz : 0 < z := exp_pos _
  have hd' : d ^ n = exp (n * log d) := by rw [exp_nat_mul, exp_log hd]
  calc
    1 = d ^ n * exp (-(n : ℝ) * (1 + 3 * τ) * t / w) * z := by
      unfold z
      rw [hd', ← exp_add, ← exp_add]
      ring_nf
      simp
    _ ≤ (exp (n * P / w) + d ^ n * exp (-(n : ℝ) * c) *
          (exp (-(n : ℝ) * (1 + 3 * τ) * t / w) + exp (2 * n * t / w))) * z := by
      apply mul_le_mul_of_nonneg_right _ hz.le
      have he := mul_le_mul_of_nonneg_right htail
        (add_nonneg (exp_pos (-(n : ℝ) * (1 + 3 * τ) * t / w)).le
          (exp_pos (2 * n * t / w)).le)
      rw [← hsum] at he ⊢
      linarith only [hfold, he]
    _ = _ := by
      unfold z
      simp only [hd', mul_add, add_mul]
      simp only [← exp_add]
      ring_nf

/-- First let n grow, with both τ and the scale t held fixed. -/
theorem price_lower {d w τ t c P : ℝ} {g b : ℕ → ℝ}
    (hd : 0 < d) (hw : 0 < w) (hc : 0 < c)
    (hsmall : 3 * (1 + τ) * t < w * c)
    (hcount : CountBound d c g b) (hfold : FoldBound w τ t P g b) :
    w * log d - (1 + 3 * τ) * t ≤ P := by
  by_contra! h
  have hx : (P + (1 + 3 * τ) * t) / w - log d < 0 := by
    apply sub_neg.mpr
    rw [div_lt_iff₀ hw]
    linarith
  have hy : 3 * (1 + τ) * t / w - c < 0 := by
    apply sub_neg.mpr
    rw [div_lt_iff₀ hw]
    linarith
  have hlim := ((decay hx).add (decay (neg_lt_zero.mpr hc))).add (decay hy)
  have habs : (1 : ℝ) ≤ 0 + 0 + 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [hcount, hfold] with n hn hf
    exact normalize hd hn.1 hn.2 hf
  linarith

/-- For each τ, first use the price estimate at sufficiently small scales,
then take the right limit in the scale, and only then send τ down to 1/d.
The exponential-tail constant may depend on τ. -/
theorem slope_upper {d w a D : ℝ} {P : ℝ → ℝ}
    (hd : 1 < d) (hw : 0 < w)
    (hslope : Tendsto (fun r => (w * log d - P r) / r) (𝓝[>] (0 : ℝ)) (𝓝 D))
    (hfamily : ∀ τ : ℝ, 1 / d < τ → τ < 1 →
      ∃ (c : ℝ) (g b : ℕ → ℝ), 0 < c ∧ CountBound d c g b ∧
        ∀ᶠ r : ℝ in 𝓝[>] 0, FoldBound w τ (r * a) (P r) g b) :
    D ≤ (1 + 3 / d) * a := by
  have hd0 : 0 < d := lt_trans zero_lt_one hd
  have hnear : 1 / d < 1 := by rw [div_lt_iff₀ hd0, one_mul]; exact hd
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] (1 / d)) (𝓝 (1 / d)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  rw [show 3 / d = 3 * (1 / d) by ring]
  apply ge_of_tendsto ((tendsto_const_nhds.add (hid.const_mul 3)).mul_const a)
  filter_upwards [Ioo_mem_nhdsGT hnear] with τ hτ
  obtain ⟨c, g, b, hc, hcount, hfold⟩ := hfamily τ hτ.1 hτ.2
  have hzero : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim : Tendsto (fun r : ℝ => 3 * (1 + τ) * (r * a)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hzero.mul_const a).const_mul (3 * (1 + τ))
  apply le_of_tendsto hslope
  filter_upwards [self_mem_nhdsWithin, hfold,
    hlim.eventually (eventually_lt_nhds (mul_pos hw hc))] with r hr hf hs
  have hp := price_lower hd0 hw hc hs hcount hf
  change 0 < r at hr
  rw [div_le_iff₀ hr]
  linarith only [hp]

end Rare
