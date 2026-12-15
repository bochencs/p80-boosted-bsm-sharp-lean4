module

public import P80.Exterior

@[expose] public noncomputable section

namespace P80

open scoped ComplexConjugate
open Finset

structure Triplet where
  plus : ℂ
  middle : ℂ
  minus : ℂ

namespace Triplet

def mass (state : Triplet) := ‖state.plus‖^2 + ‖state.middle‖^2 + ‖state.minus‖^2

def filtered (ratio : ℝ) (state : Triplet) :=
  ‖state.plus‖^2 + ratio*‖state.middle‖^2 + ratio^2*‖state.minus‖^2

def spin (state : Triplet) := Real.sqrt ((‖state.plus‖^2 - ‖state.minus‖^2)^2 +
  2 * ‖state.plus * conj state.middle + state.middle * conj state.minus‖^2)

def zeroFiltered (ratio : ℝ) (state : Triplet) : Prop :=
  ‖state.plus‖^2 = ratio^2 * ‖state.minus‖^2 ∧
  state.plus * conj state.middle = -(ratio : ℂ) * (state.middle * conj state.minus)

theorem spinCap (state : Triplet) : state.spin ≤ state.mass := by
  apply Real.sqrt_le_iff.mpr
  unfold mass
  constructor
  · positivity
  have tri := norm_add_le (state.plus * conj state.middle) (state.middle * conj state.minus)
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at tri
  have square := pow_le_pow_left₀ (norm_nonneg _) tri 2
  nlinarith only [square, sq_nonneg (2*‖state.plus‖*‖state.minus‖ - ‖state.middle‖^2)]

variable {ratio : ℝ} {state : Triplet}

theorem spinCharge (hi : ratio ≤ 1) (zero : state.zeroFiltered ratio) :
    state.spin = (1-ratio) * Real.sqrt (‖state.minus‖^2 *
      ((1+ratio)^2 * ‖state.minus‖^2 + 2*‖state.middle‖^2)) := by
  have cross : state.plus * conj state.middle + state.middle * conj state.minus =
      ((1-ratio : ℝ) : ℂ) * (state.middle * conj state.minus) := by
    rw [zero.2, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  unfold spin
  rw [zero.1, cross, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hi), RCLike.norm_conj]
  conv => rhs; lhs; rw [← Real.sqrt_sq (sub_nonneg.mpr hi)]
  rw [← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring

theorem filterCost (lo : 0 ≤ ratio) (zero : state.zeroFiltered ratio) :
    state.filtered ratio ≤ ratio * state.mass := by
  unfold filtered mass
  rw [zero.1]
  nlinarith only [mul_nonneg (mul_nonneg lo (sq_nonneg (1-ratio))) (sq_nonneg ‖state.minus‖)]

variable {Index : Type} (selected : Finset Index) (frame : Index → Triplet)

theorem chargeSum (hi : ratio ≤ 1)
    (zero : ∀ row ∈ selected, (frame row).zeroFiltered ratio)
    (minus : ∑ row ∈ selected, ‖(frame row).minus‖^2 ≤ 1)
    (middle : ∑ row ∈ selected, ‖(frame row).middle‖^2 ≤ 1) :
    ∑ row ∈ selected, (frame row).spin ≤ (1-ratio)*Real.sqrt ((1+ratio)^2+2) := by
  let first := fun row => ‖(frame row).minus‖^2
  let second := fun row => (1+ratio)^2 * first row + 2*‖(frame row).middle‖^2
  have pos₁ (row) : 0 ≤ first row := sq_nonneg _
  have pos₂ (row) : 0 ≤ second row := add_nonneg (mul_nonneg (sq_nonneg _) (pos₁ row))
    (mul_nonneg (by norm_num) (sq_nonneg _))
  have upper : ∑ row ∈ selected, second row ≤ (1+ratio)^2 + 2 := by
    unfold second first
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left minus (sq_nonneg (1+ratio))]
  calc
    _ = (1-ratio) * ∑ row ∈ selected, Real.sqrt (first row) * Real.sqrt (second row) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro row member
      rw [spinCharge hi (zero row member), ← Real.sqrt_mul (pos₁ row)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hi)
      refine (Real.sum_mul_le_sqrt_mul_sqrt selected (fun row => Real.sqrt (first row))
        (fun row => Real.sqrt (second row))).trans ?_
      simp only [Real.sq_sqrt (pos₁ _), Real.sq_sqrt (pos₂ _)]
      simpa using mul_le_mul (Real.sqrt_le_sqrt minus) (Real.sqrt_le_sqrt upper)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem frameBudget [DecidableEq Index] [Fintype Index] (bias gain : ℝ)
    (lo : 0 ≤ ratio) (hi : ratio ≤ 1)
    (zero : ∀ row ∈ selected, (frame row).zeroFiltered ratio)
    (plus : ∑ row, ‖(frame row).plus‖^2 = 1)
    (middle : ∑ row, ‖(frame row).middle‖^2 = 1)
    (minus : ∑ row, ‖(frame row).minus‖^2 = 1)
    (moment : 4*(∑ row ∈ univ \ selected, (frame row).filtered ratio) ≥
      4*ratio-2*bias*(1-ratio^2))
    (twoClick : 1+gain ≤ ∑ row, (frame row).spin)
    (gainBound : 6*gain ≥ 3*bias-1) :
    ∑ row ∈ selected, (frame row).filtered ratio ≤ 1+ratio := by
  have sub := subset_univ selected
  have mid : ∑ row ∈ selected, ‖(frame row).middle‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans_eq middle
  have neg : ∑ row ∈ selected, ‖(frame row).minus‖^2 ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans_eq minus
  apply filteredBudget (bias := bias) (gain := gain) lo hi _ _ gainBound
  · have cost := sum_le_sum (s := selected) fun row member => filterCost lo (zero row member)
    rw [← mul_sum] at cost
    have cap := sum_le_sum (s := univ \ selected) fun row _ => spinCap (frame row)
    rw [sum_sdiff_eq_sub sub, sum_sdiff_eq_sub sub] at cap
    have all : ∑ row, (frame row).mass = 3 := by
      simp only [mass, sum_add_distrib, plus, middle, minus]
      norm_num
    apply cost.trans
    apply mul_le_mul_of_nonneg_left _ lo
    linarith only [all, cap, twoClick, chargeSum selected frame hi zero neg mid]
  · have eq : ∑ row ∈ selected, (frame row).filtered ratio =
        ∑ row ∈ selected, (2*ratio^2*‖(frame row).minus‖^2 + ratio*‖(frame row).middle‖^2) := by
      apply sum_congr rfl
      intro row member
      rw [filtered, (zero row member).1]
      ring
    rw [eq, sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith [mul_le_mul_of_nonneg_left neg (sq_nonneg ratio), mul_le_mul_of_nonneg_left mid lo]
  · rw [sum_sdiff_eq_sub sub] at moment
    have all : ∑ row, (frame row).filtered ratio = 1+ratio+ratio^2 := by
      simp only [filtered, sum_add_distrib, ← mul_sum, plus, middle, minus, mul_one]
    rwa [all] at moment

end Triplet
end P80
