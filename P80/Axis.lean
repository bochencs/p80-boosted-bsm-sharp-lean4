module

public import P80.Moments

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical
open scoped ComplexConjugate

structure Axis where
  height : ℝ
  plane : ℂ
  unit : height^2 + ‖plane‖^2 = 1

def Axis.cosine (first second : Axis) := first.height * second.height +
  (conj first.plane * second.plane).re

theorem Axis.range (axis : Axis) : -1 ≤ axis.height ∧ axis.height ≤ 1 := by
  constructor <;> nlinarith [axis.unit, sq_nonneg ‖axis.plane‖]

theorem Axis.flip (first second : Axis) : first.cosine second = second.cosine first := by
  simp [cosine, Complex.mul_re]; ring

theorem Axis.correlation (first second : Axis) :
    2 * first.height * first.cosine second ≤ 1 + second.height := by
  have bound := Complex.re_le_norm (conj first.plane * second.plane * (first.height : ℂ))
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs] at bound
  have aux : (2 * first.height^2 - 1)^2 + (2 * ‖first.plane‖ * |first.height|)^2 = 1 := by
    rw [mul_pow, sq_abs]
    nlinarith only [congrArg (fun value => value * first.height^2) first.unit]
  unfold cosine
  nlinarith only [bound, aux, second.unit, sq_nonneg (2 * first.height^2 - 1 - second.height),
    sq_nonneg (2 * ‖first.plane‖ * |first.height| - ‖second.plane‖)]

theorem Axis.bound (axis : Axis) (vertical : ℝ) (horizontal : ℂ) :
    axis.height * vertical + (conj axis.plane * horizontal).re ≤
      Real.sqrt (vertical^2 + ‖horizontal‖^2) := by
  have upper := Complex.re_le_norm (conj axis.plane * horizontal)
  rw [norm_mul, RCLike.norm_conj] at upper
  refine (add_le_add_right upper _).trans ?_
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_nonneg (axis.height * ‖horizontal‖ - ‖axis.plane‖ * vertical),
    congrArg (fun value => value * (vertical^2 + ‖horizontal‖^2)) axis.unit]

def intensity (row : Spinor) := ‖row 0‖^2 + ‖row 1‖^2

theorem axisExists (row : Spinor) : ∃ axis : Axis,
    intensity row * axis.height = ‖row 0‖^2 - ‖row 1‖^2 ∧
    (intensity row : ℂ) * axis.plane = 2 * row 0 * conj (row 1) := by
  by_cases zero : intensity row = 0
  · have one : row 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by unfold intensity at zero; nlinarith))
    have two : row 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by unfold intensity at zero; nlinarith))
    exact ⟨⟨1,0,by simp⟩,by simp [zero, one, two],by simp [zero, one]⟩
  have nz : (intensity row : ℂ) ≠ 0 := by exact_mod_cast zero
  refine ⟨⟨(‖row 0‖^2 - ‖row 1‖^2) / intensity row,
    (2 * row 0 * conj (row 1)) / (intensity row : ℂ),?_⟩,
    mul_div_cancel₀ _ zero,mul_div_cancel₀ _ nz⟩
  rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, RCLike.norm_conj,
    Complex.norm_real, Real.norm_eq_abs, div_pow, div_pow, sq_abs, ← add_div,
    div_eq_iff (pow_ne_zero _ zero)]
  unfold intensity; ring

def direction (row : Spinor) := (axisExists row).choose

theorem heightEq (row : Spinor) : intensity row * (direction row).height =
    ‖row 0‖^2 - ‖row 1‖^2 := (axisExists row).choose_spec.1

theorem planeEq (row : Spinor) : (intensity row : ℂ) * (direction row).plane =
    2 * row 0 * conj (row 1) := (axisExists row).choose_spec.2

def score (axis : Axis) (ratio transverse : ℝ) (first mid last : ℂ) :=
  axis.height * (‖first‖^2 - ratio^2*‖last‖^2) +
  (conj axis.plane * ((2 * transverse : ℝ) * (first * conj mid + ratio * (mid * conj last)))).re

theorem scoreCap (axis : Axis) (ratio transverse : ℝ) (small : transverse^2 ≤ ratio)
    (first mid last : ℂ) : score axis ratio transverse first mid last ≤
    ‖first‖^2 + 2 * ratio * ‖mid‖^2 + ratio^2 * ‖last‖^2 := by
  unfold score
  refine (axis.bound _ _).trans ?_
  have lo : 0 ≤ ratio := (sq_nonneg _).trans small
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  nlinarith only [discriminant first mid last ratio,
    mul_le_mul_of_nonneg_right small (sq_nonneg ‖first * conj mid + ratio * (mid * conj last)‖),
    mul_nonneg (sq_nonneg ratio) (sq_nonneg ‖first*last - mid^2‖)]

variable {size : ℕ} {device : Device size} (modes : device.Modes)

def readout (axis : Axis) (ratio transverse : ℝ) (slots : Slots size) :=
  score axis ratio transverse (entry modes slots 0 0) (entry modes slots 0 1) (entry modes slots 1 1)

theorem readoutCap (axis : Axis) (ratio transverse : ℝ) (small : transverse^2 ≤ ratio)
    (slots : Slots size) : readout modes axis ratio transverse slots ≤
      2 * (triplet modes slots).filtered ratio := by
  apply (scoreCap axis ratio transverse small _ _ _).trans_eq
  simp [Triplet.filtered, triplet, div_pow, Complex.norm_real, Real.sq_sqrt,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  ring

theorem readoutZero (axis : Axis) (ratio transverse : ℝ) (slots : Slots size)
    (zero : (triplet modes slots).zeroFiltered ratio) : readout modes axis ratio transverse slots = 0 := by
  obtain ⟨diag,cross⟩ := zero
  simp [triplet, div_pow, Complex.norm_real, Real.sq_sqrt, abs_of_nonneg (Real.sqrt_nonneg _)] at diag
  simp only [triplet, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_div_assoc'] at cross
  have nz : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  have eq := (div_left_inj' nz).mp cross
  unfold readout score
  rw [show ‖entry modes slots 0 0‖^2 - ratio^2 * ‖entry modes slots 1 1‖^2 = 0 by linarith, eq]
  simp

theorem readoutSpin (axis : Axis) (slots : Slots size) : readout modes axis 1 1 slots ≤
    2 * (triplet modes slots).spin := by
  unfold readout score
  refine (axis.bound _ _).trans_eq ?_
  unfold Triplet.spin
  conv => rhs; lhs; rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp only [triplet, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_div_assoc',
    ← add_div, Complex.ofReal_one, one_mul, mul_one, one_pow, norm_div, div_pow,
    norm_mul (↑(2:ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end P80.Device
