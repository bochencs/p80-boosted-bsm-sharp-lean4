module

public import P80.Axis

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical
open scoped ComplexConjugate

variable {size : ℕ} {device : Device size} (modes : device.Modes)

def noise (device : Device size) (row : Fin size) := ∑ other, ‖device.anc row other‖^2

theorem noiseEq (row : Fin size) : device.ancGram row row = (device.noise row : ℂ) := by
  simp [ancGram, dot, noise, Complex.mul_conj']

def sight (row : Fin size) := direction (amplitude modes row)
def power (row : Fin size) := intensity (amplitude modes row)
def bias := -∑ row, device.noise row * (sight modes row).height

theorem powerSum : ∑ row, power modes row = 2 := by
  apply Complex.ofReal_injective
  have eq := modeGram modes
  unfold gram at eq
  simp only [power, intensity, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_pow,
    ← Complex.mul_conj', sum_add_distrib, eq]
  norm_num

theorem heightSum : ∑ row, power modes row * (sight modes row).height = 0 := by
  apply Complex.ofReal_injective
  have eq := modeGram modes
  unfold gram at eq
  simp only [power, sight, heightEq, Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_pow,
    ← Complex.mul_conj', sum_sub_distrib, eq]
  norm_num

theorem cosineSum (axis : Axis) : ∑ row, power modes row * (sight modes row).cosine axis = 0 := by
  have eq : ∑ row, (power modes row : ℂ) * (sight modes row).plane = 0 := by
    simp only [power, sight, planeEq, mul_assoc, ← mul_sum]
    rw [show ∑ row, amplitude modes row 0 * conj (amplitude modes row 1) = 0 by
      simpa [gram] using modeGram modes 0 1, mul_zero]
  have aux (row) : power modes row * (sight modes row).cosine axis =
      power modes row * (sight modes row).height * axis.height +
      (conj ((power modes row : ℂ) * (sight modes row).plane) * axis.plane).re := by
    rw [Axis.cosine, map_mul, Complex.conj_ofReal, mul_assoc (power modes row : ℂ),
      Complex.mul_re (power modes row : ℂ), Complex.ofReal_re, Complex.ofReal_im]; ring
  simp only [aux, sum_add_distrib, ← sum_mul, heightSum, ← Complex.re_sum, ← map_sum,
    eq, map_zero, zero_mul, Complex.zero_re, add_zero]

def pairScore (axis : Axis) (ratio transverse : ℝ) (first second : Fin size) :=
  12 * ∑ third, ∑ fourth, readout modes axis ratio transverse (first,second,third,fourth)

theorem scoreExpand (axis : Axis) (ratio transverse : ℝ) (first second : Fin size) :
    pairScore modes axis ratio transverse first second =
    axis.height * ((pairMoment modes first second 0 0 0 0).re -
      ratio^2 * (pairMoment modes first second 1 1 1 1).re) +
    (conj axis.plane * ((2 * transverse : ℝ) * (pairMoment modes first second 0 0 0 1 +
      ratio * pairMoment modes first second 0 1 1 1))).re := by
  have diag (left right) : (pairMoment modes first second left right left right).re =
      12 * ∑ third, ∑ fourth, ‖entry modes (first,second,third,fourth) left right‖^2 := by
    simp only [pairMoment, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    rw [← Complex.ofReal_ofNat (n := 12), ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [diag,diag]
  simp only [pairScore, readout, score, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    ← Complex.re_sum, pairMoment]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem firstScore (ratio transverse : ℝ) (matchScale : transverse * (1+ratio) = 2*ratio)
    (row : Fin size) :
    ∑ other, pairScore modes (sight modes row) ratio transverse row other =
      12 * ratio * power modes row + 6 * (1-ratio^2) *
        (power modes row + 2 * device.noise row) * (sight modes row).height +
      6 * (1-ratio)^2 * power modes row * (sight modes row).height^2 := by
  simp only [scoreExpand, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← Complex.re_sum,
    firstMoment, kernelDot, kernelTrace, noiseEq]
  let axis := sight modes row
  let amp := amplitude modes row
  have hor : amp 0 * conj (amp 1) = (power modes row : ℂ) * axis.plane / 2 := by
    change _ = (intensity amp : ℂ) * (direction amp).plane / 2
    rw [planeEq]; ring
  have vert : power modes row * axis.height = ‖amp 0‖^2 - ‖amp 1‖^2 := heightEq _
  have unit := axis.unit
  have total : power modes row = ‖amp 0‖^2 + ‖amp 1‖^2 := rfl
  have cross : (conj axis.plane * (↑(2*transverse : ℝ) *
      (3 * (amp 0 * conj (amp 1) + amp 0 * conj (amp 1)) +
      (ratio : ℂ) * (3 * (amp 0 * conj (amp 1) + amp 0 * conj (amp 1)))))).re =
      12 * ratio * power modes row * ‖axis.plane‖^2 := by
    rw [hor]
    suffices eq : conj axis.plane * (↑(2*transverse : ℝ) *
        (3 * ((power modes row : ℂ) * axis.plane / 2 + (power modes row : ℂ) * axis.plane / 2) +
        (ratio : ℂ) * (3 * ((power modes row : ℂ) * axis.plane / 2 +
          (power modes row : ℂ) * axis.plane / 2)))) =
        ((12 * ratio * power modes row * ‖axis.plane‖^2 : ℝ) : ℂ) by rw [eq, Complex.ofReal_re]
    push_cast
    rw [← Complex.mul_conj']
    have scale := congrArg Complex.ofReal matchScale
    push_cast at scale
    linear_combination 6 * (power modes row : ℂ) * axis.plane * conj axis.plane * scale
  dsimp only [amp,axis] at cross vert unit total
  norm_num only [Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, ↓reduceIte, one_ne_zero, zero_ne_one,
    mul_one, mul_zero, add_zero, zero_add] at *
  rw [cross]
  simp only [Complex.mul_conj', ← Complex.ofReal_pow, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination 12 * ratio * power modes row * unit -
    6 * (1+ratio^2) * (sight modes row).height * vert -
    6 * (1-ratio^2) * (sight modes row).height * total

theorem firstBound (ratio transverse : ℝ) (matchScale : transverse * (1+ratio) = 2*ratio) :
    24 * ratio - 12 * bias modes * (1-ratio^2) ≤
      ∑ row, ∑ other, pairScore modes (sight modes row) ratio transverse row other := by
  have lower (row) : 12 * ratio * power modes row + 6 * (1-ratio^2) *
      (power modes row * (sight modes row).height + 2 * (device.noise row * (sight modes row).height)) ≤
      ∑ other, pairScore modes (sight modes row) ratio transverse row other := by
    rw [firstScore modes ratio transverse matchScale]
    have pos : 0 ≤ power modes row := by unfold power intensity; positivity
    linarith only [show 0 ≤ 6 * (1-ratio)^2 * power modes row * (sight modes row).height^2 by positivity]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun row _ => lower row)
  simp only [sum_add_distrib, ← mul_sum, powerSum, heightSum, bias]
  ring

theorem firstWitness (selected : Finset (Slots size)) (ratio : ℝ) (lo : 0 < ratio)
    (zero : ∀ slots ∈ selected, (triplet modes slots).zeroFiltered ratio) :
    4 * (∑ slots ∈ univ \ selected, (triplet modes slots).filtered ratio) ≥
      4 * ratio - 2 * bias modes * (1-ratio^2) := by
  let transverse := 2*ratio / (1+ratio)
  have scale : transverse * (1+ratio) = 2*ratio := div_mul_cancel₀ _ (by positivity)
  have small : transverse^2 ≤ ratio := by
    unfold transverse
    rw [div_pow, div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg lo.le (sq_nonneg (1-ratio))]
  let value := fun slots : Slots size => readout modes (sight modes slots.1) ratio transverse slots
  have total : 24 * ratio - 12 * bias modes * (1-ratio^2) ≤ 12 * ∑ slots, value slots := by
    simpa only [value, Fintype.sum_prod_type, pairScore, ← mul_sum] using
      firstBound modes ratio transverse scale
  have empty : ∑ slots ∈ selected, value slots = 0 :=
    sum_eq_zero fun slots member => readoutZero modes _ _ _ _ (zero slots member)
  have bound := sum_le_sum (s := univ \ selected) fun slots _ =>
    readoutCap modes (sight modes slots.1) ratio transverse small slots
  change ∑ slots ∈ univ \ selected, value slots ≤ _ at bound
  rw [sum_sdiff_eq_sub (subset_univ _), empty, ← mul_sum] at bound
  linarith

end P80.Device
