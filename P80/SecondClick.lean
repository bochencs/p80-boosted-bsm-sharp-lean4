module

public import P80.FirstClick

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical
open scoped ComplexConjugate

def overlap (left right : Spinor) := left 0 * conj (right 0) + left 1 * conj (right 1)

def probe (axis : Axis) (left right : Spinor) :=
  axis.height * (left 0 * conj (right 0) - left 1 * conj (right 1)) +
  conj axis.plane * (left 0 * conj (right 1)) + axis.plane * (left 1 * conj (right 0))

theorem twiceReal (value : ℂ) : 2 * (value.re : ℂ) = value + conj value := by
  apply Complex.ext <;> simp
  ring

theorem probeSelf (axis : Axis) (row : Spinor) :
    probe axis row row = ((intensity row * (direction row).cosine axis : ℝ) : ℂ) := by
  rw [Axis.flip, Axis.cosine, mul_add, mul_left_comm, heightEq]
  have eq : intensity row * (conj axis.plane * (direction row).plane).re =
      (conj axis.plane * (2 * row 0 * conj (row 1))).re := by
    rw [← planeEq, mul_left_comm, Complex.mul_re (intensity row : ℂ),
      Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [eq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_pow, Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.mul_conj']
  unfold probe
  have test := twiceReal (conj axis.plane * (2 * row 0 * conj (row 1)))
  simp only [map_mul, map_ofNat, starRingEnd_self_apply] at test
  linear_combination -test / 2

theorem probeEigen (left right : Spinor) : probe (direction left) left right = overlap left right := by
  by_cases zero : intensity left = 0
  · have one : left 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by unfold intensity at zero; nlinarith))
    have two : left 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by unfold intensity at zero; nlinarith))
    simp [probe, overlap, one,two]
  have vert := congrArg Complex.ofReal (heightEq left)
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, ← Complex.mul_conj'] at vert
  have hor := planeEq left
  have rev := congrArg (starRingEnd ℂ) hor
  simp only [map_mul, Complex.conj_ofReal, starRingEnd_self_apply, map_ofNat] at rev
  have total : (intensity left : ℂ) = left 0 * conj (left 0) + left 1 * conj (left 1) := by
    simp [intensity, Complex.mul_conj']
  apply mul_left_cancel₀ (by exact_mod_cast zero : (intensity left : ℂ) ≠ 0)
  unfold probe overlap
  linear_combination (left 0 * conj (right 0) - left 1 * conj (right 1)) * vert +
    left 0 * conj (right 1) * rev + left 1 * conj (right 0) * hor -
    (left 0 * conj (right 0) + left 1 * conj (right 1)) * total

theorem probeCross (left right : Spinor) :
    probe (direction left) left right = probe (direction right) left right := by
  rw [probeEigen]
  have eq := congrArg (starRingEnd ℂ) (probeEigen right left)
  simp only [probe, overlap, map_add, map_mul, map_sub, Complex.conj_ofReal,
    starRingEnd_self_apply] at eq ⊢
  linear_combination -eq

variable {size : ℕ} {device : Device size} (modes : device.Modes)

theorem momentFlip (first second : Fin size) (left right other last : Fin 2) :
    conj (pairMoment modes first second left right other last) =
      pairMoment modes first second other last left right := by
  simp [pairMoment, mul_comm, map_ofNat]

theorem scoreComplex (axis : Axis) (first second : Fin size) :
    (pairScore modes axis 1 1 first second : ℂ) =
    axis.height * (pairMoment modes first second 0 0 0 0 - pairMoment modes first second 1 1 1 1) +
    conj axis.plane * (pairMoment modes first second 0 0 0 1 + pairMoment modes first second 0 1 1 1) +
    axis.plane * (pairMoment modes first second 0 1 0 0 + pairMoment modes first second 1 1 0 1) := by
  rw [scoreExpand, one_pow, one_mul, mul_one, Complex.ofReal_one, one_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
  have self (left right : Fin 2) : ((pairMoment modes first second left right left right).re : ℂ) =
      pairMoment modes first second left right left right := by
    have eq := twiceReal (pairMoment modes first second left right left right)
    rw [momentFlip] at eq
    linear_combination eq / 2
  rw [self,self]
  have test := twiceReal (conj axis.plane * ((↑(2:ℝ) : ℂ) *
    (pairMoment modes first second 0 0 0 1 + pairMoment modes first second 0 1 1 1)))
  simp only [Complex.ofReal_ofNat, map_mul, map_add, map_ofNat, starRingEnd_self_apply,
    momentFlip] at test ⊢
  linear_combination test / 2

set_option maxHeartbeats 2000000 in
theorem pairDecompose (axis : Axis) (first second : Fin size) :
    let left := amplitude modes first
    let right := amplitude modes second
    (pairScore modes axis 1 1 first second : ℂ) =
    probe axis left left * (overlap right right + 8 * device.ancGram second second) +
    probe axis right right * (overlap left left + 8 * device.ancGram first first) +
    probe axis left right * (overlap right left + 8 * device.ancGram second first) +
    probe axis right left * (overlap left right + 8 * device.ancGram first second) := by
  have expand (left right other last) := slicePair _ _ (kernelSeparate modes left right)
    (kernelSeparate modes other last) (kernelSym modes left right) (kernelSym modes other last) first second
  simp only [scoreComplex, pairMomentEq, expand, kernelTrace, kernelDot, ↓reduceIte,
    one_ne_zero, zero_ne_one, mul_one, mul_zero, add_zero, zero_add]
  simp only [probe, overlap, kernelPair, map_add, map_mul]
  ring

theorem scoreDifference (first second : Fin size) :
    pairScore modes (sight modes first) 1 1 first second -
      pairScore modes (sight modes second) 1 1 first second =
    8 * (power modes first * device.noise second - power modes second * device.noise first) *
      (1 - (sight modes first).cosine (sight modes second)) := by
  have self (axis : Axis) : axis.cosine axis = 1 := by
    rw [Axis.cosine, mul_comm (conj _), Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, ← sq, axis.unit]
  have same (row : Spinor) : overlap row row = (intensity row : ℂ) := by
    simp [overlap, intensity, Complex.mul_conj']
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub, pairDecompose, sight, power, probeSelf, self, same, noiseEq,
    Axis.flip (direction (amplitude modes second)) (direction (amplitude modes first)),
    probeCross (amplitude modes first) (amplitude modes second),
    probeCross (amplitude modes second) (amplitude modes first)]
  push_cast
  ring

def credit (first second : Fin size) := power modes first * device.noise second *
  ((sight modes first).height - (sight modes second).height) *
  (1 - (sight modes first).cosine (sight modes second))

theorem creditLower (second : Fin size) :
    -device.noise second - 3 * (device.noise second * (sight modes second).height) ≤
      ∑ first, credit modes first second := by
  let axis := sight modes second
  have lower (row) : device.noise second * (power modes row * (sight modes row).height -
      power modes row * (axis.height + (1+axis.height)/2) +
      power modes row * (sight modes row).cosine axis * axis.height) ≤ credit modes row second := by
    have pos : 0 ≤ power modes row * device.noise second := by
      unfold power intensity noise
      exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
    have step := mul_le_mul_of_nonneg_left ((sight modes row).correlation axis) pos
    unfold credit
    dsimp [axis] at step ⊢
    linarith only [step]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun row _ => lower row)
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, heightSum, ← sum_mul, ← sum_mul,
    powerSum, cosineSum]
  unfold axis; ring

theorem creditBound : 3 * bias modes - 1 ≤ ∑ first, ∑ second, credit modes first second := by
  rw [sum_comm]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun row _ => creditLower modes row)
  rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum, show ∑ row, device.noise row = 1 from device.normalized]
  unfold bias; ring

def baseline (first second : Fin size) := pairScore modes (sight modes first) 1 1 first second

theorem baselineSum : ∑ first, ∑ second, baseline modes first second = 24 := by
  simp only [baseline, firstScore modes 1 1 (by norm_num), one_pow, sub_self, mul_zero,
    zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, ← mul_sum, powerSum]
  norm_num

theorem scoreSwap (axis : Axis) (first second : Fin size) :
    pairScore modes axis 1 1 first second = pairScore modes axis 1 1 second first := by
  apply Complex.ofReal_injective
  rw [pairDecompose, pairDecompose]
  ring

theorem pairUpper (first second : Fin size) :
    (baseline modes first second + baseline modes second first)/2 +
      2 * (credit modes first second + credit modes second first) ≤
    24 * ∑ third, ∑ fourth, (triplet modes (first,second,third,fourth)).spin := by
  let cap := 24 * ∑ third, ∑ fourth, (triplet modes (first,second,third,fourth)).spin
  have bound (axis : Axis) : pairScore modes axis 1 1 first second ≤ cap := by
    have eq := sum_le_sum (s := univ) fun third _ => sum_le_sum (s := univ) fun fourth _ =>
      readoutSpin modes axis (first,second,third,fourth)
    simp only [← mul_sum] at eq
    unfold cap pairScore
    linarith
  let left := sight modes first
  let right := sight modes second
  have low : 0 ≤ 2 + (left.height - right.height) := by linarith [left.range, right.range]
  have high : 0 ≤ 2 - (left.height - right.height) := by linarith [left.range, right.range]
  have diff : (left.height - right.height) *
      (pairScore modes left 1 1 first second - pairScore modes right 1 1 first second) =
      8 * (credit modes first second + credit modes second first) := by
    unfold left right credit
    rw [scoreDifference, Axis.flip (sight modes second)]
    ring
  unfold baseline
  rw [scoreSwap modes (sight modes second)]
  change (pairScore modes left 1 1 first second + pairScore modes right 1 1 first second)/2 + _ ≤ cap
  linarith only [diff, mul_le_mul_of_nonneg_left (bound left) low,
    mul_le_mul_of_nonneg_left (bound right) high]

theorem secondWitness : 1 + (∑ first, ∑ second, credit modes first second)/6 ≤
    ∑ slots, (triplet modes slots).spin := by
  have bound := sum_le_sum (s := univ) fun first _ => sum_le_sum (s := univ) fun second _ =>
    pairUpper modes first second
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, baselineSum modes] at bound
  rw [sum_comm (f := fun first second => baseline modes second first), baselineSum,
    sum_comm (f := fun first second => credit modes second first)] at bound
  simp only [Fintype.sum_prod_type]
  linarith

end P80.Device
