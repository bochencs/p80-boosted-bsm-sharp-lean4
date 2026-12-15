module

public import P80.Projection

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical
open scoped ComplexConjugate

variable {size : ℕ} {device : Device size} (modes : device.Modes)

def block (side : Bool) (first second : Fin 2) :=
  coord modes side 0 first * conj (coord modes side 0 second) +
  coord modes side 1 first * conj (coord modes side 1 second)

theorem blockSelf (side : Bool) (index : Fin 2) :
    block modes side index index = (strength modes side index : ℂ) := by
  simp [block, strength, Complex.mul_conj']

theorem proportional (balanced : Balanced modes) (positive : 0 < device.restricted false) :
    ∃ scalar : ℝ, ∀ first second,
      block modes true first second = (scalar : ℂ) * block modes false first second := by
  let delta := wedge (coord modes false 0) (coord modes false 1)
  let weight := ‖relative modes 0 0‖^2 + ‖relative modes 1 0‖^2
  have nz : delta ≠ 0 := by simpa [restrictedDet modes, delta] using positive.ne'
  have expand (rail index) : delta * coord modes true rail index =
      relative modes rail 0 * coord modes false 0 index +
      relative modes rail 1 * coord modes false 1 index := by
    fin_cases index <;> simp [delta, relative, wedge] <;> ring
  have low : relative modes 0 0 * conj (relative modes 0 0) +
      relative modes 1 0 * conj (relative modes 1 0) = (weight : ℂ) := by
    simp [weight, Complex.mul_conj']
  have high : relative modes 0 1 * conj (relative modes 0 1) +
      relative modes 1 1 * conj (relative modes 1 1) = (weight : ℂ) := by
    simp [weight, balanced.2, Complex.mul_conj']
  have cross := balanced.1
  have reverse := congrArg (starRingEnd ℂ) cross
  simp only [map_add, map_mul, starRingEnd_self_apply, map_zero] at reverse
  refine ⟨weight / ‖delta‖^2, fun first second => ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', div_mul_eq_mul_div,
    eq_div_iff (mul_ne_zero nz ((map_ne_zero _).mpr nz))]
  have factor (left right : ℂ) : left * conj right * (delta * conj delta) =
      delta * left * conj (delta * right) := by rw [map_mul]; ring
  unfold block
  rw [add_mul, factor, factor, expand, expand, expand, expand]
  simp only [map_add, map_mul]
  linear_combination coord modes false 0 first * conj (coord modes false 0 second) * low +
    coord modes false 1 first * conj (coord modes false 1 second) * high +
    coord modes false 0 first * conj (coord modes false 1 second) * cross +
    coord modes false 1 first * conj (coord modes false 0 second) * reverse

theorem volumeProduct (side : Bool) (diag : diagonal modes side) :
    device.restricted side = strength modes side 0 * strength modes side 1 := by
  apply Complex.ofReal_injective
  rw [restrictedDet modes, Complex.ofReal_mul, ← blockSelf, ← blockSelf,
    Complex.ofReal_pow, ← Complex.mul_conj']
  unfold wedge block
  rw [map_sub, map_mul, map_mul]
  unfold diagonal at diag
  linear_combination -(coord modes side 0 1 * conj (coord modes side 0 0) +
    coord modes side 1 1 * conj (coord modes side 1 0)) * diag

theorem blockNorm (side : Bool) (diag : diagonal modes side) (left right : ℂ) :
    ‖coord modes side 0 0 * left + coord modes side 0 1 * right‖^2 +
    ‖coord modes side 1 0 * left + coord modes side 1 1 * right‖^2 =
    strength modes side 0 * ‖left‖^2 + strength modes side 1 * ‖right‖^2 := by
  apply Complex.ofReal_injective
  unfold diagonal at diag
  have reverse := congrArg (starRingEnd ℂ) diag
  simp only [map_add, map_mul, starRingEnd_self_apply, map_zero] at reverse
  simp only [strength, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    ← Complex.mul_conj', map_add, map_mul]
  linear_combination left * conj right * diag + right * conj left * reverse

theorem outputMass (left : diagonal modes false) (right : diagonal modes true)
    (slots : Slots size) (hit : device.inside slots) :
    ∑ rail, ‖device.output slots rail‖^2 =
    strength modes false 0 * (strength modes true 0 * ‖entry modes slots 0 0‖^2 +
      strength modes true 1 * ‖entry modes slots 0 1‖^2) +
    strength modes false 1 * (strength modes true 0 * ‖entry modes slots 0 1‖^2 +
      strength modes true 1 * ‖entry modes slots 1 1‖^2) := by
  have expand (first second) : device.output slots (first,second) =
      coord modes false first 0 * (coord modes true second 0 * entry modes slots 0 0 +
        coord modes true second 1 * entry modes slots 0 1) +
      coord modes false first 1 * (coord modes true second 0 * entry modes slots 0 1 +
        coord modes true second 1 * entry modes slots 1 1) := by
    rw [outputExpansion modes slots hit]
    dsimp
    ring
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [Fin.sum_univ_two, expand, blockNorm modes false left]
  rw [add_add_add_comm, ← mul_add, ← mul_add, blockNorm modes true right, blockNorm modes true right]

theorem isolatedMass {basis : BellBasis} {values : ProductRow} {label : Fin 4}
    (unique : UniqueLabel basis values label) : ∑ rail, ‖values rail‖^2 = 2 * ‖det values‖ := by
  obtain ⟨one,two,three,four⟩ := bellDual basis label
  have zero : residual (basis.coeff label) = 0 := by
    unfold residual
    rw [sub_eq_zero.mpr one, add_eq_zero_iff_eq_neg.mpr two,
      add_eq_zero_iff_eq_neg.mpr three, sub_eq_zero.mpr four]
    simp
  rw [residualEq, basis.entangled] at zero
  have unit : ∑ rail, ‖basis.coeff label rail‖^2 = 1 := by linarith
  have cost := determinantCost unique
  simp only [isolated unique, norm_mul, RCLike.norm_conj, mul_pow, ← sum_mul, unit]
  linarith

theorem discriminant (first mid last : ℂ) (ratio : ℝ) :
    (‖first‖^2 + 2*ratio*‖mid‖^2 + ratio^2*‖last‖^2)^2 -
      4*ratio^2*‖first*last - mid^2‖^2 =
    (‖first‖^2 - ratio^2*‖last‖^2)^2 +
      4*ratio*‖first * conj mid + (ratio : ℂ) * (mid * conj last)‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, ← Complex.mul_conj', map_add, map_sub,
    map_mul, map_pow, starRingEnd_self_apply, Complex.conj_ofReal]
  ring

theorem zeroSpin (slots : Slots size) (ratio : ℝ) (pos : 0 < ratio)
    (equal : (triplet modes slots).filtered ratio = ratio *
      ‖entry modes slots 0 0 * entry modes slots 1 1 - entry modes slots 0 1 ^ 2‖) :
    (triplet modes slots).zeroFiltered ratio := by
  have eq := discriminant (entry modes slots 0 0) (entry modes slots 0 1) (entry modes slots 1 1) ratio
  simp [Triplet.filtered, triplet, div_pow, Complex.norm_real,
    Real.sq_sqrt, abs_of_nonneg (Real.sqrt_nonneg _)] at equal
  have ident : ‖entry modes slots 0 0‖^2 + 2*ratio*‖entry modes slots 0 1‖^2 +
      ratio^2*‖entry modes slots 1 1‖^2 = 2*ratio*
        ‖entry modes slots 0 0 * entry modes slots 1 1 - entry modes slots 0 1 ^ 2‖ := by linarith
  rw [ident, mul_pow, mul_pow, show (2:ℝ)^2 = 4 by norm_num, sub_self, eq_comm,
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at eq
  have diag := sq_eq_zero_iff.mp eq.1
  have cross := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp eq.2).resolve_left (by positivity)))
  constructor
  · simp [triplet, div_pow, Complex.norm_real, Real.sq_sqrt, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  · simp only [triplet, map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc']
    congr 1
    linear_combination cross

theorem strengthsPositive (side : Bool) (diag : diagonal modes side)
    (pos : 0 < device.restricted side) (index : Fin 2) : 0 < strength modes side index := by
  rw [volumeProduct modes side diag] at pos
  have low (rail) : 0 ≤ strength modes side rail := by unfold strength; positivity
  fin_cases index
  · exact pos_of_mul_pos_left pos (low _)
  · exact pos_of_mul_pos_right pos (low _)

theorem filterParameters (basis : BellBasis) (decode : Slots size → Option (Fin 4))
    (valid : Unambiguous device basis decode) (positive : ∀ side, 0 < device.restricted side)
    (large : device.coupling < device.innerScore decode) (diag : diagonal modes false)
    (ordered : strength modes false 1 ≤ strength modes false 0) :
    ∃ peak ratio : ℝ, 0 < peak ∧ peak ≤ 1/4 ∧ 0 < ratio ∧ ratio ≤ 1 ∧
      device.coupling = peak * ratio ∧
      2 * device.innerScore decode = peak * ∑ slots ∈ device.chosen decode,
        (triplet modes slots).filtered ratio ∧
      ∀ slots ∈ device.chosen decode, (triplet modes slots).zeroFiltered ratio := by
  obtain ⟨scalar, prop⟩ := proportional modes (balanceRequired modes basis decode valid
    (positive false) large) (positive false)
  have other : diagonal modes true := by
    change block modes true 0 1 = 0
    rw [prop, show block modes false 0 1 = 0 from diag, mul_zero]
  have scale (index) : strength modes true index = scalar * strength modes false index := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← blockSelf, ← blockSelf, prop]
  have left := strengthsPositive modes false diag (positive false)
  have right := strengthsPositive modes true other (positive true)
  let peak := strength modes false 0 * strength modes true 0
  let ratio := strength modes false 1 / strength modes false 0
  have lo : 0 < ratio := div_pos (left _) (left _)
  have hi : ratio ≤ 1 := (div_le_one (left _)).mpr ordered
  have cap : peak ≤ 1/4 := by
    unfold peak
    nlinarith [strengthCap modes 0, left 0, right 0,
      sq_nonneg (strength modes false 0 - strength modes true 0)]
  have peakPos : 0 < peak := mul_pos (left _) (right _)
  have first : strength modes false 1 = ratio * strength modes false 0 :=
    (div_mul_cancel₀ _ (left 0).ne').symm
  have second : strength modes true 1 = ratio * strength modes true 0 := by
    rw [scale, scale, first]; ring
  have factor : device.coupling = peak * ratio := by
    rw [coupling, volumeProduct modes false diag, volumeProduct modes true other, first, second,
      show strength modes false 0 * (ratio * strength modes false 0) *
        (strength modes true 0 * (ratio * strength modes true 0)) = (peak * ratio)^2 by
          unfold peak; ring, Real.sqrt_sq (by positivity)]
  have cost (slots) (member : slots ∈ device.chosen decode) :
      ‖det (device.output slots)‖ = peak * (triplet modes slots).filtered ratio := by
    obtain ⟨hit, chosenSlot⟩ := (mem_filter.mp member).2
    obtain ⟨label, found⟩ := Option.isSome_iff_exists.mp chosenSlot
    have mass := isolatedMass (valid slots label found)
    rw [outputMass modes diag other slots hit, first, second] at mass
    simp [peak, triplet, Triplet.filtered, div_pow, Complex.norm_real, Real.sq_sqrt,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  refine ⟨peak,ratio,peakPos,cap,lo,hi,factor,?_,?_⟩
  · rw [innerScore, ← sum_filter, mul_sum, mul_sum]
    apply sum_congr rfl
    intro slots member
    rw [cost slots member]; ring
  · intro slots member
    apply zeroSpin modes slots ratio lo
    apply mul_left_cancel₀ peakPos.ne'
    rw [← cost slots member, determinantTransfer modes slots (mem_filter.mp member).2.1,
      factor, mul_assoc]

end P80.Device
