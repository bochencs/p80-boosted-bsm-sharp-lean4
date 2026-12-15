module

public import P80.Optimum
import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical Module
open scoped ComplexConjugate InnerProductSpace

variable {size : ℕ} (device : Device size)

abbrev ModeSpace (size : ℕ) := EuclideanSpace ℂ (Fin size)

def cut (index : Bool × Fin 2) : ModeSpace size := WithLp.toLp 2 fun row =>
  if row ∈ device.footprint then device.column index.1 index.2 row else 0

def imageSpace := Submodule.span ℂ (Set.range device.cut)

theorem modeProperties (mode : device.imageSpace) :
    (∀ row ∉ device.footprint, mode.val row = 0) ∧
    ∀ other, ∑ row, conj (mode.val row) * device.anc row other = 0 := by
  obtain ⟨mode, member⟩ := mode
  change (∀ row ∉ device.footprint, mode row = 0) ∧
    ∀ other, ∑ row, conj (mode row) * device.anc row other = 0
  induction member using Submodule.span_induction with
  | mem vector hit =>
    obtain ⟨index, rfl⟩ := hit
    refine ⟨fun row absent => by simp [cut, absent], fun other => ?_⟩
    refine Eq.trans (sum_congr rfl ?_) (device.orthogonal index.1 index.2 other)
    intro row _
    by_cases inside : row ∈ device.footprint
    · simp [cut, inside]
    · simp [device.absent inside]
  | zero => simp
  | add left right _ _ first second =>
    exact ⟨fun row hit => by simp [first.1 row hit, second.1 row hit],
      fun other => by simp [add_mul, sum_add_distrib, first.2, second.2]⟩
  | smul scalar vector _ prop =>
    exact ⟨fun row hit => by simp [prop.1 row hit],
      fun other => by simp [mul_assoc, ← mul_sum, prop.2]⟩

theorem dimension (rank : device.coupled) (positive : 0 < device.restricted false) :
    finrank ℂ device.imageSpace = 2 := by
  obtain ⟨frame, coords, factor⟩ := rank
  let generators : Fin 2 → ModeSpace size := fun index => WithLp.toLp 2 fun row =>
    if row ∈ device.footprint then frame row index else 0
  have sub : device.imageSpace ≤ Submodule.span ℂ (Set.range generators) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨col, rfl⟩
    have rep : device.cut col = ∑ index, coords col.1 col.2 index • generators index := by
      ext row
      by_cases hit : row ∈ device.footprint
      · simp [cut, generators, hit, factor row (mem_filter.mp hit).2, mul_comm]
      · simp [cut, generators, hit]
    rw [rep]
    exact Submodule.sum_mem _ fun index _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self index))
  have upper := (Submodule.finrank_mono sub).trans (finrank_range_le_card (R := ℂ) generators)
  rw [Fintype.card_fin] at upper
  by_contra ne
  let basis := stdOrthonormalBasis ℂ device.imageSpace
  let col := fun rail : Fin 2 => (⟨device.cut (false,rail),
    Submodule.subset_span (Set.mem_range_self _)⟩ : device.imageSpace)
  have rep (row) (hit : row ∈ device.footprint) (rail) : device.rows false row rail =
      ∑ index, basis.repr (col rail) index * (basis index).val row := by
    have eq := congrArg (fun vec : device.imageSpace => vec.val row) (basis.sum_repr (col rail))
    simpa [rows, col, cut, hit] using eq.symm
  have vanish : ∑ pair ∈ device.footprint ×ˢ device.footprint,
      area (device.rows false) pair ^ 2 = 0 := by
    apply sum_eq_zero
    rintro ⟨first,second⟩ hit
    obtain ⟨left,right⟩ := mem_product.mp hit
    simp only [area, wedge, rep first left, rep second right]
    generalize basis.repr (col 0) = coeff₀
    generalize basis.repr (col 1) = coeff₁
    have small : Subsingleton (Fin (finrank ℂ device.imageSpace)) :=
      ⟨fun one two => Fin.ext (by omega)⟩
    have eq : (∑ index, coeff₀ index * (basis index).val first) *
        (∑ index, coeff₁ index * (basis index).val second) =
        (∑ index, coeff₁ index * (basis index).val first) *
        (∑ index, coeff₀ index * (basis index).val second) := by
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro one _
      apply sum_congr rfl
      intro two _
      rw [Subsingleton.elim one two]
      ring
    simp [eq]
  rw [binet, ← restricted] at vanish
  linarith

abbrev Modes := OrthonormalBasis (Fin 2) ℂ device.imageSpace

theorem modesExist (rank : device.coupled) (positive : 0 < device.restricted false) :
    Nonempty device.Modes := by
  exact ⟨(stdOrthonormalBasis ℂ device.imageSpace).reindex
    (finCongr (device.dimension rank positive))⟩

variable {device} (modes : device.Modes)

def amplitude (row : Fin size) : Spinor := fun index => (modes index).val row

def coord (side : Bool) (rail : Fin 2) : Spinor := modes.repr
  ⟨device.cut (side,rail), Submodule.subset_span (Set.mem_range_self _)⟩

theorem resolve (side : Bool) (rail : Fin 2) (row) (hit : row ∈ device.footprint) :
    device.column side rail row = coord modes side rail 0 * amplitude modes row 0 +
      coord modes side rail 1 * amplitude modes row 1 := by
  let vec : device.imageSpace := ⟨device.cut (side,rail), Submodule.subset_span (Set.mem_range_self _)⟩
  have eq := congrArg (fun value : device.imageSpace => value.val row) (modes.sum_repr vec)
  simpa [vec, cut, hit, coord, amplitude] using eq.symm

theorem modeGram (first second : Fin 2) : gram univ (amplitude modes) first second =
    if second = first then 1 else 0 := by
  have eq : ⟪(modes second).val, (modes first).val⟫_ℂ = _ :=
    orthonormal_iff_ite.mp modes.orthonormal second first
  simpa [gram, amplitude, PiLp.inner_apply, RCLike.inner_apply] using eq

theorem restrictedDet (side : Bool) : device.restricted side =
    ‖wedge (coord modes side 0) (coord modes side 1)‖^2 := by
  have vol : volume device.footprint (amplitude modes) = 1 := by
    have eq (first second) : gram device.footprint (amplitude modes) first second =
        gram univ (amplitude modes) first second := by
      apply sum_subset (subset_univ _)
      intro row _ outside
      simp [amplitude, (device.modeProperties (modes first)).1 row outside]
    simp [volume, eq, modeGram]
  have expand (pair) (hit : pair ∈ device.footprint ×ˢ device.footprint) :
      area (device.rows side) pair ^ 2 = area (amplitude modes) pair ^ 2 *
        ‖wedge (coord modes side 0) (coord modes side 1)‖^2 := by
    obtain ⟨left,right⟩ := mem_product.mp hit
    unfold area
    rw [← mul_pow, ← norm_mul]
    congr 2
    simp only [wedge, rows, resolve modes side _ _ left, resolve modes side _ _ right]
    ring
  have eq := sum_congr rfl expand
  rw [binet, ← sum_mul, binet, vol, ← restricted] at eq
  linarith

def kernelPair (first second : Fin 2) : Two size := fun left right =>
  amplitude modes left first * amplitude modes right second +
  amplitude modes right first * amplitude modes left second

def entry (slots : Slots size) (first second : Fin 2) :=
  shuffle (kernelPair modes first second) device.anc slots / (Real.sqrt 12 : ℂ)

theorem entrySymm (slots : Slots size) (first second : Fin 2) :
    entry modes slots first second = entry modes slots second first := by
  have sym : kernelPair modes first second = kernelPair modes second first := by
    funext left right
    unfold kernelPair
    ring
  rw [entry, sym, entry]

theorem outputExpansion (slots : Slots size) (hit : device.inside slots) (rail : Rail) :
    device.output slots rail =
    coord modes false rail.1 0 * coord modes true rail.2 0 * entry modes slots 0 0 +
    (coord modes false rail.1 0 * coord modes true rail.2 1 +
      coord modes false rail.1 1 * coord modes true rail.2 0) * entry modes slots 0 1 +
    coord modes false rail.1 1 * coord modes true rail.2 1 * entry modes slots 1 1 := by
  rcases slots with ⟨one,two,three,four⟩
  obtain ⟨hit₁,hit₂,hit₃,hit₄⟩ := hit
  simp only [output, entry, shuffle, kernelPair, resolve modes _ _ one hit₁,
    resolve modes _ _ two hit₂, resolve modes _ _ three hit₃, resolve modes _ _ four hit₄]
  ring

theorem determinantTransfer (slots : Slots size) (hit : device.inside slots) :
    ‖det (device.output slots)‖ = device.coupling *
      ‖entry modes slots 0 0 * entry modes slots 1 1 - entry modes slots 0 1 ^ 2‖ := by
  have eq : det (device.output slots) =
      wedge (coord modes false 0) (coord modes false 1) *
      wedge (coord modes true 0) (coord modes true 1) *
      (entry modes slots 0 0 * entry modes slots 1 1 - entry modes slots 0 1 ^ 2) := by
    simp only [det, outputExpansion modes slots hit, wedge]
    ring
  rw [eq, norm_mul, norm_mul, coupling, restrictedDet modes, restrictedDet modes,
    ← mul_pow, Real.sqrt_sq (by positivity)]

theorem modeNorm (left right : ℂ) :
    ∑ row, ‖left * amplitude modes row 0 + right * amplitude modes row 1‖^2 =
      ‖left‖^2 + ‖right‖^2 := by
  have expand (first second : ℂ) : ((‖left * first + right * second‖^2 : ℝ) : ℂ) =
      left * conj left * (first * conj first) + right * conj right * (second * conj second) +
      left * conj right * (first * conj second) + right * conj left * (second * conj first) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_add, map_mul, map_mul]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have identity := modeGram modes
  unfold gram at identity
  simp only [expand, sum_add_distrib, ← mul_sum, identity]
  simp [Complex.mul_conj']

theorem kernelSeparate (first second : Fin 2) :
    Separate (kernelPair modes first second) device.anc := by
  have orth (index other) : ∑ row, conj (amplitude modes row index) * device.anc row other = 0 :=
    (device.modeProperties (modes index)).2 other
  have flip (row fixed other) : conj (amplitude modes row first) *
      conj (amplitude modes fixed second) * device.anc row other =
      conj (amplitude modes fixed second) * (conj (amplitude modes row first) * device.anc row other) := by ring
  constructor <;> intro fixed other <;>
    simp only [kernelPair, map_add, map_mul, add_mul, flip, mul_assoc, sum_add_distrib,
      ← mul_sum, orth, mul_zero, add_zero]

theorem energy (left mid right : ℂ) :
    ∑ slots, ‖left * entry modes slots 0 0 + mid * entry modes slots 0 1 +
      right * entry modes slots 1 1‖^2 = 2 * ‖left‖^2 + ‖mid‖^2 + 2 * ‖right‖^2 := by
  let signal : Two size := fun first second =>
    left * kernelPair modes 0 0 first second + mid * kernelPair modes 0 1 first second +
    right * kernelPair modes 1 1 first second
  have sep : Separate signal device.anc := by
    constructor
    · intro fixed other
      simp only [signal, map_add, map_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
        (kernelSeparate modes _ _).1, mul_zero, add_zero]
    · intro fixed other
      simp only [signal, map_add, map_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
        (kernelSeparate modes _ _).2, mul_zero, add_zero]
  have expand (first second) : signal first second =
      (2 * left * amplitude modes first 0 + mid * amplitude modes first 1) * amplitude modes second 0 +
      (mid * amplitude modes first 0 + 2 * right * amplitude modes first 1) * amplitude modes second 1 := by
    unfold signal kernelPair
    ring
  have combine (slots) : left * entry modes slots 0 0 + mid * entry modes slots 0 1 +
      right * entry modes slots 1 1 = shuffle signal device.anc slots / (Real.sqrt 12 : ℂ) := by
    rcases slots with ⟨one,two,three,four⟩
    simp only [entry, shuffle, signal]
    ring
  simp only [combine, norm_div, div_pow, ← sum_div, shuffleNorm signal device.anc sep
    device.bosonic device.normalized, expand, modeNorm, sum_add_distrib]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num), norm_mul, norm_mul, Complex.norm_ofNat]
  ring

def triplet (slots : Slots size) : Triplet :=
  ⟨entry modes slots 0 0 / (Real.sqrt 2 : ℂ), entry modes slots 0 1,
    entry modes slots 1 1 / (Real.sqrt 2 : ℂ)⟩

theorem frameNorm : (∑ slots, ‖(triplet modes slots).plus‖^2 = 1) ∧
    (∑ slots, ‖(triplet modes slots).middle‖^2 = 1) ∧
    (∑ slots, ‖(triplet modes slots).minus‖^2 = 1) := by
  have left := energy modes 1 0 0
  have mid := energy modes 0 1 0
  have right := energy modes 0 0 1
  norm_num at left mid right
  simp [triplet, div_pow, ← sum_div, left, mid, right, Complex.norm_real,
    Real.sq_sqrt, abs_of_nonneg (Real.sqrt_nonneg _)]

def chosen (device : Device size) (decode : Slots size → Option (Fin 4)) :=
  univ.filter fun slots => device.inside slots ∧ (decode slots).isSome

def rowMass (slots : Slots size) :=
  ‖entry modes slots 0 0‖^2 / 2 + ‖entry modes slots 0 1‖^2 + ‖entry modes slots 1 1‖^2 / 2

theorem totalMass : ∑ slots, rowMass modes slots = 3 := by
  obtain ⟨left,mid,right⟩ := frameNorm modes
  simp [triplet, div_pow, Complex.norm_real, Real.sq_sqrt,
    abs_of_nonneg (Real.sqrt_nonneg _)] at left mid right
  rw [show (∑ slots, rowMass modes slots) = _ from sum_add_distrib, sum_add_distrib,
    left, mid, right]
  norm_num

theorem insideCost (decode : Slots size → Option (Fin 4)) :
    2 * device.innerScore decode ≤ device.coupling *
      ∑ slots ∈ device.chosen decode, rowMass modes slots := by
  rw [innerScore, ← sum_filter, mul_sum, mul_sum]
  apply sum_le_sum
  intro slots hit
  rw [determinantTransfer modes slots (mem_filter.mp hit).2.1, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_pow, rowMass]
  nlinarith [sq_nonneg (‖entry modes slots 0 0‖ - ‖entry modes slots 1 1‖)]

theorem projectedMass (decode : Slots size → Option (Fin 4)) (left mid right : ℂ)
    (nonzero : left ≠ 0 ∨ mid ≠ 0 ∨ right ≠ 0)
    (vanish : ∀ slots ∈ device.chosen decode, left * entry modes slots 0 0 +
      mid * entry modes slots 0 1 + right * entry modes slots 1 1 = 0) :
    device.innerScore decode ≤ device.coupling := by
  let weight := 2 * ‖left‖^2 + ‖mid‖^2 + 2 * ‖right‖^2
  have pos : 0 < weight := by unfold weight; rcases nonzero with h | h | h <;> positivity
  let test := fun slots => left * entry modes slots 0 0 + mid * entry modes slots 0 1 +
      right * entry modes slots 1 1
  have upper (slots) : ‖test slots‖^2 ≤ weight * rowMass modes slots := by
    have triangle := (norm_add_le (left * entry modes slots 0 0 + mid * entry modes slots 0 1)
      (right * entry modes slots 1 1)).trans (add_le_add_left (norm_add_le _ _) _)
    rw [norm_mul, norm_mul, norm_mul] at triangle
    refine (pow_le_pow_left₀ (norm_nonneg _) triangle 2).trans ?_
    unfold weight rowMass
    nlinarith only [sq_nonneg (2*‖left‖*‖entry modes slots 0 1‖ - ‖mid‖*‖entry modes slots 0 0‖),
      sq_nonneg (2*‖right‖*‖entry modes slots 0 1‖ - ‖mid‖*‖entry modes slots 1 1‖),
      sq_nonneg (‖left‖*‖entry modes slots 1 1‖ - ‖right‖*‖entry modes slots 0 0‖)]
  have bound := sum_le_sum (s := univ \ device.chosen decode) (fun slots _ => upper slots)
  have zero : ∑ slots ∈ device.chosen decode, ‖test slots‖^2 = 0 := by
    apply sum_eq_zero
    intro slots member
    simp [test, vanish slots member]
  rw [← mul_sum, sum_sdiff_eq_sub (subset_univ _), sum_sdiff_eq_sub (subset_univ _),
    zero, sub_zero, totalMass, show ∑ slots, ‖test slots‖^2 = weight from energy modes left mid right] at bound
  have cap : ∑ slots ∈ device.chosen decode, rowMass modes slots ≤ 2 := by
    have low := (le_mul_iff_one_le_right pos).mp bound
    linarith
  linarith [insideCost modes decode, mul_le_mul_of_nonneg_left cap
    (show 0 ≤ device.coupling from Real.sqrt_nonneg _)]

def residual (values : ProductRow) :=
  ‖values (0,0) - 2 * det values * conj (values (1,1))‖^2 +
  ‖values (0,1) + 2 * det values * conj (values (1,0))‖^2 +
  ‖values (1,0) + 2 * det values * conj (values (0,1))‖^2 +
  ‖values (1,1) - 2 * det values * conj (values (0,0))‖^2

theorem residualEq (values : ProductRow) : residual values =
    (1 + 4 * ‖det values‖^2) * (∑ rail, ‖values rail‖^2) - 8 * ‖det values‖^2 := by
  apply Complex.ofReal_injective
  simp only [residual, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
    Complex.ofReal_ofNat, ← Complex.mul_conj', map_add, map_sub, map_mul, map_ofNat,
    starRingEnd_self_apply, det]
  ring

theorem bellDual (basis : BellBasis) (label : Fin 4) :
    let value := basis.coeff label
    value (0,0) = 2 * det value * conj (value (1,1)) ∧
    value (0,1) = -(2 * det value * conj (value (1,0))) ∧
    value (1,0) = -(2 * det value * conj (value (0,1))) ∧
    value (1,1) = 2 * det value * conj (value (0,0)) := by
  have column (rail) : ∑ index, ‖basis.coeff index rail‖^2 = 1 := by
    apply Complex.ofReal_injective
    simpa [mul_comm, Complex.mul_conj'] using basis.complete rail rail
  have total : ∑ index, residual (basis.coeff index) = 0 := by
    simp only [residualEq, basis.entangled, sum_sub_distrib, ← mul_sum]
    rw [sum_comm]
    norm_num [column]
  have pos (index) (_ : index ∈ univ) : 0 ≤ residual (basis.coeff index) := by
    unfold residual; positivity
  have zero := (sum_eq_zero_iff_of_nonneg pos).mp total label (mem_univ _)
  unfold residual at zero
  rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity),
    add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at zero
  simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at zero
  exact ⟨zero.1.1.1,zero.1.1.2,zero.1.2,zero.2⟩

theorem dualConstraint {basis : BellBasis} {label : Fin 4} {values : ProductRow}
    (unique : UniqueLabel basis values label) (first second third fourth : ℂ)
    (relation : first * values (0,0) + second * values (0,1) +
      third * values (1,0) + fourth * values (1,1) = 0) :
    conj fourth * values (0,0) - conj third * values (0,1) -
      conj second * values (1,0) + conj first * values (1,1) = 0 := by
  obtain ⟨one,two,three,four⟩ := bellDual basis label
  simp only [isolated unique] at relation ⊢
  by_cases vanishes : response basis values label = 0
  · simp [vanishes]
  have eq := congrArg (starRingEnd ℂ) relation
  simp only [map_add, map_mul, starRingEnd_self_apply, map_zero] at eq
  rw [one,two] at eq
  nth_rw 2 [three] at eq
  nth_rw 2 [four] at eq
  have nz : det (basis.coeff label) ≠ 0 := norm_ne_zero_iff.mp (by rw [basis.entangled]; norm_num)
  apply mul_left_cancel₀ (show 2 * det (basis.coeff label) * conj (response basis values label) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) nz) ((map_ne_zero _).mpr vanishes))
  linear_combination response basis values label * eq

def form (slots : Slots size) (first second : Fin 2) :=
  coord modes false first 0 * coord modes false second 0 * entry modes slots 0 0 +
  (coord modes false first 0 * coord modes false second 1 +
    coord modes false first 1 * coord modes false second 0) * entry modes slots 0 1 +
  coord modes false first 1 * coord modes false second 1 * entry modes slots 1 1

theorem formSpans (decode : Slots size → Option (Fin 4))
    (positive : 0 < device.restricted false) (large : device.coupling < device.innerScore decode)
    (left mid right : ℂ) (zero : ∀ slots ∈ device.chosen decode,
      left * form modes slots 0 0 + mid * form modes slots 0 1 + right * form modes slots 1 1 = 0) :
    left = 0 ∧ mid = 0 ∧ right = 0 := by
  let first := coord modes false 0 0
  let second := coord modes false 0 1
  let third := coord modes false 1 0
  let fourth := coord modes false 1 1
  let low := left * first^2 + mid * first * third + right * third^2
  let cross := 2*left*first*second + mid*(first*fourth + second*third) + 2*right*third*fourth
  let high := left * second^2 + mid * second * fourth + right * fourth^2
  have eq : ¬ (low ≠ 0 ∨ cross ≠ 0 ∨ high ≠ 0) := by
    intro ne
    apply large.not_ge (projectedMass modes decode low cross high ne ?_)
    intro slots hit
    refine Eq.trans ?_ (zero slots hit)
    unfold form low cross high first second third fourth
    ring
  push Not at eq
  obtain ⟨lowEq,crossEq,highEq⟩ := eq
  unfold low at lowEq
  unfold cross at crossEq
  unfold high at highEq
  have nz : (first*fourth-second*third)^2 ≠ 0 := by
    rw [restrictedDet modes] at positive
    apply pow_ne_zero
    simpa [wedge, first, second, third, fourth] using positive.ne'
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ nz
  · linear_combination fourth^2 * lowEq - third*fourth * crossEq + third^2 * highEq
  · linear_combination -2*second*fourth * lowEq + (first*fourth+second*third) * crossEq -
      2*first*third * highEq
  · linear_combination second^2 * lowEq - first*second * crossEq + first^2 * highEq

def relative (row col : Fin 2) := if col = 0 then
    wedge (coord modes true row) (coord modes false 1)
  else wedge (coord modes false 0) (coord modes true row)

def Balanced : Prop :=
  conj (relative modes 0 1) * relative modes 0 0 +
    conj (relative modes 1 1) * relative modes 1 0 = 0 ∧
  ‖relative modes 0 0‖^2 + ‖relative modes 1 0‖^2 =
    ‖relative modes 0 1‖^2 + ‖relative modes 1 1‖^2

theorem relativeOutput (slots : Slots size) (hit : device.inside slots) (first second : Fin 2) :
    wedge (coord modes false 0) (coord modes false 1) * device.output slots (first,second) =
      form modes slots first 0 * relative modes second 0 +
      form modes slots first 1 * relative modes second 1 := by
  rw [outputExpansion modes slots hit]
  simp [form, relative, wedge]
  ring

theorem balanceRequired (basis : BellBasis) (decode : Slots size → Option (Fin 4))
    (valid : Unambiguous device basis decode) (positive : 0 < device.restricted false)
    (large : device.coupling < device.innerScore decode) : Balanced modes := by
  let first := relative modes 0 0
  let second := relative modes 0 1
  let third := relative modes 1 0
  let fourth := relative modes 1 1
  have spans := formSpans modes decode positive large
    (conj second * first + conj fourth * third)
    (conj second * second + conj fourth * fourth - conj first * first - conj third * third)
    (-(conj first * second + conj third * fourth))
  have vanish (slots) (chosenSlot : slots ∈ device.chosen decode) :
      (conj second * first + conj fourth * third) * form modes slots 0 0 +
      (conj second * second + conj fourth * fourth - conj first * first - conj third * third) *
        form modes slots 0 1 + -(conj first * second + conj third * fourth) * form modes slots 1 1 = 0 := by
    obtain ⟨hit, someLabel⟩ := (mem_filter.mp chosenSlot).2
    obtain ⟨label,found⟩ := Option.isSome_iff_exists.mp someLabel
    let delta := wedge (coord modes false 0) (coord modes false 1)
    have nz : delta ≠ 0 := by
      rw [restrictedDet modes] at positive
      intro zero
      change 0 < ‖delta‖^2 at positive
      simp [zero] at positive
    have sym : form modes slots 1 0 = form modes slots 0 1 := by unfold form; ring
    have relation : -third * device.output slots (0,0) + first * device.output slots (0,1) +
        -fourth * device.output slots (1,0) + second * device.output slots (1,1) = 0 := by
      apply mul_left_cancel₀ nz
      unfold delta first second third fourth
      simp only [mul_add, mul_left_comm (wedge _ _) (-relative modes _ _),
        mul_left_comm (wedge _ _) (relative modes _ _), relativeOutput modes slots hit, sym]
      ring
    have dual := dualConstraint (valid slots label found) _ _ _ _ relation
    simp only [map_neg, neg_mul, sub_neg_eq_add] at dual
    have eq := congrArg (fun value => delta * value) dual
    dsimp only [delta, first, second, third, fourth] at eq ⊢
    simp only [mul_add, mul_sub, mul_neg, mul_left_comm (wedge _ _) (conj _), relativeOutput modes slots hit,
      sym, mul_zero] at eq
    linear_combination eq
  obtain ⟨orth,equal,_⟩ := spans vanish
  refine ⟨orth, ?_⟩
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add, Complex.ofReal_pow, ← Complex.mul_conj']
  unfold first second third fourth at equal
  linear_combination -equal

def strength (side : Bool) (index : Fin 2) :=
  ‖coord modes side 0 index‖^2 + ‖coord modes side 1 index‖^2

def diagonal (side : Bool) : Prop :=
  coord modes side 0 0 * conj (coord modes side 0 1) +
    coord modes side 1 0 * conj (coord modes side 1 1) = 0

theorem diagonalize (rank : device.coupled) (positive : 0 < device.restricted false) :
    ∃ basis : device.Modes, diagonal basis false ∧ strength basis false 1 ≤ strength basis false 0 := by
  let col := fun rail : Fin 2 => (⟨device.cut (false,rail),
    Submodule.subset_span (Set.mem_range_self _)⟩ : device.imageSpace)
  let operator := (InnerProductSpace.rankOne ℂ (col 0) (col 0)).toLinearMap +
    (InnerProductSpace.rankOne ℂ (col 1) (col 1)).toLinearMap
  have sym : operator.IsSymmetric := (InnerProductSpace.isSymmetric_rankOne_self (𝕜 := ℂ)
    (col 0)).add (InnerProductSpace.isSymmetric_rankOne_self (col 1))
  let dim := device.dimension rank positive
  let basis := sym.eigenvectorBasis dim
  have eq (first second : Fin 2) : coord basis false 0 first * conj (coord basis false 0 second) +
      coord basis false 1 first * conj (coord basis false 1 second) =
      (sym.eigenvalues dim second : ℂ) * (if first = second then 1 else 0) := by
    have ev : operator (basis second) = (sym.eigenvalues dim second : ℂ) • basis second :=
      sym.apply_eigenvectorBasis dim second
    change ⟪col 0, basis second⟫_ℂ • col 0 + ⟪col 1, basis second⟫_ℂ • col 1 =
      (sym.eigenvalues dim second : ℂ) • basis second at ev
    have test := congrArg (fun vector => basis.repr vector first) ev
    simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp basis.orthonormal] at test
    simp only [coord, OrthonormalBasis.repr_apply_apply, inner_conj_symm]
    exact (congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)).trans test
  have value (index) : strength basis false index = sym.eigenvalues dim index := by
    apply Complex.ofReal_injective
    simpa [strength, Complex.mul_conj'] using eq index index
  refine ⟨basis, by simpa [diagonal] using eq 0 1, ?_⟩
  rw [value, value]
  exact sym.eigenvalues_antitone dim (by decide : (0 : Fin 2) ≤ 1)

theorem strengthCap (index : Fin 2) : strength modes false index + strength modes true index ≤ 1 := by
  let full := fun col : Bool × Fin 2 => (WithLp.toLp 2 (device.column col.1 col.2) : ModeSpace size)
  have orth : Orthonormal ℂ full := by
    rw [orthonormal_iff_ite]
    intro left right
    simpa [full, PiLp.inner_apply, RCLike.inner_apply, Prod.ext_iff, mul_comm] using
      device.passive left.1 left.2 right.1 right.2
  have eq (col) : ⟪(modes index).val, full col⟫_ℂ = coord modes col.1 col.2 index := by
    rw [coord, OrthonormalBasis.repr_apply_apply]
    change _ = ⟪(modes index).val, device.cut (col.1,col.2)⟫_ℂ
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    apply sum_congr rfl
    intro row _
    by_cases hit : row ∈ device.footprint
    · simp [cut, full, hit]
    · simp [(device.modeProperties (modes index)).1 row hit]
  have bound := orth.sum_inner_products_le (s := univ) (modes index).val
  have flip (col) : ‖⟪full col, (modes index).val⟫_ℂ‖ = ‖coord modes col.1 col.2 index‖ := by
    rw [norm_inner_symm, eq]
  simp only [flip, Submodule.norm_coe, modes.orthonormal.norm_eq_one, one_pow,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two] at bound
  rw [add_comm]
  exact bound

end P80.Device
