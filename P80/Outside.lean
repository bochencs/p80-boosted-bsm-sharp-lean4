module

public import P80.Creation

@[expose] public noncomputable section
namespace P80.Device
open scoped ComplexConjugate
open Finset
open Classical

variable {size : ℕ} (device : Device size)

def footprint := univ.filter fun first => ∃ second, device.anc first second ≠ 0

def inside (slots : Slots size) : Prop := slots.1 ∈ device.footprint ∧
  slots.2.1 ∈ device.footprint ∧ slots.2.2.1 ∈ device.footprint ∧ slots.2.2.2 ∈ device.footprint

def rows (side : Bool) (row : Fin size) : Spinor := fun rail => device.column side rail row

def restricted (side : Bool) := volume device.footprint (device.rows side)

def coupling := Real.sqrt (device.restricted false * device.restricted true)

theorem unitVolume (side : Bool) : volume univ (device.rows side) = 1 := by
  have eq (first second : Fin 2) : gram univ (device.rows side) first second =
      if second = first then 1 else 0 := by
    simpa only [gram, rows, mul_comm, true_and, and_self, eq_self] using
      device.passive side second side first
  simp [volume, eq]

theorem absent {row : Fin size} (outside : row ∉ device.footprint) (other : Fin size) :
    device.anc row other = 0 := by
  by_contra ne
  exact outside (mem_filter.mpr ⟨mem_univ _, other, ne⟩)

def masked (side : Bool) (first second : Fin size) :=
  if first ∉ device.footprint then wedge (device.rows side first) (device.rows side second)
  else if second ∉ device.footprint then wedge (device.rows side second) (device.rows side first)
  else 0

theorem wedgeSeparate (side : Bool) (fixed other : Fin size) :
    ∑ row, conj (wedge (device.rows side fixed) (device.rows side row)) * device.anc row other = 0 := by
  simp only [wedge, rows, map_sub, map_mul, sub_mul, sum_sub_distrib]
  simp_rw [mul_assoc]
  simp only [← mul_sum, device.orthogonal, mul_zero, sub_zero]

theorem separate (side : Bool) : Separate (device.masked side) device.anc := by
  constructor <;> intro fixed other
  · by_cases member : fixed ∈ device.footprint
    · apply sum_eq_zero
      intro row _
      by_cases hit : row ∈ device.footprint
      · simp [masked, hit, member]
      · rw [device.absent hit, mul_zero]
    · refine Eq.trans (sum_congr rfl ?_) (device.wedgeSeparate side fixed other)
      intro row _
      by_cases hit : row ∈ device.footprint
      · simp [masked, hit, member]
      · rw [device.absent hit, mul_zero, mul_zero]
  · by_cases member : fixed ∈ device.footprint
    · apply sum_eq_zero
      intro row _
      by_cases hit : row ∈ device.footprint
      · simp [masked, hit, member]
      · rw [device.absent hit, mul_zero]
    · simpa [masked, member] using device.wedgeSeparate side fixed other

theorem maskedNorm (side : Bool) : ∑ slots, ‖shuffle (device.masked side) device.anc slots‖^2 =
    12 * (1 - device.restricted side) := by
  rw [shuffleNorm _ _ (device.separate side) device.bosonic device.normalized]
  have eq : ∑ first, ∑ second, ‖device.masked side first second‖^2 =
      2 * (1 - device.restricted side) := by
    refine Eq.trans ?_ (complementArea univ device.footprint (subset_univ _)
      (device.rows side) (device.unitVolume side))
    rw [sdiff_eq_filter, sum_filter, sum_product]
    refine sum_congr rfl fun first _ => sum_congr rfl fun second _ => ?_
    by_cases hit : first ∈ device.footprint <;> by_cases next : second ∈ device.footprint <;>
      simp [area, masked, hit, next]
    rw [show wedge (device.rows side second) (device.rows side first) =
      -wedge (device.rows side first) (device.rows side second) by unfold wedge; ring, norm_neg]
  rw [eq]
  ring

set_option maxHeartbeats 2000000 in
theorem outsideDet (slots : Slots size) (out : ¬device.inside slots) :
    det (device.output slots) = -(shuffle (device.masked false) device.anc slots *
      shuffle (device.masked true) device.anc slots) / 12 := by
  have root : (Real.sqrt 12 : ℂ) * (Real.sqrt 12 : ℂ) = 12 := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rcases slots with ⟨first, second, third, fourth⟩
  simp only [inside] at out
  simp only [det, output, div_mul_div_comm, root, ← sub_div, shuffle]
  congr 1
  have zero {row : Fin size} (miss : row ∉ device.footprint) (other : Fin size) :
      device.anc other row = 0 := (device.bosonic other row).trans (device.absent miss other)
  by_cases one : first ∈ device.footprint
  · by_cases two : second ∈ device.footprint
    · by_cases three : third ∈ device.footprint
      · have four : fourth ∉ device.footprint := fun hit => out ⟨one, two, three, hit⟩
        simp [zero four, masked, one, two, three, four, wedge, rows]
        ring
      · simp [device.absent three, zero three, masked, one, two, three, wedge, rows]
        ring
    · simp [device.absent two, zero two, masked, one, two, wedge, rows]
      ring
  · simp [device.absent one, masked, one, wedge, rows]
    ring

theorem outsideBound :
    ∑ slots, (if device.inside slots then 0 else ‖det (device.output slots)‖ / 2) ≤
      (1 - device.coupling) / 2 := by
  let amplitude := fun side slots => ‖shuffle (device.masked side) device.anc slots‖
  have bound := sum_mul_sq_le_sq_mul_sq univ (amplitude false) (amplitude true)
  have mass (side : Bool) : ∑ slots, amplitude side slots ^ 2 = 12*(1-device.restricted side) :=
    device.maskedNorm side
  rw [mass, mass] at bound
  have rangeSide (side : Bool) : device.restricted side ∈ Set.Icc (0 : ℝ) 1 :=
    volumeRange univ _ (subset_univ _) _ (device.unitVolume side)
  have root := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr (rangeSide false).2)
    (sub_nonneg.mpr (rangeSide true).2))
  have compare := outsideAMGM (rangeSide false) (rangeSide true)
  calc
    _ ≤ ∑ slots, amplitude false slots * amplitude true slots * (1/24) := by
      apply sum_le_sum
      intro slots _
      split
      · unfold amplitude; positivity
      · next out =>
        rw [device.outsideDet slots out, norm_div, norm_neg, norm_mul]
        unfold amplitude
        norm_num
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul]
      unfold coupling
      nlinarith only [bound, root, compare, Real.sqrt_nonneg
        ((1-device.restricted false)*(1-device.restricted true))]

end P80.Device
