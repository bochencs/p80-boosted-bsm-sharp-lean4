module

public import P80.Capacity
public import P80.Attainment
public import P80.Spin

@[expose] public noncomputable section
namespace P80
open Finset Classical

namespace Device
variable {size : ℕ} (device : Device size) (basis : BellBasis)
  (decode : Slots size → Option (Fin 4))

theorem projectionFinish (rank : device.coupled) (valid : Unambiguous device basis decode)
    (projection : device.innerScore decode ≤ device.coupling) :
    success device basis decode ≤ 5/8 := by
  exact (device.splitBound basis decode valid).trans
    (unequalFinish (by linarith) projection (device.couplingCap rank))

theorem filteredFinish (valid : Unambiguous device basis decode)
    (frame : Slots size → Triplet) (selected : Finset (Slots size))
    (scale gain ratio bias bonus : ℝ)
    (lo : 0 ≤ ratio) (hi : ratio ≤ 1) (pos : 0 ≤ scale) (cap : scale ≤ 1/4)
    (contract : gain^2 ≤ 1) (factor : device.coupling = scale*gain^2*ratio)
    (cost : 2 * device.innerScore decode ≤ scale*gain^2 *
      ∑ row ∈ selected, (frame row).filtered ratio)
    (zero : ∀ row ∈ selected, (frame row).zeroFiltered ratio)
    (plus : ∑ row, ‖(frame row).plus‖^2 = 1)
    (middle : ∑ row, ‖(frame row).middle‖^2 = 1)
    (minus : ∑ row, ‖(frame row).minus‖^2 = 1)
    (moment : 4*(∑ row ∈ univ \ selected, (frame row).filtered ratio) ≥
      4*ratio-2*bias*(1-ratio^2))
    (twoClick : 1+bonus ≤ ∑ row, (frame row).spin)
    (bonusBound : 6*bonus ≥ 3*bias-1) : success device basis decode ≤ 5/8 := by
  apply (device.splitBound basis decode valid).trans
  exact equalFinish (by linarith) cost cap pos contract
    (Triplet.frameBudget selected frame bias bonus lo hi zero plus middle minus moment twoClick bonusBound)

end Device

theorem reduceToFullRank (remaining : ∀ count (device : Device count) (basis : BellBasis)
    (decode : Slots count → Option (Fin 4)), device.coupled → Unambiguous device basis decode →
    (∀ side, 0 < device.restricted side) → device.coupling < device.innerScore decode →
    success device basis decode ≤ 5/8) : UniversalBound := by
  intro count device basis decode rank valid
  by_cases small : device.innerScore decode ≤ device.coupling
  · exact device.projectionFinish basis decode rank valid small
  by_cases singular : ∃ side, device.restricted side = 0
  · obtain ⟨side, zero⟩ := singular
    linarith [device.singularBound basis decode valid side zero]
  apply remaining count device basis decode rank valid _ (lt_of_not_ge small)
  intro side
  exact lt_of_le_of_ne (volumeRange univ device.footprint (subset_univ _) _
    (device.unitVolume side)).1 (fun eq => singular ⟨side, eq.symm⟩)

namespace Example

def minorCost (slots : Pattern) : ℤ :=
  |product slots (0,0) * product slots (1,1) - product slots (0,1) * product slots (1,0)|

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem minorTotal : six (fun first => six (fun second => six (fun third =>
    six (fun fourth => minorCost (first,second,third,fourth))))) = 7680 := by decide +kernel

theorem minorValue (slots : Pattern) : ‖det (analyzer.output slots)‖ / 2 =
    (minorCost slots : ℝ) / 12288 := by
  simp only [det, output, div_mul_div_comm, ← sub_div, ← Int.cast_mul, ← Int.cast_sub,
    norm_div, norm_mul, norm_root, minorCost, Int.cast_abs, Complex.norm_intCast]
  rw [show (‖(16 : ℂ)‖ * Real.sqrt 2 * Real.sqrt 12) *
      (‖(16 : ℂ)‖ * Real.sqrt 2 * Real.sqrt 12) = 6144 by
    rw [← sq, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num]
  ring

theorem analyzerBound (basis : BellBasis) (rule : Slots 6 → Option (Fin 4))
    (validRule : Unambiguous analyzer basis rule) : success analyzer basis rule ≤ 5/8 := by
  rw [successFormula _ _ _ validRule]
  calc
    _ ≤ ∑ slots : Pattern, ‖det (analyzer.output slots)‖ / 2 := by
      apply sum_le_sum
      intro slots _
      split
      · exact le_rfl
      · positivity
    _ = 5/8 := by
      simp only [minorValue]
      simp only [Fintype.sum_prod_type, div_eq_mul_inv, ← sum_mul,
        ← Int.cast_sum, six_sum, minorTotal]
      norm_num

end Example
end P80
