module

public import P80.Outside
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical

variable {size : ℕ} (device : Device size)

def innerScore (decode : Slots size → Option (Fin 4)) :=
  ∑ slots, if device.inside slots ∧ (decode slots).isSome then
    ‖det (device.output slots)‖ / 2 else 0

theorem splitBound (basis : BellBasis) (decode : Slots size → Option (Fin 4))
    (valid : Unambiguous device basis decode) :
    success device basis decode ≤ (1-device.coupling)/2 + device.innerScore decode := by
  rw [successFormula _ _ _ valid]
  refine le_trans ?_ (add_le_add_left device.outsideBound _)
  unfold innerScore
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro slots _
  by_cases hit : device.inside slots <;> by_cases chosen : (decode slots).isSome = true <;>
    simp [hit, chosen]
  positivity

theorem dependent (side : Bool) (singular : device.restricted side = 0) :
    ∃ first second : ℂ, (first ≠ 0 ∨ second ≠ 0) ∧ ∀ row ∈ device.footprint,
      first * device.column side 0 row = second * device.column side 1 row := by
  have zero := binet device.footprint (device.rows side)
  rw [← restricted, singular, mul_zero] at zero
  by_cases existsRow : ∃ row ∈ device.footprint, device.column side 0 row ≠ 0
  · obtain ⟨pivot, member, nonzero⟩ := existsRow
    refine ⟨device.column side 1 pivot, device.column side 0 pivot, Or.inr nonzero, ?_⟩
    intro row hit
    have vanishes := (sum_eq_zero_iff_of_nonneg (fun pair _ =>
      sq_nonneg (area (device.rows side) pair))).mp zero (row,pivot) (mem_product.mpr ⟨hit,member⟩)
    have eq := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp vanishes))
    simpa only [rows, mul_comm] using eq
  · push Not at existsRow
    exact ⟨1, 0, Or.inl one_ne_zero, fun row hit => by simp [existsRow row hit]⟩

theorem singularDet (side : Bool) (singular : device.restricted side = 0)
    (slots : Slots size) (hit : device.inside slots) : det (device.output slots) = 0 := by
  obtain ⟨left, right, nonzero, relation⟩ := device.dependent side singular
  let entry := fun (index rail : Fin 2) => device.output slots
    (if side then (rail,index) else (index,rail))
  have proportional (rail : Fin 2) : left * entry 0 rail = right * entry 1 rail := by
    rcases slots with ⟨one,two,three,four⟩
    obtain ⟨hit₁,hit₂,hit₃,hit₄⟩ := hit
    have swap (row other : Fin size) :
        left * device.column (!side) rail row * device.column side 0 other =
        left * device.column side 0 other * device.column (!side) rail row := by ring
    have swap' (row other : Fin size) :
        right * device.column (!side) rail row * device.column side 1 other =
        right * device.column side 1 other * device.column (!side) rail row := by ring
    cases side <;> simp only [Bool.not_true, Bool.not_false] at swap swap' <;>
      simp [entry, output, ← mul_div_assoc, mul_add, ← mul_assoc,
      swap, swap', relation one hit₁, relation two hit₂, relation three hit₃, relation four hit₄]
  have zero : entry 0 0 * entry 1 1 - entry 0 1 * entry 1 0 = 0 := by
    rcases nonzero with first | second
    · apply mul_left_cancel₀ first
      linear_combination entry 1 1 * proportional 0 - entry 1 0 * proportional 1
    · apply mul_left_cancel₀ second
      linear_combination entry 0 1 * proportional 0 - entry 0 0 * proportional 1
  cases side <;> simpa [entry, det, mul_comm] using zero

theorem singularBound (basis : BellBasis) (decode : Slots size → Option (Fin 4))
    (valid : Unambiguous device basis decode) (side : Bool)
    (singular : device.restricted side = 0) : success device basis decode ≤ 1/2 := by
  have empty : device.innerScore decode = 0 := by
    apply sum_eq_zero
    intro slots _
    split
    · next hit => simp [device.singularDet side singular slots hit.1]
    · rfl
  have bound := device.splitBound basis decode valid
  rw [empty, add_zero] at bound
  exact bound.trans (div_le_div_of_nonneg_right (sub_le_self _ (Real.sqrt_nonneg _)) (by norm_num))

end P80.Device
