module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace P80

open scoped ComplexConjugate

abbrev Rail := Fin 2 × Fin 2
abbrev ProductRow := Rail → ℂ
abbrev Slots (size : ℕ) := Fin size × Fin size × Fin size × Fin size

def det (values : ProductRow) : ℂ :=
  values (0,0) * values (1,1) - values (0,1) * values (1,0)

structure BellBasis where
  coeff : Fin 4 → ProductRow
  complete : ∀ left right, ∑ label, conj (coeff label left) * coeff label right =
    if left = right then 1 else 0
  entangled : ∀ label, ‖det (coeff label)‖ = 1/2

structure Device (size : ℕ) where
  column : Bool → Fin 2 → Fin size → ℂ
  anc : Fin size → Fin size → ℂ
  passive : ∀ side rail other index,
    ∑ row, conj (column side rail row) * column other index row =
      if side = other ∧ rail = index then 1 else 0
  bosonic : ∀ first second, anc first second = anc second first
  normalized : ∑ first, ∑ second, ‖anc first second‖^2 = 1
  orthogonal : ∀ side rail second, ∑ first, conj (column side rail first) * anc first second = 0

variable {size : ℕ}

def Device.coupled (device : Device size) : Prop :=
  ∃ (frame : Fin size → Fin 2 → ℂ) (coords : Bool → Fin 2 → Fin 2 → ℂ),
    ∀ row, (∃ other, device.anc row other ≠ 0) → ∀ side rail,
      device.column side rail row = ∑ index, frame row index * coords side rail index

def Device.output (device : Device size) (slots : Slots size) (rail : Rail) : ℂ :=
  let (first,second,third,fourth) := slots
  let left := device.column false rail.1
  let right := device.column true rail.2
  let signal := fun first second => left first * right second + left second * right first
  (signal first second * device.anc third fourth + signal first third * device.anc second fourth +
   signal first fourth * device.anc second third + signal second third * device.anc first fourth +
   signal second fourth * device.anc first third + signal third fourth * device.anc first second) /
    (Real.sqrt 12 : ℂ)

def response (basis : BellBasis) (values : ProductRow) (label : Fin 4) : ℂ :=
  ∑ rail, basis.coeff label rail * values rail

def UniqueLabel (basis : BellBasis) (values : ProductRow) (label : Fin 4) : Prop :=
  ∀ other, other ≠ label → response basis values other = 0

theorem reconstruct (basis : BellBasis) (values : ProductRow) (rail : Rail) :
    ∑ label, conj (basis.coeff label rail) * response basis values label = values rail := by
  simp only [response, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, basis.complete]
  simp

theorem isolated {basis : BellBasis} {values : ProductRow} {label : Fin 4}
    (unique : UniqueLabel basis values label) (rail : Rail) :
    values rail = conj (basis.coeff label rail) * response basis values label := by
  conv => lhs; rw [← reconstruct basis values rail]
  apply Finset.sum_eq_single_of_mem label (Finset.mem_univ _)
  intro other _ different
  rw [unique other different, mul_zero]

theorem determinantCost {basis : BellBasis} {values : ProductRow} {label : Fin 4}
    (unique : UniqueLabel basis values label) :
    ‖response basis values label‖^2 / 4 = ‖det values‖ / 2 := by
  have factor : det values = conj (det (basis.coeff label)) * response basis values label ^ 2 := by
    unfold det
    rw [isolated unique (0,0), isolated unique (1,1), isolated unique (0,1), isolated unique (1,0)]
    simp only [map_sub, map_mul]
    ring
  rw [factor, norm_mul, RCLike.norm_conj, basis.entangled, norm_pow]
  ring

def Unambiguous (device : Device size) (basis : BellBasis)
    (decode : Slots size → Option (Fin 4)) : Prop :=
  ∀ slots label, decode slots = some label → UniqueLabel basis (device.output slots) label

def success (device : Device size) (basis : BellBasis)
    (decode : Slots size → Option (Fin 4)) : ℝ :=
  ∑ slots, match decode slots with
    | none => 0
    | some label => ‖response basis (device.output slots) label‖^2 / 4

theorem successFormula (device : Device size) (basis : BellBasis)
    (decode : Slots size → Option (Fin 4)) (valid : Unambiguous device basis decode) :
    success device basis decode = ∑ slots, if (decode slots).isSome then
      ‖det (device.output slots)‖ / 2 else 0 := by
  apply Finset.sum_congr rfl
  intro slots _
  cases found : decode slots with
  | none => rfl
  | some label => exact determinantCost (valid slots label found)

def UniversalBound : Prop := ∀ count (device : Device count) (basis : BellBasis)
    (decode : Slots count → Option (Fin 4)), device.coupled →
    Unambiguous device basis decode → success device basis decode ≤ 5/8

end P80
