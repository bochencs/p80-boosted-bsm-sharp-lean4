module

public import P80.Model
public import P80.Witness
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public noncomputable section
namespace P80.Example
open scoped ComplexConjugate

def six (term : Mode → ℤ) :=
  term 0 + (term 1 + (term 2 + (term 3 + (term 4 + term 5))))

theorem six_sum (term : Mode → ℤ) : ∑ row, term row = six term := by
  simp [Fin.sum_univ_succ, six]

def index (side : Bool) (rail : Fin 2) : Mode :=
  if side then (if rail = 0 then 2 else 3) else (if rail = 0 then 0 else 1)

def photons (first second : Mode) := pair (raw first) (raw second) 4 5

theorem columns : ∀ first second : Mode,
    six (fun row => raw row first * raw row second) = if first = second then 4 else 0 := by
  decide +kernel

def unitary (row col : Mode) : ℂ := raw row col / 2

theorem passive (first second : Mode) :
    ∑ row, conj (unitary row first) * unitary row second = if first = second then 1 else 0 := by
  have eq := congrArg (Int.cast (R := ℂ)) ((six_sum _).trans (columns first second))
  push_cast at eq
  simp only [unitary, map_div₀, map_intCast, map_ofNat, div_mul_div_comm]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [eq]
  split <;> norm_num

def root (value : ℝ) : ℂ := Real.sqrt value

theorem root_sq (value : ℝ) (positive : 0 ≤ value) : root value ^ 2 = value := by
  unfold root
  rw [← Complex.ofReal_pow, Real.sq_sqrt positive]

theorem norm_root (value : ℝ) : ‖root value‖ = Real.sqrt value := by
  simp [root]

def ancilla (first second : Mode) : ℂ := photons first second / (4 * root 2)

theorem independent (first second : Mode) : ancilla first second =
    (unitary first 4 * unitary second 5 + unitary first 5 * unitary second 4) / root 2 := by
  simp only [ancilla, photons, pair, unitary, Int.cast_add, Int.cast_mul]
  ring

theorem norm_int (value : ℤ) : ‖(value : ℂ)‖^2 = (↑(value^2) : ℝ) := by
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs, Int.cast_pow]

def analyzer : Device 6 where
  column side rail row := unitary row (index side rail)
  anc := ancilla
  passive := by
    intro side rail other slot
    simp only [passive, show (index side rail = index other slot) = (side = other ∧ rail = slot) from
      propext ((by decide +kernel : ∀ a b c d, index a b = index c d ↔ a = c ∧ b = d)
        side rail other slot)]
  bosonic := by
    intro first second
    rw [independent, independent second first]
    ring
  normalized := by
    have calcInt : six (fun first => six (fun second => photons first second ^ 2)) = 32 := by
      decide +kernel
    simp only [← six_sum] at calcInt
    simp only [ancilla, norm_div, div_pow, norm_int, norm_mul, norm_root, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum, calcInt]
    norm_num
  orthogonal := by
    intro side rail second
    have calcInt : ∀ side rail second, six (fun first =>
        raw first (index side rail) * photons first second) = 0 := by decide +kernel
    simp only [unitary, ancilla, map_div₀, map_intCast, map_ofNat, div_mul_div_comm]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_mul, ← Int.cast_sum, six_sum, calcInt, Int.cast_zero, zero_mul]

theorem coupled : analyzer.coupled := by
  refine ⟨fun row rail => unitary row (index false rail),
    fun side rail coord => (raw (if coord = 0 then 0 else 2) (index side rail) : ℂ), ?_⟩
  rintro row ⟨other, nonzero⟩ side rail
  have activeRow : active row = true := by
    by_contra absent
    have zero : ∀ row other, active row ≠ true → photons row other = 0 := by decide +kernel
    exact nonzero (by change ancilla row other = 0; simp [ancilla, zero row other absent])
  have factor : ∀ row side rail, active row = true → raw row (index side rail) =
      raw row 0 * raw 0 (index side rail) + raw row 1 * raw 2 (index side rail) := by
    decide +kernel
  change unitary row (index side rail) = _
  rw [Fin.sum_univ_two]
  simp [unitary, index]
  have eq := congrArg (Int.cast (R := ℂ)) (factor row side rail activeRow)
  simp only [index, Int.cast_add, Int.cast_mul] at eq
  rw [eq]
  ring

end P80.Example
