module

public import P80.Exterior
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases

@[expose] public noncomputable section
namespace P80
open scoped ComplexConjugate
open Finset

variable {size : ℕ}
abbrev Two (size : ℕ) := Fin size → Fin size → ℂ

def Separate (signal anc : Two size) :=
  (∀ fixed other, ∑ row, conj (signal row fixed) * anc row other = 0) ∧
  (∀ fixed other, ∑ row, conj (signal fixed row) * anc row other = 0)

def shuffle (signal anc : Two size) (slots : Slots size) : ℂ :=
  let (first, second, third, fourth) := slots
  signal first second * anc third fourth + signal first third * anc second fourth +
  signal first fourth * anc second third + signal second third * anc first fourth +
  signal second fourth * anc first third + signal third fourth * anc first second

def inner4 (left right : Slots size → ℂ) := ∑ row, conj (left row) * right row

theorem reverseInner (left right : Slots size → ℂ) :
    inner4 right left = conj (inner4 left right) := by
  simp [inner4, mul_comm]

theorem swap12 (term : Fin size → Fin size → Fin size → Fin size → ℂ) :
    (∑ first, ∑ second, ∑ third, ∑ fourth, term first second third fourth) =
    ∑ second, ∑ first, ∑ third, ∑ fourth, term first second third fourth := sum_comm

theorem swap23 (term : Fin size → Fin size → Fin size → Fin size → ℂ) :
    (∑ first, ∑ second, ∑ third, ∑ fourth, term first second third fourth) =
    ∑ first, ∑ third, ∑ second, ∑ fourth, term first second third fourth :=
  sum_congr rfl fun _ _ => sum_comm

theorem swap34 (term : Fin size → Fin size → Fin size → Fin size → ℂ) :
    (∑ first, ∑ second, ∑ third, ∑ fourth, term first second third fourth) =
    ∑ first, ∑ second, ∑ fourth, ∑ third, term first second third fourth :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm

theorem cross (signal anc : Two size) (sep : Separate signal anc)
    (symm : ∀ first second, anc first second = anc second first)
    (fixed other : Fin size) (left right : ℂ) :
    (∑ row, conj (signal row fixed * left) * (right * anc row other)) = 0 ∧
    (∑ row, conj (signal fixed row * left) * (right * anc row other)) = 0 ∧
    (∑ row, conj (signal row fixed * left) * (right * anc other row)) = 0 ∧
    (∑ row, conj (signal fixed row * left) * (right * anc other row)) = 0 := by
  have factor (value coeff : ℂ) : conj (value * left) * (right * coeff) =
      conj value * coeff * (conj left * right) := by rw [map_mul]; ring
  simp only [factor, ← sum_mul, sep.1, sep.2, zero_mul, true_and]
  simp_rw [symm other, sep.1, sep.2, zero_mul]
  simp

def part (signal anc : Two size) (which : Fin 6) (slots : Slots size) :=
  let (first, second, third, fourth) := slots
  match which with
  | 0 => signal first second * anc third fourth
  | 1 => signal first third * anc second fourth
  | 2 => signal first fourth * anc second third
  | 3 => signal second third * anc first fourth
  | 4 => signal second fourth * anc first third
  | 5 => signal third fourth * anc first second

theorem partSum (signal anc : Two size) (slots : Slots size) :
    shuffle signal anc slots = ∑ which, part signal anc which slots := by
  rcases slots with ⟨first, second, third, fourth⟩
  simp [shuffle, Fin.sum_univ_succ, part, add_assoc]

theorem partCross (signal anc : Two size) (sep : Separate signal anc)
    (symm : ∀ first second, anc first second = anc second first)
    (left right : Fin 6) (lt : left < right) :
    inner4 (part signal anc left) (part signal anc right) = 0 := by
  have zero := cross signal anc sep symm
  fin_cases left <;> fin_cases right <;> try exact absurd lt (by decide)
  all_goals
    simp only [inner4, Fintype.sum_prod_type, part]
    first
    | solve | simp only [zero, sum_const_zero]
    | solve | rw [swap34]; simp only [zero, sum_const_zero]
    | solve | rw [swap23, swap34]; simp only [zero, sum_const_zero]
    | rw [swap12, swap23, swap34]; simp only [zero, sum_const_zero]

theorem partNorm (signal anc : Two size) (which : Fin 6) :
    inner4 (part signal anc which) (part signal anc which) =
    (∑ first, ∑ second, conj (signal first second) * signal first second) *
    (∑ first, ∑ second, conj (anc first second) * anc first second) := by
  have factor (left right : ℂ) : conj (left * right) * (left * right) =
      conj left * left * (conj right * right) := by rw [map_mul]; ring
  fin_cases which <;> simp only [inner4, Fintype.sum_prod_type, part, factor]
  · simp only [← mul_sum, ← sum_mul]
  · rw [swap23]; simp only [← mul_sum, ← sum_mul]
  · rw [swap34, swap23]; simp only [← mul_sum, ← sum_mul]
  · rw [swap12, swap23]; simp only [← mul_sum, ← sum_mul]
  · rw [swap12, swap34, swap23]; simp only [← mul_sum, ← sum_mul]
  · rw [swap23, swap12, swap34, swap23]; simp only [← mul_sum, ← sum_mul]

theorem shuffleNorm (signal anc : Two size) (sep : Separate signal anc)
    (symm : ∀ first second, anc first second = anc second first)
    (normalized : ∑ first, ∑ second, ‖anc first second‖^2 = 1) :
    ∑ slots, ‖shuffle signal anc slots‖^2 = 6 * ∑ first, ∑ second, ‖signal first second‖^2 := by
  have off (left right : Fin 6) (ne : right ≠ left) :
      inner4 (part signal anc left) (part signal anc right) = 0 := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [reverseInner, partCross signal anc sep symm _ _ lt, map_zero]
    · exact partCross signal anc sep symm _ _ gt
  have expand : inner4 (shuffle signal anc) (shuffle signal anc) =
      ∑ left, ∑ right, inner4 (part signal anc left) (part signal anc right) := by
    simp only [inner4, partSum, map_sum, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have diag (left : Fin 6) :
      ∑ right, inner4 (part signal anc left) (part signal anc right) =
        inner4 (part signal anc left) (part signal anc left) :=
    sum_eq_single_of_mem left (mem_univ _) fun right _ ne => off left right ne
  simp only [diag, partNorm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at expand
  have castNorm (value : ℂ) : conj value * value = ((‖value‖^2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  simp only [inner4, castNorm, ← Complex.ofReal_sum, normalized, Complex.ofReal_one,
    mul_one] at expand
  exact_mod_cast expand

end P80
