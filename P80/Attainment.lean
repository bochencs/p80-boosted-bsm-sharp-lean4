module

public import P80.Analyzer

@[expose] public noncomputable section
namespace P80.Example
open scoped ComplexConjugate

def sign (label : Fin 4) (rail : Rail) : ℤ :=
  if (rail.1 = rail.2) ↔ label.val < 2 then
    if rail.1 = 1 ∧ label.val % 2 = 1 then -1 else 1
  else 0

theorem signGram (left right : Rail) :
    ∑ label, sign label left * sign label right = if left = right then 2 else 0 := by
  have eq : ∀ left right : Rail,
      sign 0 left * sign 0 right + (sign 1 left * sign 1 right +
      (sign 2 left * sign 2 right + sign 3 left * sign 3 right)) =
      if left = right then 2 else 0 := by decide +kernel
  simpa [Fin.sum_univ_succ] using eq left right

def bell : BellBasis where
  coeff label rail := sign label rail / root 2
  complete := by
    intro left right
    have star : conj (root 2) = root 2 := Complex.conj_ofReal _
    simp only [map_div₀, map_intCast, star, div_mul_div_comm, ← sq,
      root_sq 2 (by norm_num), ← Int.cast_mul]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Int.cast_sum, signGram]
    split <;> norm_num
  entangled := by
    intro label
    have eq : ∀ label,
        (sign label (0,0) * sign label (1,1) - sign label (0,1) * sign label (1,0)) ^ 2 = 1 := by
      decide +kernel
    simp only [det, div_mul_div_comm, ← sq, root_sq 2 (by norm_num), ← sub_div,
      ← Int.cast_mul, ← Int.cast_sub, norm_div]
    have normOne (value : ℤ) (unit : value ^ 2 = 1) : ‖(value : ℂ)‖ = 1 := by
      have square := norm_int value
      rw [unit, Int.cast_one] at square
      nlinarith [norm_nonneg (value : ℂ)]
    rw [normOne _ (eq label)]
    norm_num

def product (slots : Pattern) (rail : Rail) :=
  permanent (raw slots.1) (raw slots.2.1) (raw slots.2.2.1) (raw slots.2.2.2)
    (index false rail.1) (index true rail.2)

theorem output (slots : Pattern) (rail : Rail) : analyzer.output slots rail =
    product slots rail / (16 * root 2 * root 12) := by
  rcases slots with ⟨first, second, third, fourth⟩
  simp only [Device.output, analyzer, product, permanent, ancilla, photons, pair, unitary,
    Int.cast_add, Int.cast_mul, root]
  ring

def signal (slots : Pattern) (label : Fin 4) : ℤ :=
  let term := fun rail => sign label rail * product slots rail
  term (0,0) + term (0,1) + (term (1,0) + term (1,1))

theorem amplitude (slots : Pattern) (label : Fin 4) :
    response bell (analyzer.output slots) label = signal slots label / (32 * root 12) := by
  have den : root 2 * (16 * root 2 * root 12) = 32 * root 12 := by
    rw [show root 2 * (16 * root 2 * root 12) = 16 * root 2 ^ 2 * root 12 by ring,
      root_sq 2 (by norm_num)]
    norm_num
  simp only [response, bell, output, Fintype.sum_prod_type, Fin.sum_univ_two, div_mul_div_comm,
    den, ← add_div, signal, Int.cast_add, Int.cast_mul]

def decode (slots : Pattern) : Option (Fin 4) :=
  let values := signal slots
  if values 0 = 0 ∧ values 1 = 0 ∧ values 2 = 0 then some 3
  else if values 0 = 0 ∧ values 1 = 0 ∧ values 3 = 0 then some 2
  else if values 0 = 0 ∧ values 2 = 0 ∧ values 3 = 0 then some 1
  else if values 1 = 0 ∧ values 2 = 0 ∧ values 3 = 0 then some 0
  else none

theorem valid : Unambiguous analyzer bell decode := by
  intro slots label found other different
  rw [amplitude]
  suffices signal slots other = 0 by simp [this]
  unfold decode at found
  dsimp only at found
  split_ifs at found <;> simp only [Option.some.injEq] at found <;>
    subst label <;> fin_cases other <;> simp_all

def score (slots : Pattern) : ℤ :=
  match decode slots with
  | none => 0
  | some label => signal slots label ^ 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem exactCount : six (fun first => six (fun second => six (fun third =>
    six (fun fourth => score (first,second,third,fourth))))) = 30720 := by decide +kernel

theorem attained : success analyzer bell decode = 5/8 := by
  have point (slots : Pattern) : (match decode slots with
      | none => (0 : ℝ)
      | some label => ‖response bell (analyzer.output slots) label‖^2 / 4) =
      (score slots : ℝ) / 49152 := by
    unfold score
    cases decode slots with
    | none => simp
    | some label =>
      simp only [amplitude, norm_div, div_pow, norm_int, norm_mul, norm_root, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      norm_num
      ring
  trans ∑ slots : Pattern, (score slots : ℝ) / 49152
  · exact Finset.sum_congr rfl fun slots _ => point slots
  simp only [Fintype.sum_prod_type, div_eq_mul_inv, ← Finset.sum_mul,
    ← Int.cast_sum, six_sum, exactCount]
  norm_num

theorem achievable : ∃ (device : Device 6) (basis : BellBasis) (rule : Slots 6 → Option (Fin 4)),
    device.coupled ∧ Unambiguous device basis rule ∧ success device basis rule = 5/8 :=
  ⟨analyzer, bell, decode, coupled, valid, attained⟩

end P80.Example
