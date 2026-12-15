module

public import P80.Reduction
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical Module
open scoped ComplexConjugate InnerProductSpace
variable {size : ℕ} (device : Device size)

abbrev Input := EuclideanSpace ℂ (Bool × Fin 2)

def vector (row : Fin size) : Input := WithLp.toLp 2 fun index =>
  device.column index.1 index.2 row

theorem parseval (test : Input) : ∑ row, ‖⟪test, device.vector row⟫_ℂ‖^2 = ‖test‖^2 := by
  have identity (first second : Bool × Fin 2) :
      ∑ row, conj (device.vector row first) * device.vector row second =
        if first = second then 1 else 0 := by
    simpa [vector, Prod.ext_iff] using device.passive first.1 first.2 second.1 second.2
  have expand (row : Fin size) :
      ((‖⟪test, device.vector row⟫_ℂ‖^2 : ℝ) : ℂ) = ∑ first, ∑ second,
      test first * conj (test second) * (conj (device.vector row first) * device.vector row second) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [PiLp.inner_apply, RCLike.inner_apply, map_sum, sum_mul, mul_sum]
    apply sum_congr rfl
    intro first _
    apply sum_congr rfl
    intro second _
    simp [map_mul]
    ring
  apply Complex.ofReal_injective
  rw [EuclideanSpace.norm_sq_eq test, Complex.ofReal_sum, Complex.ofReal_sum]
  simp_rw [expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro first _
  rw [sum_comm]
  simp [← mul_sum, identity, Complex.mul_conj']

def weight (side : Bool) := ∑ row ∈ device.footprint, ∑ rail, ‖device.column side rail row‖^2

theorem traceBound (rank : device.coupled) : device.weight false + device.weight true ≤ 2 := by
  obtain ⟨frame, coords, factor⟩ := rank
  let generators : Fin 2 → Input := fun index => WithLp.toLp 2 fun col => coords col.1 col.2 index
  let space := Submodule.span ℂ (Set.range generators)
  have dim : finrank ℂ space ≤ 2 := (finrank_range_le_card (R := ℂ) generators).trans (by simp)
  let basis := stdOrthonormalBasis ℂ space
  have member (row) (hit : row ∈ device.footprint) : device.vector row ∈ space := by
    have rep : device.vector row = ∑ index, frame row index • generators index := by
      ext col
      simpa [vector, generators] using factor row (mem_filter.mp hit).2 col.1 col.2
    rw [rep]
    exact Submodule.sum_mem _ fun index _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self index))
  have expand (row) (hit : row ∈ device.footprint) :
      ‖device.vector row‖^2 = ∑ index, ‖⟪(basis index : Input), device.vector row⟫_ℂ‖^2 :=
    (basis.sum_sq_norm_inner_right ⟨_, member row hit⟩).symm
  calc
    _ = ∑ row ∈ device.footprint, ‖device.vector row‖^2 := by
      simp [weight, EuclideanSpace.norm_sq_eq, vector, Fintype.sum_prod_type, sum_add_distrib, add_comm]
      ring
    _ = _ := sum_congr rfl expand
    _ ≤ ∑ _index : Fin (finrank ℂ space), (1 : ℝ) := by
      rw [sum_comm]
      apply sum_le_sum
      intro index _
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
      rw [device.parseval, Submodule.norm_coe, basis.orthonormal.norm_eq_one]
      norm_num
    _ ≤ 2 := by simp; exact_mod_cast dim

theorem volumeBound (side : Bool) : 2 * Real.sqrt (device.restricted side) ≤ device.weight side := by
  let diag := fun rail => ∑ row ∈ device.footprint, ‖device.column side rail row‖^2
  have diagonal (rail) : gram device.footprint (device.rows side) rail rail = (diag rail : ℂ) := by
    simp [gram, rows, diag, Complex.mul_conj']
  have cross : gram device.footprint (device.rows side) 1 0 =
      conj (gram device.footprint (device.rows side) 0 1) := by simp [gram, mul_comm]
  have total : device.weight side = diag 0 + diag 1 := by simp [weight, diag, sum_add_distrib]
  rw [total, restricted, volume, diagonal, diagonal, cross, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [mul_comm, ← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · have pos (rail) : 0 ≤ diag rail := sum_nonneg fun _ _ => sq_nonneg _
    exact div_nonneg (add_nonneg (pos _) (pos _)) (by norm_num)
  · nlinarith [sq_nonneg (diag 0 - diag 1)]

theorem couplingCap (rank : device.coupled) : device.coupling ≤ 1/4 := by
  have lower := (volumeRange univ device.footprint (subset_univ _) _ (device.unitVolume false)).1
  rw [coupling, Real.sqrt_mul (show 0 ≤ device.restricted false from lower)]
  have bound : Real.sqrt (device.restricted false) + Real.sqrt (device.restricted true) ≤ 1 := by
    linarith [device.traceBound rank, device.volumeBound false, device.volumeBound true]
  nlinarith [sq_nonneg (Real.sqrt (device.restricted false) - Real.sqrt (device.restricted true)),
    Real.sqrt_nonneg (device.restricted false), Real.sqrt_nonneg (device.restricted true)]

end P80.Device
