module

public import P80.Model
public import P80.Bounds

@[expose] public noncomputable section

namespace P80

open scoped ComplexConjugate
open Finset

abbrev Spinor := Fin 2 → ℂ

def wedge (first second : Spinor) := first 0 * second 1 - first 1 * second 0

def symPair (left right nextLeft nextRight : Spinor) (rail : Rail) :=
  left rail.1 * nextRight rail.2 + nextLeft rail.1 * right rail.2

theorem symDet (left right nextLeft nextRight : Spinor) :
    ‖det (symPair left right nextLeft nextRight)‖ =
    ‖wedge left nextLeft‖ * ‖wedge right nextRight‖ := by
  rw [← norm_mul, ← norm_neg (wedge left nextLeft * wedge right nextRight)]
  congr 1
  simp only [det, symPair, wedge]
  ring

variable {Index : Type} [DecidableEq Index]

def gram (rows : Finset Index) (frame : Index → Spinor) (first second : Fin 2) :=
  ∑ row ∈ rows, frame row first * conj (frame row second)

def volume (rows : Finset Index) (frame : Index → Spinor) : ℝ :=
  (gram rows frame 0 0 * gram rows frame 1 1 - gram rows frame 0 1 * gram rows frame 1 0).re

def area (frame : Index → Spinor) (pair : Index × Index) :=
  ‖wedge (frame pair.1) (frame pair.2)‖

omit [DecidableEq Index] in
theorem binet (rows : Finset Index) (frame : Index → Spinor) :
    ∑ pair ∈ rows ×ˢ rows, area frame pair ^ 2 = 2 * volume rows frame := by
  have expand (first second : Spinor) :
      ((‖wedge first second‖ : ℝ) : ℂ)^2 =
      first 0 * conj (first 0) * (second 1 * conj (second 1)) +
      first 1 * conj (first 1) * (second 0 * conj (second 0)) -
      first 0 * conj (first 1) * (second 1 * conj (second 0)) -
      first 1 * conj (first 0) * (second 0 * conj (second 1)) := by
    rw [← Complex.mul_conj']
    simp only [wedge, map_sub, map_mul]
    ring
  have identity : (↑(∑ pair ∈ rows ×ˢ rows, area frame pair ^ 2) : ℂ) =
      2 * (gram rows frame 0 0 * gram rows frame 1 1 - gram rows frame 0 1 * gram rows frame 1 0) := by
    rw [sum_product]
    simp only [area, Complex.ofReal_sum, Complex.ofReal_pow, expand, sum_sub_distrib,
      sum_add_distrib, ← mul_sum, ← sum_mul, gram]
    ring
  have realPart := congrArg Complex.re identity
  rw [Complex.ofReal_re] at realPart
  simpa [volume] using realPart

theorem complementArea (all inner : Finset Index) (sub : inner ⊆ all)
    (frame : Index → Spinor) (unit : volume all frame = 1) :
    ∑ pair ∈ (all ×ˢ all) \ (inner ×ˢ inner), area frame pair ^ 2 =
      2 * (1 - volume inner frame) := by
  rw [sum_sdiff_eq_sub (product_subset_product sub sub), binet, binet, unit]
  ring

theorem volumeRange (all inner : Finset Index) (sub : inner ⊆ all)
    (frame : Index → Spinor) (unit : volume all frame = 1) :
    volume inner frame ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · have pos : 0 ≤ ∑ pair ∈ inner ×ˢ inner, area frame pair ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith [binet inner frame]
  · have pos : 0 ≤ ∑ pair ∈ (all ×ˢ all) \ (inner ×ˢ inner), area frame pair ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith [complementArea all inner sub frame unit]

theorem outsideFrame (all inner : Finset Index) (sub : inner ⊆ all)
    (left right : Index → Spinor) (unitLeft : volume all left = 1)
    (unitRight : volume all right = 1) :
    (∑ pair ∈ (all ×ˢ all) \ (inner ×ˢ inner),
      ‖det (symPair (left pair.1) (right pair.1) (left pair.2) (right pair.2))‖) / 4 ≤
    (1 - Real.sqrt (volume inner left * volume inner right)) / 2 := by
  simp only [symDet]
  have bound := sum_mul_sq_le_sq_mul_sq ((all ×ˢ all) \ (inner ×ˢ inner)) (area left) (area right)
  rw [complementArea all inner sub left unitLeft, complementArea all inner sub right unitRight] at bound
  have rangeLeft := volumeRange all inner sub left unitLeft
  have rangeRight := volumeRange all inner sub right unitRight
  have root := Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr rangeLeft.2) (sub_nonneg.mpr rangeRight.2))
  have compare := outsideAMGM rangeLeft rangeRight
  unfold area at bound
  nlinarith only [bound, root, compare,
    Real.sqrt_nonneg ((1 - volume inner left)*(1 - volume inner right))]

end P80
