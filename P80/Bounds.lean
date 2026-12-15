module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace P80

theorem outsideAMGM {left right : ℝ} (hl : left ∈ Set.Icc (0 : ℝ) 1)
    (hr : right ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt ((1-left)*(1-right)) + Real.sqrt (left*right) ≤ 1 := by
  rw [Real.sqrt_mul (sub_nonneg.mpr hl.2), Real.sqrt_mul hl.1]
  nlinarith [sq_nonneg (Real.sqrt (1-left) - Real.sqrt (1-right)),
    sq_nonneg (Real.sqrt left - Real.sqrt right), Real.sq_sqrt hl.1, Real.sq_sqrt hr.1,
    Real.sq_sqrt (sub_nonneg.mpr hl.2), Real.sq_sqrt (sub_nonneg.mpr hr.2)]

theorem mixing {first second other last : ℝ}
    (norm₁ : first^2 + other^2 = 1) (norm₂ : second^2 + last^2 = 1) :
    first * second * other * last ≤ 1/4 := by
  have low : 0 ≤ 1 - 2 * first * other := by nlinarith [sq_nonneg (first-other)]
  have high : 0 ≤ 1 + 2 * first * other := by nlinarith [sq_nonneg (first+other)]
  have low' : 0 ≤ 1 - 2 * second * last := by nlinarith [sq_nonneg (second-last)]
  have high' : 0 ≤ 1 + 2 * second * last := by nlinarith [sq_nonneg (second+last)]
  nlinarith only [mul_nonneg low high', mul_nonneg high low']

theorem quartic (ratio : ℝ) (lower : 7/10 ≤ ratio) :
    6*(1-ratio^2)*(ratio*(5/3+4*ratio/5)-1) ≤ ratio*(5*ratio-1) := by
  let shift := 10*ratio-7
  have pos : 0 ≤ shift := by unfold shift; linarith
  have cert : 0 ≤ (506+2707*shift+3664*shift^2+293*shift^3+6*shift^4)/12500 := by
    positivity
  unfold shift at cert
  linarith only [cert]

theorem filteredBudget {ratio bias gain mass : ℝ}
    (lo : 0 ≤ ratio) (hi : ratio ≤ 1)
    (diagonal : mass ≤ 2*ratio^2+ratio)
    (moment : 4*(1+ratio+ratio^2-mass) ≥ 4*ratio-2*bias*(1-ratio^2))
    (gainBound : 6*gain ≥ 3*bias-1)
    (spin : mass ≤ ratio*(2-gain+(1-ratio)*Real.sqrt ((1+ratio)^2+2))) :
    mass ≤ 1+ratio := by
  by_cases small : ratio ≤ 7/10
  · nlinarith
  by_cases low : bias*(1+ratio) ≤ 2*ratio
  · linarith [mul_le_mul_of_nonneg_right low (sub_nonneg.mpr hi)]
  have lower : 7/10 ≤ ratio := le_of_not_ge small
  have root : Real.sqrt ((1+ratio)^2+2) ≤ 5/3+4*ratio/5 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr lower) (sub_nonneg.mpr hi)]
  have pos : 0 < 1+ratio := by linarith
  have gainStep : 5*ratio-1 ≤ 6*gain*(1+ratio) := by
    linarith [mul_le_mul_of_nonneg_right gainBound pos.le]
  have cost : (1-ratio)*(ratio*(5/3+4*ratio/5)-1) ≤ ratio*gain := by
    apply le_of_mul_le_mul_right _ (show 0 < 6*(1+ratio) by linarith)
    linarith only [quartic ratio lower, mul_le_mul_of_nonneg_left gainStep lo]
  linarith only [spin, cost, mul_le_mul_of_nonneg_left root
    (mul_nonneg lo (sub_nonneg.mpr hi))]

theorem unequalFinish {outside inside coupling : ℝ}
    (outer : 2*outside ≤ 1-coupling) (inner : inside ≤ coupling)
    (cap : coupling ≤ 1/4) : outside+inside ≤ 5/8 := by linarith

theorem equalFinish {outside inside scale gain ratio mass : ℝ}
    (outer : 2*outside ≤ 1-scale*gain^2*ratio)
    (inner : 2*inside ≤ scale*gain^2*mass)
    (cap : scale ≤ 1/4) (positive : 0 ≤ scale)
    (contract : gain^2 ≤ 1) (budget : mass ≤ 1+ratio) : outside+inside ≤ 5/8 := by
  linarith [mul_le_mul_of_nonneg_left budget (mul_nonneg positive (sq_nonneg gain)),
    mul_le_mul_of_nonneg_left contract positive]

end P80
