module

public import P80.SecondClick

@[expose] public noncomputable section
namespace P80
open Finset Classical

namespace Device

theorem fullRank {size : ℕ} (device : Device size) (basis : BellBasis)
    (decode : Slots size → Option (Fin 4)) (rank : device.coupled)
    (valid : Unambiguous device basis decode) (positive : ∀ side, 0 < device.restricted side)
    (large : device.coupling < device.innerScore decode) : success device basis decode ≤ 5/8 := by
  obtain ⟨modes,diag,ordered⟩ := diagonalize rank (positive false)
  obtain ⟨peak,ratio,pos,cap,lo,hi,factor,cost,zero⟩ :=
    filterParameters modes basis decode valid positive large diag ordered
  obtain ⟨plus,middle,minus⟩ := frameNorm modes
  refine device.filteredFinish basis decode valid (triplet modes) (device.chosen decode)
    peak 1 ratio (bias modes) ((∑ first, ∑ second, credit modes first second)/6)
    lo.le hi pos.le cap (by norm_num) (by simpa using factor) (by simpa using cost.le)
    zero plus middle minus (firstWitness modes _ ratio lo zero) (secondWitness modes) ?_
  linarith only [creditBound modes]

end Device

theorem universal : UniversalBound := by
  exact reduceToFullRank fun _ device => device.fullRank

end P80
