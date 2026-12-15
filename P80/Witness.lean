module

public import Std

@[expose] public section

namespace P80

abbrev Mode := Fin 6
abbrev Row := Mode → Int

def raw (row col : Mode) : Int :=
  let rows : List (List Int) :=
    [[1,0,0,1,1,1], [1,0,0,1,-1,-1], [0,1,-1,0,1,-1],
     [0,1,-1,0,-1,1], [1,1,1,-1,0,0], [1,-1,-1,-1,0,0]]
  ((rows[row.val]?).getD [])[col.val]?.getD 0

def modes := List.finRange 6

theorem orthogonal : ∀ first second : Mode,
    (modes.map fun col => raw first col * raw second col).sum =
      if first = second then 4 else 0 := by decide +kernel

def active (row : Mode) : Bool := raw row 4 != 0 || raw row 5 != 0

theorem restriction : ∀ row : Mode, (active row = true ↔ row.val < 4) ∧
    (active row = true → ∀ col : Fin 4,
      raw row ⟨col.val, by omega⟩ = raw row 0 * raw 0 ⟨col.val, by omega⟩ +
        raw row 1 * raw 2 ⟨col.val, by omega⟩) := by decide +kernel

theorem minor : active 0 ∧ active 2 ∧ raw 0 0 * raw 2 1 - raw 2 0 * raw 0 1 = 1 := by
  decide +kernel

def link (first second : Mode) : Int :=
  raw first 0 * raw second 0 + raw first 1 * raw second 1

theorem connected {Label : Type} (block : Mode → Label)
    (locality : ∀ first second, link first second ≠ 0 → block first = block second) :
    ∀ row, block row = block 0 := by
  have edges : ∀ row, link row 0 ≠ 0 ∨ link row 4 ≠ 0 := by decide +kernel
  intro row
  rcases edges row with direct | via
  · exact locality row 0 direct
  · exact (locality row 4 via).trans (locality 4 0 (by decide +kernel))

def pair (first second : Row) (left right : Mode) : Int :=
  first left * second right + first right * second left

def permanent (first second third fourth : Row) (left right : Mode) : Int :=
  pair first second left right * pair third fourth 4 5 +
  pair first third left right * pair second fourth 4 5 +
  pair first fourth left right * pair second third 4 5 +
  pair second third left right * pair first fourth 4 5 +
  pair second fourth left right * pair first third 4 5 +
  pair third fourth left right * pair first second 4 5

abbrev Pattern := Mode × Mode × Mode × Mode

def patterns : List Pattern :=
  modes.flatMap fun first =>
  (modes.drop first.val).flatMap fun second =>
  (modes.drop second.val).flatMap fun third =>
  (modes.drop third.val).map fun fourth => (first,second,third,fourth)

def amplitudes (clicks : Pattern) : List Int :=
  let (first,second,third,fourth) := clicks
  let perm := permanent (raw first) (raw second) (raw third) (raw fourth)
  [perm 0 2 + perm 1 3, perm 0 2 - perm 1 3, perm 0 3 + perm 1 2, perm 0 3 - perm 1 2]

def divisor (clicks : Pattern) : Nat :=
  let (first,second,third,fourth) := clicks
  (1 + [first].count second) * (1 + [first,second].count third) *
    (1 + [first,second,third].count fourth)

def mass (successOnly : Bool) (label : Fin 4) (clicks : Pattern) : Nat :=
  let values := amplitudes clicks
  let amplitude := (values[label.val]?).getD 0
  if successOnly && values.count 0 != 3 then 0
  else amplitude.natAbs ^ 2 * (24 / divisor clicks)

def total (successOnly : Bool) (label : Fin 4) : Nat :=
  (patterns.map (mass successOnly label)).sum

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem enumeration : patterns.length = 126 ∧ ∀ label, total false label = 512 * 24 := by
  decide +kernel

theorem conditional : total true 0 = 12288 ∧ total true 1 = 6144 ∧
    total true 2 = 9216 ∧ total true 3 = 3072 := by decide +kernel

theorem sharp : 8 * (total true 0 + total true 1 + total true 2 + total true 3) =
    5 * (4 * 512 * 24) := by
  obtain ⟨first, second, third, fourth⟩ := conditional
  rw [first, second, third, fourth]

end P80
