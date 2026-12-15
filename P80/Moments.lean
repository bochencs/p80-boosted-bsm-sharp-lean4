module

public import P80.Filtered

@[expose] public noncomputable section
namespace P80.Device
open Finset Classical
open scoped ComplexConjugate

variable {size : ℕ} {device : Device size} (modes : device.Modes)

abbrev Vec (size : ℕ) := Fin size → ℂ

def dot (left right : Vec size) := ∑ row, left row * conj (right row)
def tensor (left right : Vec size) : Two size := fun first second => left first * right second
def tracePair (left right : Two size) := ∑ row, dot (left row) (right row)

theorem dotFlip (left right : Vec size) : dot right left = conj (dot left right) := by
  simp [dot, mul_comm]

theorem pairAdd (left mid right : Two size) :
    tracePair (left + mid) right = tracePair left right + tracePair mid right ∧
    tracePair left (mid + right) = tracePair left mid + tracePair left right := by
  simp [tracePair, dot, add_mul, mul_add, sum_add_distrib]

theorem pairScale (left right : Two size) (scalar : ℂ) :
    tracePair (scalar • left) right = scalar * tracePair left right ∧
    tracePair left (scalar • right) = conj scalar * tracePair left right := by
  simp [tracePair, dot, mul_sum, mul_assoc, mul_left_comm]

theorem pairTensor (left mid right last : Vec size) :
    tracePair (tensor left mid) (tensor right last) = dot left right * dot mid last := by
  simp only [tracePair, tensor, dot, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro first _
  apply sum_congr rfl
  intro second _
  ring

theorem pairZero (left : Two size) (mid right : Vec size)
    (sym : ∀ first second, left first second = left second first)
    (zero : ∀ row, dot (left row) right = 0) :
    tracePair left (tensor mid right) = 0 ∧ tracePair left (tensor right mid) = 0 ∧
    tracePair (tensor mid right) left = 0 ∧ tracePair (tensor right mid) left = 0 := by
  have one : tracePair left (tensor mid right) = 0 := by
    unfold tracePair
    apply sum_eq_zero
    intro first _
    have eq : dot (left first) (tensor mid right first) = conj (mid first) * dot (left first) right := by
      simp [dot, tensor, mul_sum, mul_left_comm]
    rw [eq, zero, mul_zero]
  have two : tracePair left (tensor right mid) = 0 := by
    unfold tracePair dot tensor at one ⊢
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl ?_) one
    intro first _
    apply sum_congr rfl
    intro second _
    rw [sym second first, mul_comm (right second)]
  have flip (other : Two size) : tracePair other left = conj (tracePair left other) := by
    simp [tracePair, dot, mul_comm]
  exact ⟨one,two,by rw [flip,one,map_zero],by rw [flip,two,map_zero]⟩

def slice (signal anc : Two size) (first second : Fin size) : Two size :=
  signal first second • anc + anc first second • signal + tensor (signal first) (anc second) +
    tensor (anc second) (signal first) + tensor (signal second) (anc first) +
    tensor (anc first) (signal second)

theorem sliceEq (signal anc : Two size) (first second third fourth : Fin size) :
    slice signal anc first second third fourth = shuffle signal anc (first,second,third,fourth) := by
  simp [slice,tensor,shuffle]; ring

def ancGram (device : Device size) (first second : Fin size) := dot (device.anc first) (device.anc second)

theorem ancTrace : tracePair device.anc device.anc = 1 := by
  simp [tracePair, dot, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_sum, device.normalized]

theorem rowOrth (signal : Two size) (sep : Separate signal device.anc) (first second : Fin size) :
    dot (signal first) (device.anc second) = 0 ∧ dot (device.anc second) (signal first) = 0 := by
  have eq : dot (device.anc second) (signal first) = 0 := by
    unfold dot
    simpa only [device.bosonic second, mul_comm] using sep.2 first second
  exact ⟨by rw [dotFlip,eq,map_zero],eq⟩

set_option maxHeartbeats 800000 in
theorem slicePair (left right : Two size) (sep₁ : Separate left device.anc)
    (sep₂ : Separate right device.anc) (sym₁ : ∀ first second, left first second = left second first)
    (sym₂ : ∀ first second, right first second = right second first) (first second : Fin size) :
    tracePair (slice left device.anc first second) (slice right device.anc first second) =
    left first second * conj (right first second) +
    device.anc first second * conj (device.anc first second) * tracePair left right +
    2 * (dot (left first) (right first) * device.ancGram second second +
      dot (left second) (right second) * device.ancGram first first +
      dot (left first) (right second) * device.ancGram second first +
      dot (left second) (right first) * device.ancGram first second) := by
  have lzero (row other) := pairZero left (right row) (device.anc other) sym₁
    (fun index => (rowOrth left sep₁ index other).1)
  have rzero (row other) := pairZero right (left row) (device.anc other) sym₂
    (fun index => (rowOrth right sep₂ index other).1)
  have azero (row other) := pairZero device.anc (device.anc row) (left other) device.bosonic
    (fun index => (rowOrth left sep₁ other index).2)
  have bzero (row other) := pairZero device.anc (device.anc row) (right other) device.bosonic
    (fun index => (rowOrth right sep₂ other index).2)
  have one : tracePair left device.anc = 0 := sum_eq_zero fun row _ => (rowOrth left sep₁ row row).1
  have two : tracePair device.anc right = 0 := sum_eq_zero fun row _ => (rowOrth right sep₂ row row).2
  simp only [slice, (pairAdd _ _ _).1, (pairAdd _ _ _).2, (pairScale _ _ _).1,
    (pairScale _ _ _).2, one, two, ancTrace, lzero, rzero, azero, bzero, pairTensor,
    rowOrth left sep₁, rowOrth right sep₂, ancGram]
  ring

theorem kernelSym (left right : Fin 2) (first second : Fin size) :
    kernelPair modes left right first second = kernelPair modes left right second first := by
  simp [kernelPair,add_comm]

def pairMoment (first second : Fin size) (left right other last : Fin 2) :=
  12 * ∑ third, ∑ fourth, entry modes (first,second,third,fourth) left right *
    conj (entry modes (first,second,third,fourth) other last)

theorem pairMomentEq (first second : Fin size) (left right other last : Fin 2) :
    pairMoment modes first second left right other last =
    tracePair (slice (kernelPair modes left right) device.anc first second)
      (slice (kernelPair modes other last) device.anc first second) := by
  have root : (Real.sqrt 12 : ℂ) * (Real.sqrt 12 : ℂ) = 12 := by
    rw [← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simp only [pairMoment, tracePair, dot, sliceEq, entry, map_div₀, Complex.conj_ofReal,
    div_mul_div_comm, root, ← sum_div, mul_div_cancel₀ _ (by norm_num : (12 : ℂ) ≠ 0)]

theorem kernelDot (first second : Fin size) (left right other last : Fin 2) :
    dot (kernelPair modes left right first) (kernelPair modes other last second) =
      amplitude modes first left * conj (amplitude modes second other) * (if last = right then 1 else 0) +
      amplitude modes first left * conj (amplitude modes second last) * (if other = right then 1 else 0) +
      amplitude modes first right * conj (amplitude modes second other) * (if last = left then 1 else 0) +
      amplitude modes first right * conj (amplitude modes second last) * (if other = left then 1 else 0) := by
  rw [← modeGram modes right last, ← modeGram modes right other, ← modeGram modes left last,
    ← modeGram modes left other]
  simp only [gram, mul_sum, ← sum_add_distrib, dot, kernelPair, map_add, map_mul]
  apply sum_congr rfl
  intro row _
  ring

theorem kernelTrace (left right other last : Fin 2) :
    tracePair (kernelPair modes left right) (kernelPair modes other last) =
      2 * ((if other = left then 1 else 0) * (if last = right then 1 else 0) +
        (if last = left then 1 else 0) * (if other = right then 1 else 0)) := by
  have eq := modeGram modes
  unfold gram at eq
  simp only [tracePair, kernelDot, sum_add_distrib, ← sum_mul, eq]
  ring

theorem contracted (left right : Two size) (sep : Separate right device.anc) (first : Fin size) :
    ∑ second, dot (left first) (right second) * device.ancGram second first = 0 := by
  simp only [ancGram, dot, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro other _
  rw [sum_comm]
  apply sum_eq_zero
  intro index _
  have factor (second : Fin size) : left first index * conj (right second index) *
      (device.anc second other * conj (device.anc first other)) =
      (left first index * conj (device.anc first other)) *
        (conj (right second index) * device.anc second other) := by ring
  simp only [factor, ← mul_sum, sep.1, mul_zero]

theorem firstMoment (first : Fin size) (left right other last : Fin 2) :
    ∑ second, pairMoment modes first second left right other last =
    3 * (dot (kernelPair modes left right first) (kernelPair modes other last first) +
      device.ancGram first first * tracePair (kernelPair modes left right) (kernelPair modes other last)) := by
  let low := kernelPair modes left right
  let high := kernelPair modes other last
  have reverse : ∑ second, dot (low second) (high first) * device.ancGram first second = 0 := by
    have eq := congrArg (starRingEnd ℂ) (contracted high low (kernelSeparate modes left right) first)
    simpa only [ancGram, map_sum, map_mul, ← dotFlip, map_zero] using eq
  have eq (second) := slicePair low high (kernelSeparate modes left right)
    (kernelSeparate modes other last) (kernelSym modes left right) (kernelSym modes other last) first second
  have trace : ∑ second, device.ancGram second second = 1 := ancTrace
  simp only [pairMomentEq]
  change (∑ second, tracePair (slice low device.anc first second) (slice high device.anc first second)) =
    3 * (dot (low first) (high first) + device.ancGram first first * tracePair low high)
  simp only [eq, sum_add_distrib, ← mul_sum, ← sum_mul, reverse, trace,
    contracted low high (kernelSeparate modes other last)]
  unfold tracePair ancGram dot
  ring

end P80.Device
