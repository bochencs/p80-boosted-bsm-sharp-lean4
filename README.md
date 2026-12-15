# Problem 80: Bell discrimination with rank-two coupling

**Sharp optimum: `5/8` (Lean 4.35.0).** `P80.universal : P80.UniversalBound`
in `P80/FullRank.lean` proves the upper bound for every finite device with
coupling rank at most two, every allowed Bell basis and every unambiguous
decision rule. `P80.Example.achievable` attains it. The rank condition concerns
the signal columns on the ancillary footprint; the theorem makes no claim
for unrestricted coupling rank.

Accepted Problem 80 contribution **#857**, *A sharp coupling-rank bound for
passive Bell measurements* (`bochencs/frontier-p80-boosted-bsm`), gives an
analytic proof and finite Python checks. This package formalizes the result
end to end in Lean 4.35.0: the sharp `5/8` upper bound for signal coupling
rank at most two and its exact attainment by the six-mode analyzer of #857.

## What is checked

- `Model` defines four orthonormal signal columns, an orthogonal normalized
  symmetric two-photon tensor, maximally entangled bases, ordered photon slots,
  unambiguous decisions and uniform-prior success. Coupling means factorization
  of the four restricted signal columns through two coordinates.
- `Creation`, `Exterior` and `Outside` prove the shuffle norm, Cauchy–Binet and
  the outside bound `(1-p)/2`, where `p` is the geometric mean of the two
  restricted Gram determinants.
- `Reduction` proves the inside/outside split and the stronger `1/2` bound if
  either restricted determinant vanishes. `Capacity` proves `p ≤ 1/4` by
  summing the passivity identity over a basis of the restricted row span.
- `Projection` constructs the common two-mode basis and proves Parseval for
  the three symmetric amplitudes. A nonzero linear constraint on accepted
  inside rows bounds their mass by two. Bell symmetry then forces balanced
  splitting whenever the inside score exceeds the coupling.
- `Filtered` derives the filter parameters, exact cost and zero-spin identities
  in the eigenbasis of the first signal block. `Moments` contracts the ordered
  amplitudes over the last two slots. `Axis`, `FirstClick` and `SecondClick`
  prove the spin witnesses. `FullRank` combines them with `Bounds`, `Spin`
  and `Optimum` to discharge the last premise of `P80.reduceToFullRank`.
- `Witness`, `Analyzer` and `Attainment` construct the interferometer, verify
  the independent ancilla and prove `P80.Example.achievable`. For this same
  device `P80.Example.analyzerBound` in `Optimum` bounds every unambiguous rule
  for every allowed Bell basis, by summing absolute determinants over all 1296
  ordered tuples. The witness also has a separate 126-pattern count.

## Reproduction

Use Python 3.9 or newer and Lean via elan. From this directory, with the pinned
dependencies and their compiled objects available, run `python3 verify.py`.
On a fresh checkout, run `lake exe cache get` first to fetch Mathlib objects.
The verifier checks hashes and the saved transcript, then runs:

```sh
lake build
lake env lean AxiomCheck.lean
lake env leanchecker --verbose P80
```

`python3 verify.py --offline` checks the distribution and recorded results
without invoking Lean. The audit covers 156 source theorems and 20 modules.
It checks the type of `P80.universal` in Lean and limits dependencies to
`propext`, `Classical.choice` and `Quot.sound`.
The saved transcript records a successful incremental build and
module replay, not a rebuild of Mathlib. `Replay-complete` is appended by the
runner only after the checker exits successfully.

To typeset the note, run `pdflatex -halt-on-error main.tex` twice in a working
copy. The SHA-256 manifest covers the distributed files except itself.
Repository metadata and `trace/verification.jsonl` are outside the manifest.
