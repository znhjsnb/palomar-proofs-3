# Palomar Submission: Elementary Bounds for Erdős Problem 459 and Counterexample to Erdős Problem 649

Standard single-project Lean 4 (`v4.35.0-rc2`) / Mathlib submission containing three elementary
number-theoretic theorems matching verbatim statements from `google-deepmind/formal-conjectures`:

- `Erdos459.erdos_459` (`u + 2 ≤ f u ∧ f u ≤ u ^ 2` for `2 ≤ u`)
- `Erdos459.erdos_459.variants.upper_tight` (`f p = p ^ 2` for prime `p`)
- `Erdos649.erdos_649` (disproof of the universal consecutive greatest-prime-factor claim via `(p, q) = (2, 7)`)

`Challenge.lean` contains the verbatim upstream statements and helper definitions (`Erdos459.f` and
`Nat.maxPrimeFac`), and `Solution.lean` provides self-contained, sorry-free proofs using only
Mathlib and standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

See `formalization.yaml` for complete mathematical scope, prior formalizations, sources, and alignment.
