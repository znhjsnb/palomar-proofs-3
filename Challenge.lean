/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 znhjsnb.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Elementary Bounds for Erdős Problem 459 and Counterexample to Erdős Problem 649

This module collects three theorem statements from `google-deepmind/formal-conjectures`:
- `Erdos459.erdos_459` (from `FormalConjectures/ErdosProblems/459.lean`)
- `Erdos459.erdos_459.variants.upper_tight` (from `FormalConjectures/ErdosProblems/459.lean`)
- `Erdos649.erdos_649` (from `FormalConjectures/ErdosProblems/649.lean`)

Together with the verbatim upstream helper definitions `Erdos459.f` and `Nat.maxPrimeFac`
(from `FormalConjecturesForMathlib/Data/Nat/MaxPrimeFac.lean`).
See `formalization.yaml` for mathematical accounts, prior formalizations, and alignment.
-/

@[expose] public section

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. In `Erdos649.erdos_649`,
`p` and `q` are primes (`≥ 2`), so any `n` with `n.maxPrimeFac = p` satisfies `n > 1`
and the junk values at `0` and `1` cannot satisfy the equation. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

end Nat

namespace Erdos459

/--
The function from Erdős Problem 459, in its equivalent form: `f u` is the smallest `v > u`
all of whose prime factors divide `u`. For `u ≥ 2`, this coincides with the largest `v` such
that no `m ∈ (u, v)` is composed entirely of primes dividing `u * v`, since if `v₀` is the
least integer `> u` with `v₀.primeFactors ⊆ u.primeFactors`, then `(u * v₀).primeFactors =
u.primeFactors` (so no `m ∈ (u, v₀)` is composed of primes dividing `u * v₀`), while for any
`v > v₀`, `m = v₀ ∈ (u, v)` is composed of primes dividing `u` (and hence `u * v`).
-/
noncomputable def f (u : ℕ) : ℕ := sInf {v | u < v ∧ v.primeFactors ⊆ u.primeFactors}

/--
Elementary baseline estimate for Erdős Problem 459 (Erdős and Graham, 1980, p. 91):
for every integer $u \ge 2$, $u + 2 \le f(u) \le u^2$.

Note: Background observations on `erdosproblems.com/459` — including lower-bound attainment at
$u = 2^k - 2$ ($k \ge 2$) and Stijn Cambie's almost-all asymptotic $f(n) = (1 + o(1))n$ — are
not formalized by this theorem; only the baseline bounds $u + 2 \le f(u) \le u^2$ are proved.
-/
theorem erdos_459 {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 := by
  sorry

/--
Sharpness of the upper bound in Erdős Problem 459 at primes:
for every prime $p$, $f(p) = p^2$.
This proves sufficiency for prime $p$; necessity for composite $u$ is not claimed here.
-/
theorem erdos_459.variants.upper_tight {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := by
  sorry

end Erdos459

namespace Erdos649

/--
Negative resolution of Erdős Problem 649 (Erdős, 1995) as literally stated:
Let $P(m)$ denote the greatest prime factor of $m$. It is false that for all distinct primes
$p \ne q$, there exists $n \in \mathbb{N}$ such that $P(n) = p$ and $P(n + 1) = q$.

Excluding the trivial case $p = q$ weakens the negated universal statement, so this disproof is
strictly stronger than disproving the unrestricted universal claim. The proof uses the elementary
counterexample $(p, q) = (2, 7)$ ($2^k \not\equiv -1 \pmod{7}$). Background results such as
Mahler's 1935 finiteness bound and Alan Tong's stronger refutation for infinitely many $q$
per fixed $p$ are not formalized here.
-/
theorem erdos_649 :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  sorry

end Erdos649
