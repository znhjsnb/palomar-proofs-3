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
# Solution: Elementary Bounds for Erdős Problem 459 and Counterexample to Erdős Problem 649

Sorry-free Lean 4 / Mathlib proofs for `Erdos459.erdos_459`,
`Erdos459.erdos_459.variants.upper_tight`, and `Erdos649.erdos_649`.
-/

@[expose] public section

namespace Nat

/-- The greatest prime divisor of a natural number `n > 1`.

Takes the junk value `0` for `n = 0` and `1` for `n = 1`. -/
def maxPrimeFac (n : ℕ) : ℕ := if n = 1 then 1 else n.primeFactorsList.getLastI

private lemma maxPrimeFac_zero : maxPrimeFac 0 = 0 := by
  simp [maxPrimeFac, List.getLastI]

private lemma maxPrimeFac_one : maxPrimeFac 1 = 1 := rfl

private lemma prime_maxPrimeFac_of_one_lt (n : ℕ) (h : 1 < n) :
    Prime (maxPrimeFac n) := by
  have hn : n.primeFactorsList ≠ [] := (primeFactorsList_ne_nil n).2 h
  have hmem : n.primeFactorsList.getLast hn ∈ n.primeFactorsList := List.getLast_mem hn
  have hprime : Prime (n.primeFactorsList.getLast hn) := prime_of_mem_primeFactorsList hmem
  simpa [maxPrimeFac, h.ne', List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hn] using hprime

private lemma maxPrimeFac_dvd : ∀ {n : ℕ}, maxPrimeFac n ∣ n
  | 0 => by simp [maxPrimeFac_zero]
  | 1 => by simp [maxPrimeFac_one]
  | n + 2 => by
    have hn : 1 < n + 2 := by omega
    have hlist : (n + 2).primeFactorsList ≠ [] :=
      (primeFactorsList_ne_nil (n + 2)).2 hn
    have hmem : (n + 2).primeFactorsList.getLast hlist ∈ (n + 2).primeFactorsList :=
      List.getLast_mem hlist
    have hdvd : (n + 2).primeFactorsList.getLast hlist ∣ n + 2 :=
      dvd_of_mem_primeFactorsList hmem
    simpa [maxPrimeFac, hn.ne', List.getLastI_eq_getLast?_getD,
      List.getLast?_eq_getLast_of_ne_nil hlist] using hdvd

private lemma le_maxPrimeFac
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h_dvd : p ∣ n) :
    p ≤ maxPrimeFac n := by
  have hmem : p ∈ n.primeFactorsList := (mem_primeFactorsList hn).2 ⟨hp, h_dvd⟩
  have hlist : n.primeFactorsList ≠ [] := List.ne_nil_of_mem hmem
  have hn_one : n ≠ 1 := ((primeFactorsList_ne_nil n).1 hlist).ne'
  have hp_last : p ≤ n.primeFactorsList.getLast hlist :=
    (primeFactorsList_sorted n).pairwise.rel_getLast hmem
  simpa [maxPrimeFac, hn_one, List.getLastI_eq_getLast?_getD,
    List.getLast?_eq_getLast_of_ne_nil hlist] using hp_last

private lemma one_lt_maxPrimeFac_iff (n : ℕ) :
    1 < maxPrimeFac n ↔ 1 < n := by
  rcases lt_trichotomy n 1 with hn | rfl | hn
  · simp only [Nat.lt_one_iff] at hn
    simp [hn, maxPrimeFac_zero]
  · simp [maxPrimeFac_one]
  · simpa [hn] using (prime_maxPrimeFac_of_one_lt n hn).one_lt

end Nat

namespace Erdos459

/--
The function from Erdős Problem 459, in its equivalent form: `f u` is the smallest `v > u`
all of whose prime factors divide `u`.
-/
noncomputable def f (u : ℕ) : ℕ := sInf {v | u < v ∧ v.primeFactors ⊆ u.primeFactors}

theorem erdos_459 {u : ℕ} (hu : 2 ≤ u) : u + 2 ≤ f u ∧ f u ≤ u ^ 2 := by
  have hsq : u ^ 2 ∈ {v : ℕ | u < v ∧ v.primeFactors ⊆ u.primeFactors} := by
    refine ⟨by nlinarith [Nat.mul_le_mul_right u hu], ?_⟩
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp, hpp.dvd_of_dvd_pow hd, by omega⟩
  unfold f
  refine ⟨le_csInf ⟨_, hsq⟩ ?_, Nat.sInf_le hsq⟩
  rintro v ⟨hv, hsub⟩
  by_contra! h
  obtain rfl : v = u + 1 := by omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : u + 1 ≠ 1)
  have hm : p ∈ (u + 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have hpu := (Nat.mem_primeFactors.mp (hsub hm)).2.1
  exact hp.ne_one (by simpa using Nat.dvd_sub hd hpu)

theorem erdos_459.variants.upper_tight {p : ℕ} (hp : p.Prime) : f p = p ^ 2 := by
  unfold f
  apply IsLeast.csInf_eq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [pow_two] using (mul_lt_mul_of_pos_left hp.one_lt hp.pos)
  · intro q hq
    obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_of_dvd_pow hdvd, hp.ne_zero⟩
  · rintro n ⟨hn, hsub⟩
    have hnpos := lt_trans hp.pos hn
    have hd {d : ℕ} (hdn : d ∣ n) (hd₁ : d ≠ 1) : p ∣ d := by
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd₁
      have hqn : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqd hdn, hnpos.ne'⟩
      have he : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
        (Nat.mem_primeFactors.mp (hsub hqn)).2.1
      simpa only [he] using hqd
    obtain ⟨k, rfl⟩ := hd (dvd_refl n) (ne_of_gt (hp.one_lt.trans hn))
    have hk : k ≠ 1 := by rintro rfl; simp at hn
    obtain ⟨j, rfl⟩ := hd (d := k) ⟨p, Nat.mul_comm _ _⟩ hk
    exact Nat.le_of_dvd hnpos ⟨j, by ring⟩

end Erdos459

namespace Erdos649

theorem erdos_649 :
    ¬ ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q := by
  intro hall
  obtain ⟨n, hn, hn'⟩ := hall 2 7 (by decide) (by decide) (by decide)
  have h1n : 1 < n := by
    have := (Nat.one_lt_maxPrimeFac_iff n).mp (by omega)
    omega
  obtain ⟨k, hpow⟩ : ∃ k, n = 2 ^ k :=
    ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      (fun {q} hq hqd ↦
        le_antisymm (hn ▸ Nat.le_maxPrimeFac (by omega) hq hqd) hq.two_le)⟩
  have h7 : 7 ∣ n + 1 := hn' ▸ Nat.maxPrimeFac_dvd
  have hmod : 2 ^ k % 7 = 2 ^ (k % 3) % 7 := by
    conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hk3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases h : k % 3 <;> omega

end Erdos649
