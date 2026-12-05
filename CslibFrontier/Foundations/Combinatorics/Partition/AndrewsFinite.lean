/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Foundations.Combinatorics.Partition.Basis
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Combinatorics.Partition.PackedCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Andrews' conjecture below `10⁴`, by kernel computation

Write `p₃(n)` for the number of partitions of `n` with no part divisible by `3` and `B(n)` for the
number of basis partitions of `n`. This file checks two finite statements by one kernel
computation (`decide +kernel`, about half a minute), using the packed evaluators of
`CslibFrontier.Foundations.Combinatorics.Partition.PackedCount`:

* `B(n) = p₃(n)` for `n ≤ 3` and `B(n) < p₃(n)` for `4 ≤ n < 10⁴`;
* `exp (103/50 · √m) ≤ 403 p₃(m)` for `m < 10⁴`, the base cases of the lower bound
  `p₃(m) ≥ e^(-6) e^(103/50 · √m)` (`403 < e⁶`).

For the second, the kernel computes for each `m` a rational upper bound for `exp (103/50 · √m)`: an
integer `r` with `103 · 1024 · √m ≤ r` (checked by squaring), the Taylor bound
`Real.exp_bound'` at `y = r / 13107200 ≤ 1`, and eight squarings in fixed point with `64` fractional
bits, each rounded up, since `103/50 · √m ≤ 2⁸ y`.

## Main results

* `Nat.Partition.andrews_of_lt_ten_thousand`: the conjecture's inequalities for `n < 10⁴`.
* `Nat.Partition.exp_le_card_restricted_of_lt_ten_thousand`: the base cases of the lower bound.
-/

public section

open Finset Nat.Partition.Packed

namespace Nat.Partition

/-! ### The base cases of the lower bound -/

/-- Newton's iteration for the integer square root of `t`, starting from `g`, with `f` steps. -/
private def newton : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, t, g => if (g + t / g) / 2 < g then newton f t ((g + t / g) / 2) else g

/-- `j` squarings in fixed point with `64` fractional bits, rounding up. -/
private def squareUp : ℕ → ℕ → ℕ
  | 0, E => E
  | j + 1, E => squareUp j ((E * E + 2 ^ 64 - 1) >>> 64)

/-- The denominator `D = 13107200 = 50 · 2¹⁸` of `y = r / D`. -/
private def expD : ℕ := 13107200

/-- The Taylor bound `∑_{i < 6} yⁱ / i! + 7 y⁶ / 4320` of `Real.exp_bound'` at `y = r / D`, times
`4320 D⁶`. -/
private def expNum (r : ℕ) : ℕ :=
  ((((((7 * r + 36 * expD) * r + 180 * expD ^ 2) * r + 720 * expD ^ 3) * r + 2160 * expD ^ 4) * r +
    4320 * expD ^ 5) * r + 4320 * expD ^ 6)

/-- `exp (103/50 · √m) ≤ 403 pm`, checked in fixed point. -/
private def baseOK (m pm : ℕ) : Bool :=
  let t := 10609 * m * 2 ^ 20
  let r := newton 64 t (2 ^ 24) + 1
  t ≤ r * r && r ≤ expD &&
    squareUp 8 ((expNum r * 2 ^ 64 + 4320 * expD ^ 6 - 1) / (4320 * expD ^ 6)) ≤ 403 * pm * 2 ^ 64

private theorem le_ceil_div (a b : ℕ) (hb : 0 < b) : a ≤ (a + b - 1) / b * b := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm]
  generalize b * ((a + b - 1) / b) = q at h1 ⊢
  omega

private theorem squareUp_spec : ∀ (j E : ℕ) (x : ℝ), Real.exp x ≤ E / 2 ^ 64 →
    Real.exp (x * 2 ^ j) ≤ squareUp j E / 2 ^ 64
  | 0, E, x, h => by simpa [squareUp] using h
  | j + 1, E, x, h => by
    have h2 : Real.exp (2 * x) ≤ ((E * E + 2 ^ 64 - 1) >>> 64 : ℕ) / 2 ^ 64 := by
      have hE := le_ceil_div (E * E) (2 ^ 64) (by positivity)
      rw [← Nat.shiftRight_eq_div_pow] at hE
      have hE' : (E * E : ℝ) ≤ ((E * E + 2 ^ 64 - 1) >>> 64 : ℕ) * 2 ^ 64 := by exact_mod_cast hE
      have hx : 0 ≤ Real.exp x := (Real.exp_pos x).le
      rw [two_mul, Real.exp_add, le_div_iff₀ (by positivity)]
      calc Real.exp x * Real.exp x * 2 ^ 64 ≤ (E / 2 ^ 64) * (E / 2 ^ 64) * 2 ^ 64 := by gcongr
        _ = (E * E : ℝ) / 2 ^ 64 := by ring
        _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; exact hE'
    have := squareUp_spec j _ (2 * x) h2
    rw [squareUp, show x * 2 ^ (j + 1) = 2 * x * 2 ^ j by ring]
    exact this

private theorem exp_le_expNum {r : ℕ} (hr : r ≤ expD) :
    Real.exp (r / expD) ≤ expNum r / (4320 * expD ^ 6) := by
  have hD : (0 : ℝ) < expD := by norm_num [expD]
  have h := Real.exp_bound' (x := r / expD) (by positivity)
    ((div_le_one hD).mpr (by exact_mod_cast hr)) (n := 6) (by norm_num)
  refine h.trans (le_of_eq ?_)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, expNum]
  push_cast
  field_simp
  ring

private theorem baseOK_spec {m pm : ℕ} (h : baseOK m pm = true) :
    Real.exp (103 / 50 * √m) ≤ 403 * pm := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hr⟩, hE⟩ := h
  generalize newton 64 (10609 * m * 2 ^ 20) (2 ^ 24) + 1 = r at ht hr hE
  have hD : (expD : ℝ) = 13107200 := by norm_num [expD]
  have h1 : 103 / 50 * √m ≤ (r / expD : ℝ) * 2 ^ 8 := by
    have hm : √m ≤ r / (103 * 1024) := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (by positivity)]
      have : ((10609 * m * 2 ^ 20 : ℕ) : ℝ) ≤ (r * r : ℕ) := by exact_mod_cast ht
      push_cast at this
      nlinarith
    rw [hD]
    nlinarith
  have h0 : Real.exp (r / expD) ≤ ((expNum r * 2 ^ 64 + 4320 * expD ^ 6 - 1) /
      (4320 * expD ^ 6) : ℕ) / 2 ^ 64 := by
    have hc := le_ceil_div (expNum r * 2 ^ 64) (4320 * expD ^ 6) (by norm_num [expD])
    have hc' : ((expNum r * 2 ^ 64 : ℕ) : ℝ) ≤ ((expNum r * 2 ^ 64 + 4320 * expD ^ 6 - 1) /
        (4320 * expD ^ 6) : ℕ) * ((4320 * expD ^ 6 : ℕ) : ℝ) := by exact_mod_cast hc
    refine (exp_le_expNum hr).trans ?_
    rw [div_le_div_iff₀ (by norm_num [expD]) (by positivity)]
    push_cast at hc'
    linarith
  have h2 := squareUp_spec 8 _ _ h0
  have hE' : (squareUp 8 ((expNum r * 2 ^ 64 + 4320 * expD ^ 6 - 1) / (4320 * expD ^ 6)) : ℝ) ≤
      403 * pm * 2 ^ 64 := by exact_mod_cast hE
  calc Real.exp (103 / 50 * √m) ≤ Real.exp (r / expD * 2 ^ 8) := Real.exp_le_exp.mpr h1
    _ ≤ _ := h2
    _ ≤ 403 * pm := by rw [div_le_iff₀ (by positivity)]; exact hE'

/-! ### The computation -/

/-- The check for one `m`: `B(m) = p₃(m)` for `m < 4`, `B(m) < p₃(m)` otherwise, and the base case
of the lower bound; `a = p₃(m)` and `b = B(m)`. -/
private def slotOK (m a b : ℕ) : Bool := (if m < 4 then b == a else decide (b < a)) && baseOK m a

/-- The whole check for `m < 10⁴`, with `296`-bit slots. -/
private def check : Bool :=
  match restrictedPacked (¬ 3 ∣ ·) 296 9999, basisPacked 296 9999 with
  | some P, some Q => checkAll 296 slotOK 64 0 10000 P Q
  | _, _ => false

/-- The kernel evaluates `check` in about half a minute. -/
private theorem check_eq_true : check = true := by
  decide +kernel

private theorem slotOK_of_lt {m : ℕ} (hm : m < 10000) :
    slotOK m #(restricted m (¬ 3 ∣ ·)) (basisCount m) = true := by
  have h := check_eq_true
  unfold check at h
  rcases hP : restrictedPacked (¬ 3 ∣ ·) 296 9999 with _ | P <;>
    rcases hQ : basisPacked 296 9999 with _ | Q <;> simp only [hP, hQ, Bool.false_eq_true] at h
  obtain ⟨c, rfl, hc⟩ := restrictedPacked_spec _ (by norm_num) (by norm_num) (by decide) hP
  obtain ⟨d, rfl, hd⟩ := basisPacked_spec (by norm_num) (by norm_num) hQ
  have := checkAll_spec slotOK 64 0 10000 c d (fun i hi => (hc i (by omega)).2)
    (fun i hi => (hd i (by omega)).2) h m hm
  rwa [Nat.zero_add, (hc m (by omega)).1, (hd m (by omega)).1] at this

/-- Andrews' conjecture for `n < 10⁴`: `B(n) ≤ p₃(n)`, strictly for `n > 3`. Kernel computation. -/
theorem andrews_of_lt_ten_thousand {n : ℕ} (hn : n < 10000) :
    #(basisPartitions n) ≤ #(restricted n (¬ 3 ∣ ·)) ∧
      (3 < n → #(basisPartitions n) < #(restricted n (¬ 3 ∣ ·))) := by
  have h := slotOK_of_lt hn
  simp only [slotOK, Bool.and_eq_true] at h
  rw [card_basisPartitions]
  split_ifs at h with h4
  · rw [beq_iff_eq] at h
    exact ⟨h.1.le, fun h3 => absurd h4 (by omega)⟩
  · rw [decide_eq_true_eq] at h
    exact ⟨h.1.le, fun _ => h.1⟩

/-- The base cases of the lower bound `p₃(m) ≥ e^(-6) e^(103/50 · √m)`:
`exp (103/50 · √m) ≤ 403 p₃(m)` for `m < 10⁴`. Kernel computation. -/
theorem exp_le_card_restricted_of_lt_ten_thousand {m : ℕ} (hm : m < 10000) :
    Real.exp (103 / 50 * √m) ≤ 403 * #(restricted m (¬ 3 ∣ ·)) := by
  have h := slotOK_of_lt hm
  simp only [slotOK, Bool.and_eq_true] at h
  exact baseOK_spec h.2

end Nat.Partition
