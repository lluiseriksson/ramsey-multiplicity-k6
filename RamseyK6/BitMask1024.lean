import Mathlib.Tactic
import Mathlib.Data.Finset.Card

/-!
# Verified 1024-bit SWAR Popcount in Pure Lean 4 Kernel Arithmetic

Defines a loop-free 1024-bit SWAR popcount `pop1024 : Nat → Nat` using only native GMP
bitwise/arithmetic operations, and proves for every `x < 2^1024` that

  `pop1024 x = (Finset.univ.filter fun i : Fin 1024 => x.testBit i.val).card`.

No `native_decide`, no axioms beyond Lean's standard core.
-/

namespace RamseyK6

set_option exponentiation.threshold 2048

open Finset BigOperators

/-- Precomputed 1024-bit SWAR masks as explicit hexadecimal literals (instant GMP constants). -/
def mask1024 : Nat :=
  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def swarM1 : Nat :=
  0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
def swarM2 : Nat :=
  0x3333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
def swarM4 : Nat :=
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def swarM8 : Nat :=
  0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def swarM16 : Nat :=
  0x0001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001

/-- Factoring `∀ j : Fin 1024, P j = true` into `32 × 32` keeps kernel recursion depth ≤ 32. -/
lemma forall_fin1024 (P : Fin 1024 → Bool)
    (h : ∀ a : Fin 32, ∀ b : Fin 32, P ⟨32 * a.val + b.val, by omega⟩ = true) :
    ∀ j : Fin 1024, P j = true := by
  intro j
  have heq : j = ⟨32 * (j.val / 32) + j.val % 32, by omega⟩ := by ext; dsimp; omega
  rw [heq]
  exact h ⟨j.val / 32, by omega⟩ ⟨j.val % 32, by omega⟩

/-- Loop-free 1024-bit SWAR popcount (addition-only, zero borrows). -/
def pop1024 (x : Nat) : Nat :=
  let x1 := (x &&& swarM1) + ((x >>> 1) &&& swarM1)
  let x2 := (x1 &&& swarM2) + ((x1 >>> 2) &&& swarM2)
  let x3 := (x2 &&& swarM4) + ((x2 >>> 4) &&& swarM4)
  let x4 := (x3 &&& swarM8) + ((x3 >>> 8) &&& swarM8)
  ((x4 * swarM16) >>> 1008) &&& 0xffff

/-- Helper: extracting the `k`-th `w`-bit lane of `x`. -/
def lane (w k x : Nat) : Nat := (x / 2 ^ (w * k)) % 2 ^ w

lemma lane_lt (w k x : Nat) : lane w k x < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

/-- Reconstruction of a natural number `< 2^(w * n)` from its `n` lanes of width `w`. -/
lemma eq_sum_lanes (w : Nat) : ∀ (n x : Nat), x < 2 ^ (w * n) →
    x = ∑ k ∈ Finset.range n, lane w k x * 2 ^ (w * k) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp only [mul_zero, pow_zero, Nat.lt_one_iff] at hx
    simp [hx]
  | succ n ih =>
    intro x hx
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ w * 2 ^ (w * n) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    have hq_lt : x / 2 ^ (w * n) < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      omega
    have hr_lt : x % 2 ^ (w * n) < 2 ^ (w * n) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hsplit : x = x % 2 ^ (w * n) + (x / 2 ^ (w * n)) * 2 ^ (w * n) := by
      have := Nat.div_add_mod x (2 ^ (w * n)); linarith
    rw [Finset.sum_range_succ]
    have hlast : lane w n x = x / 2 ^ (w * n) := by
      unfold lane; exact Nat.mod_eq_of_lt hq_lt
    have hlow : ∀ k ∈ Finset.range n, lane w k (x % 2 ^ (w * n)) = lane w k x := by
      intro k hk
      simp only [Finset.mem_range] at hk
      unfold lane
      have hle : w * (k + 1) ≤ w * n := Nat.mul_le_mul_left w hk
      have hdiv_pow : 2 ^ (w * k) * 2 ^ w ∣ 2 ^ (w * n) := by
        rw [← pow_add, ← mul_add_one]
        exact Nat.pow_dvd_pow 2 hle
      obtain ⟨c, hc⟩ := hdiv_pow
      have hdiv_eq : x / 2 ^ (w * k) = (x % 2 ^ (w * n)) / 2 ^ (w * k) + (x / 2 ^ (w * n)) * c * 2 ^ w := by
        have hpos : 0 < 2 ^ (w * k) := Nat.two_pow_pos _
        conv_lhs => rw [hsplit, hc]
        have hrew : x % (2 ^ (w * k) * 2 ^ w * c) + x / (2 ^ (w * k) * 2 ^ w * c) * (2 ^ (w * k) * 2 ^ w * c) =
            x % (2 ^ (w * k) * 2 ^ w * c) + (x / (2 ^ (w * k) * 2 ^ w * c) * c * 2 ^ w) * 2 ^ (w * k) := by ring
        rw [hrew, Nat.add_mul_div_right _ _ hpos, ← hc]
      rw [hdiv_eq, Nat.add_mul_mod_self_right]
    rw [hlast]
    have hih := ih (x % 2 ^ (w * n)) hr_lt
    have hsum_low : ∑ k ∈ Finset.range n, lane w k (x % 2 ^ (w * n)) * 2 ^ (w * k) =
        ∑ k ∈ Finset.range n, lane w k x * 2 ^ (w * k) :=
      Finset.sum_congr rfl fun k hk => by rw [hlow k hk]
    rw [hsum_low] at hih
    linarith

/-- Uniqueness of base-`2^w` digits. -/
lemma lane_of_sum (w : Nat) : ∀ (n : Nat) (f : Nat → Nat),
    (∀ k < n, f k < 2 ^ w) →
    (∑ k ∈ Finset.range n, f k * 2 ^ (w * k)) < 2 ^ (w * n) ∧
    ∀ k < n, lane w k (∑ j ∈ Finset.range n, f j * 2 ^ (w * j)) = f k := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    obtain ⟨hlt_n, hlane_n⟩ := ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    have hfn : f n < 2 ^ w := hf n (Nat.lt_succ_self n)
    have hsum_eq : ∑ j ∈ Finset.range (n + 1), f j * 2 ^ (w * j) =
        (∑ j ∈ Finset.range n, f j * 2 ^ (w * j)) + f n * 2 ^ (w * n) := Finset.sum_range_succ _ _
    have hpow : 2 ^ (w * (n + 1)) = 2 ^ (w * n) * 2 ^ w := by rw [mul_add, mul_one, pow_add]
    have hlt : (∑ j ∈ Finset.range (n + 1), f j * 2 ^ (w * j)) < 2 ^ (w * (n + 1)) := by
      rw [hsum_eq, hpow]
      have h1 : f n + 1 ≤ 2 ^ w := hfn
      have h2 : (f n + 1) * 2 ^ (w * n) ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_right _ h1
      nlinarith
    refine ⟨hlt, fun k hk => ?_⟩
    rw [hsum_eq]
    by_cases hkn : k < n
    · have hle : w * (k + 1) ≤ w * n := Nat.mul_le_mul_left w hkn
      have hdiv_pow : 2 ^ (w * k) * 2 ^ w ∣ 2 ^ (w * n) := by
        rw [← pow_add, ← mul_add_one]; exact Nat.pow_dvd_pow 2 hle
      obtain ⟨c, hc⟩ := hdiv_pow
      unfold lane
      rw [hc]
      have hrew : (∑ j ∈ Finset.range n, f j * 2 ^ (w * j)) + f n * (2 ^ (w * k) * 2 ^ w * c) =
          (∑ j ∈ Finset.range n, f j * 2 ^ (w * j)) + (f n * c * 2 ^ w) * 2 ^ (w * k) := by ring
      rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
      exact hlane_n k hkn
    · have hk_eq : k = n := by omega
      subst hk_eq
      unfold lane
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt_n, zero_add,
          Nat.mod_eq_of_lt hfn]

/-- No-carry lane addition. -/
lemma lane_add_no_carry (w n a b : Nat) (ha : a < 2 ^ (w * n)) (hb : b < 2 ^ (w * n))
    (hsum : ∀ k < n, lane w k a + lane w k b < 2 ^ w) :
    a + b < 2 ^ (w * n) ∧ ∀ k < n, lane w k (a + b) = lane w k a + lane w k b := by
  have heq : a + b = ∑ k ∈ Finset.range n, (lane w k a + lane w k b) * 2 ^ (w * k) := by
    conv_lhs => rw [eq_sum_lanes w n a ha, eq_sum_lanes w n b hb]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact lane_of_sum w n (fun k => lane w k a + lane w k b) hsum

/-- Bit characterization of `lane w k x`. -/
lemma testBit_lane (w k x i : Nat) :
    (lane w k x).testBit i = (decide (i < w) && x.testBit (w * k + i)) := by
  unfold lane
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]

/-- Helper: `x < 2 ^ 1024 ↔ x >>> 1024 = 0`. -/
lemma lt_two_pow_1024_of_shr (x : Nat) (h : x >>> 1024 = 0) : x < 2 ^ 1024 := by
  have hdiv : x / 2 ^ 1024 = 0 := by simpa [Nat.shiftRight_eq_div_pow] using h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 1024)).mp hdiv

lemma mask1024_lt : mask1024 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma swarM1_lt : swarM1 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma swarM2_lt : swarM2 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma swarM4_lt : swarM4 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl
lemma swarM8_lt : swarM8 < 2 ^ 1024 := lt_two_pow_1024_of_shr _ rfl

lemma testBit_swarM1 : ∀ j : Fin 1024, swarM1.testBit j.val = decide (j.val % 2 < 1) := by
  intro j
  have h := forall_fin1024 (fun i => swarM1.testBit i.val == decide (i.val % 2 < 1)) (by decide) j
  exact beq_iff_eq.mp h

lemma testBit_swarM2 : ∀ j : Fin 1024, swarM2.testBit j.val = decide (j.val % 4 < 2) := by
  intro j
  have h := forall_fin1024 (fun i => swarM2.testBit i.val == decide (i.val % 4 < 2)) (by decide) j
  exact beq_iff_eq.mp h

lemma testBit_swarM4 : ∀ j : Fin 1024, swarM4.testBit j.val = decide (j.val % 8 < 4) := by
  intro j
  have h := forall_fin1024 (fun i => swarM4.testBit i.val == decide (i.val % 8 < 4)) (by decide) j
  exact beq_iff_eq.mp h

lemma testBit_swarM8 : ∀ j : Fin 1024, swarM8.testBit j.val = decide (j.val % 16 < 8) := by
  intro j
  have h := forall_fin1024 (fun i => swarM8.testBit i.val == decide (i.val % 16 < 8)) (by decide) j
  exact beq_iff_eq.mp h

/-- Geometric sum identity `65535 * ∑_{j < n} 2^(16*j) + 1 = 2^(16*n)` proved by simple induction! -/
lemma geom16_mul (n : Nat) : 65535 * (∑ j ∈ Finset.range n, 2 ^ (16 * j)) + 1 = 2 ^ (16 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, mul_add, mul_one, pow_add]
    have h216 : (2 : Nat) ^ 16 = 65536 := by norm_num
    rw [h216]
    linarith

lemma swarM16_eq_sum : swarM16 = ∑ j ∈ Finset.range 64, 2 ^ (16 * j) := by
  have h1 := geom16_mul 64
  have h2 : 65535 * swarM16 + 1 = (65536 : Nat) ^ 64 := by decide
  have hpow : (65536 : Nat) ^ 64 = 2 ^ (16 * 64) := by
    rw [show (65536 : Nat) = 2 ^ 16 by norm_num, ← pow_mul]
  rw [hpow] at h2
  have hmul : 65535 * swarM16 = 65535 * ∑ j ∈ Finset.range 64, 2 ^ (16 * j) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

/-- Generic lane masking lemma. -/
lemma lane_and_mask (h n m x : Nat) (hn : 2 * h * n = 1024)
    (hm : ∀ j : Fin 1024, m.testBit j.val = decide (j.val % (2 * h) < h))
    (hm_lt : m < 2 ^ 1024) :
    (x &&& m) < 2 ^ (2 * h * n) ∧
    ((x >>> h) &&& m) < 2 ^ (2 * h * n) ∧
    (∀ k < n, lane (2 * h) k (x &&& m) = lane h (2 * k) x) ∧
    (∀ k < n, lane (2 * h) k ((x >>> h) &&& m) = lane h (2 * k + 1) x) := by
  have hlt1 : (x &&& m) < 2 ^ (2 * h * n) := by
    rw [hn]; exact Nat.lt_of_le_of_lt Nat.and_le_right hm_lt
  have hlt2 : ((x >>> h) &&& m) < 2 ^ (2 * h * n) := by
    rw [hn]; exact Nat.lt_of_le_of_lt Nat.and_le_right hm_lt
  refine ⟨hlt1, hlt2, ?_, ?_⟩
  · intro k hk
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_lane, testBit_lane, Nat.testBit_and]
    by_cases hi : i < h
    · have hi2 : i < 2 * h := by omega
      have hidx : 2 * h * k + i < 1024 := by nlinarith
      have hmod : (2 * h * k + i) % (2 * h) = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
      have hmb := hm ⟨2 * h * k + i, hidx⟩
      simp only [hmod, hi, decide_true] at hmb
      have harg : 2 * h * k + i = h * (2 * k) + i := by ring
      rw [hmb, Bool.and_true, harg]
      simp only [hi, hi2, decide_true, Bool.true_and]
    · by_cases hi2 : i < 2 * h
      · have hidx : 2 * h * k + i < 1024 := by nlinarith
        have hmod : (2 * h * k + i) % (2 * h) = i := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
        have hmb := hm ⟨2 * h * k + i, hidx⟩
        simp only [hmod, hi, decide_false] at hmb
        rw [hmb, Bool.and_false]
        simp only [hi, decide_false, Bool.false_and, Bool.and_false]
      · simp [hi, hi2]
  · intro k hk
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_lane, testBit_lane, Nat.testBit_and, Nat.testBit_shiftRight]
    by_cases hi : i < h
    · have hi2 : i < 2 * h := by omega
      have hidx : 2 * h * k + i < 1024 := by nlinarith
      have hmod : (2 * h * k + i) % (2 * h) = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
      have hmb := hm ⟨2 * h * k + i, hidx⟩
      simp only [hmod, hi, decide_true] at hmb
      have harg : h + (2 * h * k + i) = h * (2 * k + 1) + i := by ring
      rw [hmb, Bool.and_true, harg]
      simp only [hi, hi2, decide_true, Bool.true_and]
    · by_cases hi2 : i < 2 * h
      · have hidx : 2 * h * k + i < 1024 := by nlinarith
        have hmod : (2 * h * k + i) % (2 * h) = i := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
        have hmb := hm ⟨2 * h * k + i, hidx⟩
        simp only [hmod, hi, decide_false] at hmb
        rw [hmb, Bool.and_false]
        simp only [hi, decide_false, Bool.false_and, Bool.and_false]
      · simp [hi, hi2]

/-- Stage 5: multiplying `x4 = ∑_{j < 64} a_j * 2^(16*j)` (with `a_j ≤ 16`) by `swarM16`
places `∑_{j < 64} a_j` cleanly in bits `[1008 .. 1023]`. -/
lemma stage5_mul (a : Nat → Nat) (ha : ∀ j < 64, a j ≤ 16) :
    let x4 := ∑ j ∈ Finset.range 64, a j * 2 ^ (16 * j)
    ((x4 * swarM16) >>> 1008) &&& 0xffff = ∑ j ∈ Finset.range 64, a j := by
  intro x4
  have hsum_le : ∑ j ∈ Finset.range 64, a j ≤ 1024 := by
    calc ∑ j ∈ Finset.range 64, a j
        ≤ ∑ _j ∈ Finset.range 64, 16 := Finset.sum_le_sum fun j hj => ha j (Finset.mem_range.mp hj)
      _ = 1024 := by simp
  have hexp : x4 * swarM16 =
      (∑ j ∈ Finset.range 64, ∑ k ∈ (Finset.range 64).filter (fun k => j + k < 63), a j * 2 ^ (16 * (j + k))) +
      (∑ j ∈ Finset.range 64, a j) * 2 ^ 1008 +
      (∑ j ∈ Finset.range 64, ∑ k ∈ (Finset.range 64).filter (fun k => 64 ≤ j + k), a j * 2 ^ (16 * (j + k - 64))) * 2 ^ 1024 := by
    rw [swarM16_eq_sum]
    dsimp only [x4]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    have hj64 : j < 64 := Finset.mem_range.mp hj
    have hpart : ∀ k ∈ Finset.range 64,
        a j * 2 ^ (16 * j) * 2 ^ (16 * k) =
        (if j + k < 63 then a j * 2 ^ (16 * (j + k)) else 0) +
        (if j + k = 63 then a j * 2 ^ 1008 else 0) +
        (if 64 ≤ j + k then a j * 2 ^ (16 * (j + k - 64)) * 2 ^ 1024 else 0) := by
      intro k _
      by_cases h1 : j + k < 63
      · have h2 : ¬ j + k = 63 := by omega
        have h3 : ¬ 64 ≤ j + k := by omega
        rw [if_pos h1, if_neg h2, if_neg h3, add_zero, add_zero, mul_assoc, ← pow_add, ← mul_add]
      · by_cases h2 : j + k = 63
        · have h3 : ¬ 64 ≤ j + k := by omega
          rw [if_neg h1, if_pos h2, if_neg h3, zero_add, add_zero, mul_assoc, ← pow_add, ← mul_add, h2]
        · have h3 : 64 ≤ j + k := by omega
          rw [if_neg h1, if_neg h2, if_pos h3, zero_add, zero_add, mul_assoc, ← pow_add, mul_assoc, ← pow_add]
          congr 2; omega
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [← Finset.sum_filter, ← Finset.sum_mul]
    have hmid : ∑ k ∈ (Finset.range 64).filter (fun k => j + k = 63), a j = a j := by
      have hsing : (Finset.range 64).filter (fun k => j + k = 63) = {63 - j} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
      rw [hsing, Finset.sum_singleton]
    rw [hmid]
  set low := ∑ j ∈ Finset.range 64, ∑ k ∈ (Finset.range 64).filter (fun k => j + k < 63), a j * 2 ^ (16 * (j + k))
  set mid := ∑ j ∈ Finset.range 64, a j
  set high := ∑ j ∈ Finset.range 64, ∑ k ∈ (Finset.range 64).filter (fun k => 64 ≤ j + k), a j * 2 ^ (16 * (j + k - 64))
  have hlow_lt : low < 2 ^ 1008 := by
    have hgeom : 65535 * (∑ s ∈ Finset.range 63, 2 ^ (16 * s)) + 1 = 2 ^ 1008 := by
      simpa using geom16_mul 63
    have h1 : low ≤ 64 * (16 * ∑ s ∈ Finset.range 63, 2 ^ (16 * s)) := by
      dsimp only [low]
      have hinner : ∀ j ∈ Finset.range 64,
          (∑ k ∈ (Finset.range 64).filter (fun k => j + k < 63), a j * 2 ^ (16 * (j + k))) ≤
          16 * ∑ s ∈ Finset.range 63, 2 ^ (16 * s) := by
        intro j hj
        have hj64 : j < 64 := Finset.mem_range.mp hj
        rw [Finset.mul_sum]
        calc ∑ k ∈ (Finset.range 64).filter (fun k => j + k < 63), a j * 2 ^ (16 * (j + k))
            ≤ ∑ k ∈ (Finset.range 64).filter (fun k => j + k < 63), 16 * 2 ^ (16 * (j + k)) :=
              Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (ha j hj64)
          _ = ∑ s ∈ ((Finset.range 64).filter (fun k => j + k < 63)).image (fun k => j + k), 16 * 2 ^ (16 * s) := by
              rw [Finset.sum_image (fun k1 _ k2 _ h => by omega)]
          _ ≤ ∑ s ∈ Finset.range 63, 16 * 2 ^ (16 * s) := by
              apply Finset.sum_le_sum_of_subset
              intro s hs
              rcases Finset.mem_image.mp hs with ⟨k, hk, rfl⟩
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      calc ∑ j ∈ Finset.range 64, ∑ k ∈ (Finset.range 64).filter (fun k => j + k < 63), a j * 2 ^ (16 * (j + k))
          ≤ ∑ _j ∈ Finset.range 64, (16 * ∑ s ∈ Finset.range 63, 2 ^ (16 * s)) := Finset.sum_le_sum hinner
        _ = 64 * (16 * ∑ s ∈ Finset.range 63, 2 ^ (16 * s)) := by simp
    have h2 : 64 * (16 * ∑ s ∈ Finset.range 63, 2 ^ (16 * s)) ≤ 65535 * ∑ s ∈ Finset.range 63, 2 ^ (16 * s) := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
    exact Nat.lt_of_le_of_lt (h1.trans h2) (by rw [← hgeom]; exact Nat.lt_succ_self _)
  have hshift : (x4 * swarM16) >>> 1008 = mid + high * 65536 := by
    rw [Nat.shiftRight_eq_div_pow, hexp]
    have hpow24 : (2 : Nat) ^ 1024 = 65536 * 2 ^ 1008 := by
      have : (2 : Nat) ^ 16 = 65536 := by norm_num
      rw [← this, ← pow_add]
    have hrew : low + mid * 2 ^ 1008 + high * 2 ^ 1024 = low + (mid + high * 65536) * 2 ^ 1008 := by
      rw [hpow24]; ring
    rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow_lt, zero_add]
  rw [hshift]
  have hand : (mid + high * 65536) &&& 0xffff = (mid + high * 65536) % 65536 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod (mid + high * 65536) 16
  rw [hand, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- Main verified 1024-bit SWAR popcount theorem! -/
theorem pop1024_eq (x : Nat) :
    pop1024 x = (Finset.univ.filter fun i : Fin 1024 => x.testBit i.val).card := by
  unfold pop1024
  dsimp only
  have h0 : ∀ j < 1024, lane 1 j x = if x.testBit j then 1 else 0 := by
    intro j _
    unfold lane; rw [one_mul, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x / 2 ^ j % 2 = 1
    · simp [h]
    · simp [h]; omega
  have hm1 : ∀ j : Fin 1024, swarM1.testBit j.val = decide (j.val % (2 * 1) < 1) := testBit_swarM1
  obtain ⟨ha1, hb1, hla1, hlb1⟩ := lane_and_mask 1 512 swarM1 x (by norm_num) hm1 swarM1_lt
  obtain ⟨hx1_lt, hx1⟩ := lane_add_no_carry 2 512 _ _ ha1 hb1 (fun k hk => by
    rw [hla1 k hk, hlb1 k hk, h0 (2*k) (by omega), h0 (2*k+1) (by omega)]; split_ifs <;> norm_num)
  set x1 := (x &&& swarM1) + ((x >>> 1) &&& swarM1)
  have hx1_val : ∀ k < 512, lane 2 k x1 =
      ∑ r ∈ Finset.range 2, (if x.testBit (2 * k + r) then 1 else 0) := by
    intro k hk
    rw [hx1 k hk, hla1 k hk, hlb1 k hk, h0 (2*k) (by omega), h0 (2*k+1) (by omega),
        Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hx1_le : ∀ k < 512, lane 2 k x1 ≤ 2 := fun k hk => by
    rw [hx1_val k hk]; calc _ ≤ ∑ _r ∈ Finset.range 2, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = 2 := by simp
  have hm2 : ∀ j : Fin 1024, swarM2.testBit j.val = decide (j.val % (2 * 2) < 2) := testBit_swarM2
  obtain ⟨ha2, hb2, hla2, hlb2⟩ := lane_and_mask 2 256 swarM2 x1 (by norm_num) hm2 swarM2_lt
  obtain ⟨hx2_lt, hx2⟩ := lane_add_no_carry 4 256 _ _ ha2 hb2 (fun k hk => by
    rw [hla2 k hk, hlb2 k hk]; have := hx1_le (2*k) (by omega); have := hx1_le (2*k+1) (by omega); omega)
  set x2 := (x1 &&& swarM2) + ((x1 >>> 2) &&& swarM2)
  have hx2_val : ∀ k < 256, lane 4 k x2 =
      ∑ r ∈ Finset.range 4, (if x.testBit (4 * k + r) then 1 else 0) := by
    intro k hk
    rw [hx2 k hk, hla2 k hk, hlb2 k hk, hx1_val (2*k) (by omega), hx1_val (2*k+1) (by omega)]
    rw [show (4 : Nat) = 2 + 2 by rfl, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro r _; congr 1; congr 1; congr 1; omega
    · apply Finset.sum_congr rfl; intro r _; congr 1; congr 1; congr 1; omega
  have hx2_le : ∀ k < 256, lane 4 k x2 ≤ 4 := fun k hk => by
    rw [hx2_val k hk]; calc _ ≤ ∑ _r ∈ Finset.range 4, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = 4 := by simp
  have hm4 : ∀ j : Fin 1024, swarM4.testBit j.val = decide (j.val % (2 * 4) < 4) := testBit_swarM4
  obtain ⟨ha3, hb3, hla3, hlb3⟩ := lane_and_mask 4 128 swarM4 x2 (by norm_num) hm4 swarM4_lt
  obtain ⟨hx3_lt, hx3⟩ := lane_add_no_carry 8 128 _ _ ha3 hb3 (fun k hk => by
    rw [hla3 k hk, hlb3 k hk]; have := hx2_le (2*k) (by omega); have := hx2_le (2*k+1) (by omega); omega)
  set x3 := (x2 &&& swarM4) + ((x2 >>> 4) &&& swarM4)
  have hx3_val : ∀ k < 128, lane 8 k x3 =
      ∑ r ∈ Finset.range 8, (if x.testBit (8 * k + r) then 1 else 0) := by
    intro k hk
    rw [hx3 k hk, hla3 k hk, hlb3 k hk, hx2_val (2*k) (by omega), hx2_val (2*k+1) (by omega)]
    rw [show (8 : Nat) = 4 + 4 by rfl, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro r _; congr 1; congr 1; congr 1; omega
    · apply Finset.sum_congr rfl; intro r _; congr 1; congr 1; congr 1; omega
  have hx3_le : ∀ k < 128, lane 8 k x3 ≤ 8 := fun k hk => by
    rw [hx3_val k hk]; calc _ ≤ ∑ _r ∈ Finset.range 8, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = 8 := by simp
  have hm8 : ∀ j : Fin 1024, swarM8.testBit j.val = decide (j.val % (2 * 8) < 8) := testBit_swarM8
  obtain ⟨ha4, hb4, hla4, hlb4⟩ := lane_and_mask 8 64 swarM8 x3 (by norm_num) hm8 swarM8_lt
  obtain ⟨hx4_lt, hx4⟩ := lane_add_no_carry 16 64 _ _ ha4 hb4 (fun k hk => by
    rw [hla4 k hk, hlb4 k hk]; have := hx3_le (2*k) (by omega); have := hx3_le (2*k+1) (by omega); omega)
  set x4 := (x3 &&& swarM8) + ((x3 >>> 8) &&& swarM8)
  have hx4_val : ∀ k < 64, lane 16 k x4 =
      ∑ r ∈ Finset.range 16, (if x.testBit (16 * k + r) then 1 else 0) := by
    intro k hk
    rw [hx4 k hk, hla4 k hk, hlb4 k hk, hx3_val (2*k) (by omega), hx3_val (2*k+1) (by omega)]
    rw [show (16 : Nat) = 8 + 8 by rfl, Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl; intro r _; congr 1; congr 1; congr 1; omega
    · apply Finset.sum_congr rfl; intro r _; congr 1; congr 1; congr 1; omega
  have hx4_le : ∀ k < 64, lane 16 k x4 ≤ 16 := fun k hk => by
    rw [hx4_val k hk]; calc _ ≤ ∑ _r ∈ Finset.range 16, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = 16 := by simp
  have hx4_eq : x4 = ∑ j ∈ Finset.range 64, lane 16 j x4 * 2 ^ (16 * j) := eq_sum_lanes 16 64 x4 hx4_lt
  change ((x4 * swarM16) >>> 1008) &&& 0xffff = _
  rw [hx4_eq, stage5_mul (fun j => lane 16 j x4) hx4_le]
  rw [Finset.sum_congr rfl fun j hj => hx4_val j (Finset.mem_range.mp hj)]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  let e : (Fin 64 × Fin 16) ≃ Fin 1024 :=
    { toFun := fun ⟨j, r⟩ => ⟨16 * j.val + r.val, by omega⟩
      invFun := fun i => (⟨i.val / 16, by omega⟩, ⟨i.val % 16, by omega⟩)
      left_inv := fun ⟨j, r⟩ => by ext <;> dsimp <;> omega
      right_inv := fun i => by ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [← Fin.sum_univ_eq_sum_range]
  rfl

end RamseyK6
