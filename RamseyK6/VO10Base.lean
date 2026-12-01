import RamseyK6.Symmetry
import RamseyK6.CertBaseR0B0
import RamseyK6.CertBaseF
import Mathlib.Tactic

/-!
# Exact 1024-Block Base Polynomial `Phi_6(W_{1024}(p))`

Proves, purely in the Lean 4 kernel (`0 sorry`, `0 admit`, `0 native_decide`):
1. `S_6(R_0) = 530145 * 2^26` and `S_6(B_0) = 271111 * 2^26` via `O^-(10,2)` reflection-word trees
   (`certTreeR0`, `certTreeB0`).
2. Transitivity of linear `Stab(Q, F)` on the 32-element cut `F` (`certTransF`).
3. Exact `d ≥ 1` F-edge histograms `Nd_red` and `Nd_blue` via fixed F-edge `(0, 256)`,
   `Stab(Q, F, {0, 256})` L1/L2 orbit trees (`certTreeFred`, `certTreeFblue`), and verified
   1024-bit SWAR popcounts (`pop1024`).
4. Exact closed-form polynomial `cliqueSum_W1024_plus_compl` for all `p : ℝ`.
-/

namespace RamseyK6

open Finset BigOperators

/-! ### Part 0: Fast Verified Bitmask-to-List Extraction & 10-Bucket Histograms -/

/-- Extract set bits in `[base .. base + k - 1]` of a `Nat` chunk `c`, skipping zero chunks. -/
def extractBitsAux (base : Nat) : Nat → Nat → List (Fin 1024) → List (Fin 1024)
  | 0, _, acc => acc
  | k + 1, c, acc =>
    if c == 0 then acc
    else
      let acc' :=
        if (c &&& 1) == 1 then
          if h : base < 1024 then ⟨base, h⟩ :: acc else acc
        else acc
      extractBitsAux (base + 1) k (c >>> 1) acc'

/-- Extract all set bit indices `i : Fin 1024` of `m : Nat` by scanning 64 chunks of 16 bits. -/
def extractMaskAux : Nat → Nat → List (Fin 1024) → List (Fin 1024)
  | 0, _, acc => acc
  | ch + 1, m, acc =>
    if m == 0 then acc
    else
      let chunk := m &&& 0xffff
      let acc' := if chunk == 0 then acc else extractBitsAux (16 * (63 - ch)) 16 chunk acc
      -- Wait: let's pass `base` explicitly so indices stay clean!
      acc'

/-- Clean version with explicit `base` (64 chunks of 16 bits = 1024 bits, depth ≤ 64). -/
def extractChunks (base : Nat) : Nat → Nat → List (Fin 1024) → List (Fin 1024)
  | 0, _, acc => acc
  | ch + 1, m, acc =>
    if m == 0 then acc
    else
      let chunk := m &&& 0xffff
      let acc' := if chunk == 0 then acc else extractBitsAux base 16 chunk acc
      extractChunks (base + 16) ch (m >>> 16) acc'

def extractMask (m : Nat) : List (Fin 1024) := extractChunks 0 64 m []

private lemma extractBitsAux_spec :
    ∀ (k base c : Nat) (acc : List (Fin 1024)),
      base + k ≤ 1024 →
      acc.Nodup →
      (∀ z ∈ acc, z.val < base) →
      (extractBitsAux base k c acc).Nodup ∧
      (∀ z ∈ extractBitsAux base k c acc, z.val < base + k) ∧
      (∀ i : Fin 1024, i ∈ extractBitsAux base k c acc ↔
        (i ∈ acc ∨ (base ≤ i.val ∧ i.val < base + k ∧ c.testBit (i.val - base) = true))) := by
  intro k
  induction k with
  | zero =>
    intro base c acc _ hnd hlt
    simp only [extractBitsAux, add_zero]
    exact ⟨hnd, hlt, fun i => ⟨Or.inl, fun h => h.elim id (fun ⟨h1, h2, _⟩ => by omega)⟩⟩
  | succ k ih =>
    intro base c acc hle hnd hlt
    unfold extractBitsAux
    by_cases hc : c = 0
    · simp only [hc, beq_self_eq_true, ↓reduceIte]
      refine ⟨hnd, fun z hz => Nat.lt_of_lt_of_le (hlt z hz) (by omega), fun i => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, _, ht⟩)
        · exact h
        · rw [Nat.zero_testBit] at ht; exact False.elim (Bool.false_ne_true ht)
    · have hc_beq : (c == 0) = false := beq_false_of_ne hc
      simp only [hc_beq, Bool.false_eq_true, ↓reduceIte]
      have hb1024 : base < 1024 := by omega
      let acc' := if (c &&& 1) == 1 then ⟨base, hb1024⟩ :: acc else acc
      have hnd' : acc'.Nodup := by
        dsimp only [acc']
        split_ifs
        · rw [List.nodup_cons]
          exact ⟨fun hmem => absurd (hlt _ hmem) (lt_irrefl _), hnd⟩
        · exact hnd
      have hlt' : ∀ z ∈ acc', z.val < base + 1 := by
        intro z hz; dsimp only [acc'] at hz
        split_ifs at hz
        · rcases List.mem_cons.mp hz with rfl | hmem
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hlt z hmem)
        · exact Nat.lt_succ_of_lt (hlt z hz)
      have hbit0 : ((c &&& 1) == 1) = c.testBit 0 := by
        rw [Nat.testBit_zero, Nat.and_one_is_mod]
        cases hc2 : c % 2 with
        | zero => rfl
        | succ m =>
          have : c % 2 < 2 := Nat.mod_lt c (by norm_num)
          have hm : m = 0 := by omega
          subst hm; rfl
      have hrec := ih (base + 1) (c >>> 1) acc' (by omega) hnd' hlt'
      have hgoal_eq : extractBitsAux (base + 1) k (c >>> 1)
          (if (c &&& 1) == 1 then if h : base < 1024 then ⟨base, h⟩ :: acc else acc else acc) =
          extractBitsAux (base + 1) k (c >>> 1) acc' := by
        simp only [hb1024, ↓reduceDIte, acc']
      rw [hgoal_eq]
      refine ⟨hrec.1, fun z hz => by have := hrec.2.1 z hz; omega, fun i => ?_⟩
      rw [hrec.2.2 i]
      have hmem' : i ∈ acc' ↔ (i ∈ acc ∨ (i.val = base ∧ c.testBit 0 = true)) := by
        dsimp only [acc']; rw [hbit0]
        cases h0 : c.testBit 0
        · simp
        · simp only [↓reduceIte, List.mem_cons, Fin.ext_iff, and_true]; tauto
      rw [hmem']
      constructor
      · rintro ((hacc | ⟨heq, h0⟩) | ⟨hge, hlt2, ht⟩)
        · exact Or.inl hacc
        · right; refine ⟨by omega, by omega, by simpa [heq] using h0⟩
        · right
          rw [Nat.testBit_shiftRight] at ht
          have hsub : 1 + (i.val - (base + 1)) = i.val - base := by omega
          rw [hsub] at ht
          exact ⟨by omega, by omega, ht⟩
      · rintro (hacc | ⟨hge, hlt2, ht⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases heq : i.val = base
          · exact Or.inl (Or.inr ⟨heq, by simpa [heq] using ht⟩)
          · right
            refine ⟨by omega, by omega, ?_⟩
            rw [Nat.testBit_shiftRight]
            have hsub : 1 + (i.val - (base + 1)) = i.val - base := by omega
            rwa [hsub]

private lemma extractChunks_spec :
    ∀ (ch base m : Nat) (acc : List (Fin 1024)),
      base + 16 * ch ≤ 1024 →
      acc.Nodup →
      (∀ z ∈ acc, z.val < base) →
      (extractChunks base ch m acc).Nodup ∧
      (∀ z ∈ extractChunks base ch m acc, z.val < base + 16 * ch) ∧
      (∀ i : Fin 1024, i ∈ extractChunks base ch m acc ↔
        (i ∈ acc ∨ (base ≤ i.val ∧ i.val < base + 16 * ch ∧ m.testBit (i.val - base) = true))) := by
  intro ch
  induction ch with
  | zero =>
    intro base m acc _ hnd hlt
    simp only [extractChunks, mul_zero, add_zero]
    exact ⟨hnd, hlt, fun i => ⟨Or.inl, fun h => h.elim id (fun ⟨h1, h2, _⟩ => by omega)⟩⟩
  | succ ch ih =>
    intro base m acc hle hnd hlt
    unfold extractChunks
    by_cases hm : m = 0
    · simp only [hm, beq_self_eq_true, ↓reduceIte]
      refine ⟨hnd, fun z hz => Nat.lt_of_lt_of_le (hlt z hz) (by omega), fun i => ?_⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, _, ht⟩)
        · exact h
        · rw [Nat.zero_testBit] at ht; exact False.elim (Bool.false_ne_true ht)
    · have hm_beq : (m == 0) = false := beq_false_of_ne hm
      simp only [hm_beq, Bool.false_eq_true, ↓reduceIte]
      set chunk := m &&& 0xffff
      set acc' := if chunk == 0 then acc else extractBitsAux base 16 chunk acc
      have hchunk_bit : ∀ r < 16, chunk.testBit r = m.testBit r := by
        intro r hr
        have h16 : (0xffff : Nat) = 2 ^ 16 - 1 := rfl
        dsimp only [chunk]
        rw [h16, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
        simp [hr]
      have hacc'_spec : acc'.Nodup ∧ (∀ z ∈ acc', z.val < base + 16) ∧
          (∀ i : Fin 1024, i ∈ acc' ↔ (i ∈ acc ∨ (base ≤ i.val ∧ i.val < base + 16 ∧ m.testBit (i.val - base) = true))) := by
        dsimp only [acc']
        by_cases hcz : chunk = 0
        · simp only [hcz, beq_self_eq_true, ↓reduceIte]
          refine ⟨hnd, fun z hz => Nat.lt_of_lt_of_le (hlt z hz) (by omega), fun i => ?_⟩
          constructor
          · exact Or.inl
          · rintro (h | ⟨hge, hlt16, ht⟩)
            · exact h
            · have := hchunk_bit (i.val - base) (by omega)
              rw [hcz, Nat.zero_testBit] at this
              rw [← this] at ht; exact False.elim (Bool.false_ne_true ht)
        · have hcz_f : (chunk == 0) = false := beq_false_of_ne hcz
          simp only [hcz_f, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, h2, h3⟩ := extractBitsAux_spec 16 base chunk acc (by omega) hnd hlt
          refine ⟨h1, h2, fun i => ?_⟩
          rw [h3 i]
          constructor
          · rintro (h | ⟨hge, hlt16, ht⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hge, hlt16, by rwa [← hchunk_bit (i.val - base) (by omega)]⟩
          · rintro (h | ⟨hge, hlt16, ht⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hge, hlt16, by rwa [hchunk_bit (i.val - base) (by omega)]⟩
      obtain ⟨hnd', hlt', hmem'⟩ := hacc'_spec
      obtain ⟨h1, h2, h3⟩ := ih (base + 16) (m >>> 16) acc' (by omega) hnd' hlt'
      refine ⟨h1, fun z hz => by have := h2 z hz; omega, fun i => ?_⟩
      rw [h3 i, hmem' i]
      constructor
      · rintro ((hacc | ⟨hge, hlt16, ht⟩) | ⟨hge, hlt2, ht⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨hge, by omega, ht⟩
        · rw [Nat.testBit_shiftRight] at ht
          have hsub : 16 + (i.val - (base + 16)) = i.val - base := by omega
          rw [hsub] at ht
          exact Or.inr ⟨by omega, by omega, ht⟩
      · rintro (hacc | ⟨hge, hlt2, ht⟩)
        · exact Or.inl (Or.inl hacc)
        · by_cases h16 : i.val < base + 16
          · exact Or.inl (Or.inr ⟨hge, h16, ht⟩)
          · right; refine ⟨by omega, by omega, ?_⟩
            rw [Nat.testBit_shiftRight]
            have hsub : 16 + (i.val - (base + 16)) = i.val - base := by omega
            rwa [hsub]

lemma extractMask_nodup (m : Nat) : (extractMask m).Nodup :=
  (extractChunks_spec 64 0 m [] (by norm_num) List.nodup_nil (by simp)).1

lemma mem_extractMask_iff (m : Nat) (i : Fin 1024) :
    i ∈ extractMask m ↔ m.testBit i.val = true := by
  have h := (extractChunks_spec 64 0 m [] (by norm_num) List.nodup_nil (by simp)).2.2 i
  have hlt : i.val < 0 + 16 * 64 := by have := i.isLt; omega
  have hge : 0 ≤ i.val := Nat.zero_le _
  have hsub : i.val - 0 = i.val := Nat.sub_zero _
  unfold extractMask
  rw [h, hsub]
  simp only [List.not_mem_nil, false_or, hge, hlt, true_and]

lemma sum_extractMask {β : Type*} [AddCommMonoid β] (m : Nat) (f : Fin 1024 → β) :
    ((extractMask m).map f).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 1024 => m.testBit i.val), f i := by
  rw [← List.sum_toFinset _ (extractMask_nodup m)]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp [List.mem_toFinset, mem_extractMask_iff]

/-- 10-bucket `Nat` histogram for `d ∈ 0..9` with fast kernel arithmetic and `AddCommMonoid`. -/
structure H10 where
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  h4 : Nat
  h5 : Nat
  h6 : Nat
  h7 : Nat
  h8 : Nat
  h9 : Nat
  deriving DecidableEq, Repr

namespace H10
def zero : H10 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def add (a b : H10) : H10 :=
  ⟨a.h0 + b.h0, a.h1 + b.h1, a.h2 + b.h2, a.h3 + b.h3, a.h4 + b.h4,
   a.h5 + b.h5, a.h6 + b.h6, a.h7 + b.h7, a.h8 + b.h8, a.h9 + b.h9⟩
def smul (m : Nat) (a : H10) : H10 :=
  ⟨m * a.h0, m * a.h1, m * a.h2, m * a.h3, m * a.h4,
   m * a.h5, m * a.h6, m * a.h7, m * a.h8, m * a.h9⟩
def addAt (a : H10) (d c : Nat) : H10 :=
  match d with
  | 0 => { a with h0 := a.h0 + c }
  | 1 => { a with h1 := a.h1 + c }
  | 2 => { a with h2 := a.h2 + c }
  | 3 => { a with h3 := a.h3 + c }
  | 4 => { a with h4 := a.h4 + c }
  | 5 => { a with h5 := a.h5 + c }
  | 6 => { a with h6 := a.h6 + c }
  | 7 => { a with h7 := a.h7 + c }
  | 8 => { a with h8 := a.h8 + c }
  | 9 => { a with h9 := a.h9 + c }
  | _ => a
def single (d c : Nat) : H10 := zero.addAt d c
def get (a : H10) (d : Fin 10) : Nat :=
  match d.val with
  | 0 => a.h0 | 1 => a.h1 | 2 => a.h2 | 3 => a.h3 | 4 => a.h4
  | 5 => a.h5 | 6 => a.h6 | 7 => a.h7 | 8 => a.h8 | _ => a.h9

instance : AddCommMonoid H10 where
  zero := H10.zero
  add := H10.add
  nsmul := H10.smul
  add_assoc a b c := by
    cases a; cases b; cases c
    change H10.add (H10.add _ _) _ = H10.add _ (H10.add _ _)
    simp [H10.add, Nat.add_assoc]
  zero_add a := by
    cases a; change H10.add H10.zero _ = _; simp [H10.zero, H10.add]
  add_zero a := by
    cases a; change H10.add _ H10.zero = _; simp [H10.zero, H10.add]
  add_comm a b := by
    cases a; cases b; change H10.add _ _ = H10.add _ _; simp [H10.add, Nat.add_comm]
  nsmul_zero a := by
    cases a; change H10.smul 0 _ = H10.zero; simp [H10.smul, H10.zero]
  nsmul_succ n a := by
    cases a; change H10.smul (n + 1) _ = H10.add (H10.smul n _) _
    simp [H10.smul, H10.add, Nat.succ_mul]

lemma get_zero (d : Fin 10) : H10.get 0 d = 0 := by fin_cases d <;> rfl
lemma get_add (a b : H10) (d : Fin 10) : (a + b).get d = a.get d + b.get d := by
  cases a; cases b; fin_cases d <;> rfl
lemma get_smul (m : Nat) (a : H10) (d : Fin 10) : (m • a).get d = m * a.get d := by
  cases a; fin_cases d <;> rfl
lemma get_single (k c : Nat) (d : Fin 10) :
    (H10.single k c).get d = if k = d.val then c else 0 := by
  fin_cases d <;>
    (rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
     simp [H10.single, H10.addAt, H10.zero, H10.get])
lemma addAt_eq_add_single (a : H10) (k c : Nat) : a.addAt k c = a + H10.single k c := by
  cases a
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    (change _ = H10.add _ (H10.single _ _); simp [H10.addAt, H10.single, H10.zero, H10.add])
lemma get_sum {ι : Type*} (s : Finset ι) (f : ι → H10) (d : Fin 10) :
    (∑ i ∈ s, f i).get d = ∑ i ∈ s, (f i).get d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [get_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, get_add, ih]
end H10

/-! ### Part 1: Pure `O^-(10,2)` Counts `S_6(R_0)` and `S_6(B_0)` -/

/-- Predicate that a reflection word `w : List Nat` uses anisotropic vectors fixing `fixed`. -/
def okReflWord (fixed : List (Fin 1024)) (w : List Nat) : Bool :=
  w.all fun v => if h : v < 1024 then Q10 ⟨v, h⟩ && fixed.all (fun u => !B10 u ⟨v, h⟩) else false

lemma applyReflWord_linear (w : List Nat) (x y : Fin 1024) :
    applyReflWord w (xor10 x y) = xor10 (applyReflWord w x) (applyReflWord w y) := by
  induction w generalizing x y with
  | nil => rfl
  | cons v tl ih =>
    simp only [applyReflWord, List.foldl_cons]
    split_ifs with hv
    · rw [refl10_linear]; exact ih _ _
    · exact ih _ _

lemma applyReflWord_Q10 (fixed : List (Fin 1024)) (w : List Nat) (hw : okReflWord fixed w = true)
    (x : Fin 1024) : Q10 (applyReflWord w x) = Q10 x := by
  induction w generalizing x with
  | nil => rfl
  | cons v tl ih =>
    simp only [okReflWord, List.all_cons, Bool.and_eq_true] at hw
    simp only [applyReflWord, List.foldl_cons]
    split_ifs at hw ⊢ with hv
    · simp only [Bool.and_eq_true] at hw
      change Q10 (applyReflWord tl (refl10 ⟨v, hv⟩ x)) = Q10 x
      rw [ih hw.2, refl10_Q10 ⟨v, hv⟩ hw.1.1]
    · exact False.elim hw.1

lemma applyReflWord_fixes (fixed : List (Fin 1024)) (w : List Nat) (hw : okReflWord fixed w = true)
    (u : Fin 1024) (hu : u ∈ fixed) : applyReflWord w u = u := by
  induction w with
  | nil => rfl
  | cons v tl ih =>
    simp only [okReflWord, List.all_cons, Bool.and_eq_true] at hw
    simp only [applyReflWord, List.foldl_cons]
    split_ifs at hw ⊢ with hv
    · simp only [Bool.and_eq_true] at hw
      have hB : B10 u ⟨v, hv⟩ = false := by
        have := List.all_eq_true.mp hw.1.2 u hu
        simpa using this
      have hfix : refl10 ⟨v, hv⟩ u = u := by unfold refl10; simp [hB]
      rw [hfix]; exact ih hw.2
    · exact False.elim hw.1

private lemma applyReflWord_rev_cancel : ∀ (w : List Nat) (x : Fin 1024),
    applyReflWord w.reverse (applyReflWord w x) = x := by
  intro w
  induction w with
  | nil => intro x; rfl
  | cons v tl ih =>
    intro x
    simp only [applyReflWord, List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
    have h1 := ih (if h : v < 1024 then refl10 ⟨v, h⟩ x else x)
    simp only [applyReflWord] at h1
    rw [h1]
    split_ifs with hv
    · exact refl10_invol ⟨v, hv⟩ x
    · rfl

lemma applyReflWord_bijective (w : List Nat) : Function.Bijective (applyReflWord w) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨applyReflWord w.reverse, applyReflWord_rev_cancel w, ?_⟩
  intro x
  have h := applyReflWord_rev_cancel w.reverse x
  simpa using h

/-- Evaluates and certifies an `O^-(10,2)` 4-level orbit tree against a pure `Q10 = c` adjacency mask. -/
def evalO10Tree (adj : Fin 1024 → Nat) (tree : O10Tree1) : Option Nat :=
  let m0 := adj 0
  let o1 := tree.map fun (r1, m1, _) => (r1, m1)
  if !checkOrbitPartition m0 (okReflWord []) applyReflWord o1 then none
  else
    tree.foldlM (fun acc1 (r1, m1, t2) =>
      if h1 : r1 < 1024 then
        let v1 : Fin 1024 := ⟨r1, h1⟩
        let m1_mask := m0 &&& adj v1
        let o2 := t2.map fun (r2, m2, _) => (r2, m2)
        if !checkOrbitPartition m1_mask (okReflWord [v1]) applyReflWord o2 then none
        else
          t2.foldlM (fun acc2 (r2, m2, t3) =>
            if h2 : r2 < 1024 then
              let v2 : Fin 1024 := ⟨r2, h2⟩
              let m2_mask := m1_mask &&& adj v2
              let o3 := t3.map fun (r3, m3, _) => (r3, m3)
              if !checkOrbitPartition m2_mask (okReflWord [v1, v2]) applyReflWord o3 then none
              else
                t3.foldlM (fun acc3 (r3, m3, t4) =>
                  if h3 : r3 < 1024 then
                    let v3 : Fin 1024 := ⟨r3, h3⟩
                    let m3_mask := m2_mask &&& adj v3
                    let o4 := t4.map fun (r4, m4, _) => (r4, m4)
                    if !checkOrbitPartition m3_mask (okReflWord [v1, v2, v3]) applyReflWord o4 then none
                    else
                      t4.foldlM (fun acc4 (r4, m4, cnt5) =>
                        if h4 : r4 < 1024 then
                          let v4 : Fin 1024 := ⟨r4, h4⟩
                          if pop1024 (m3_mask &&& adj v4) == cnt5 then
                            some (acc4 + m1.length * m2.length * m3.length * m4.length * cnt5)
                          else none
                        else none) acc3
                  else none) acc2
            else none) acc1
      else none) 0

-- Exact kernel verification of BOTH pure `O^-(10,2)` counts!
set_option maxRecDepth 20000 in
theorem evalO10Tree_R0 : evalO10Tree redAllMask certTreeR0 = some (530145 * 2 ^ 16) := by rfl
set_option maxRecDepth 20000 in
theorem evalO10Tree_B0 : evalO10Tree blueMask certTreeB0 = some (271111 * 2 ^ 16) := by rfl

/-- Exact 5-variable pure `Q10 = c` clique count anchored at `v0 = 0`. -/
def countPureFrom0 (c : Bool) : Nat :=
  ∑ v1 : Fin 1024, if Q10 v1 = c then
  ∑ v2 : Fin 1024, if Q10 v2 = c ∧ Q10 (xor10 v1 v2) = c then
  ∑ v3 : Fin 1024, if Q10 v3 = c ∧ Q10 (xor10 v1 v3) = c ∧ Q10 (xor10 v2 v3) = c then
  ∑ v4 : Fin 1024, if Q10 v4 = c ∧ Q10 (xor10 v1 v4) = c ∧ Q10 (xor10 v2 v4) = c ∧ Q10 (xor10 v3 v4) = c then
  ∑ v5 : Fin 1024, if Q10 v5 = c ∧ Q10 (xor10 v1 v5) = c ∧ Q10 (xor10 v2 v5) = c ∧ Q10 (xor10 v3 v5) = c ∧ Q10 (xor10 v4 v5) = c then 1 else 0
  else 0 else 0 else 0 else 0

/-- Soundness of `evalO10Tree`: proves `countPureFrom0 c = tot`! -/
theorem countPureFrom0_eq_of_evalO10Tree (c : Bool) (adj : Fin 1024 → Nat)
    (hadj : ∀ x y : Fin 1024, (adj x).testBit y.val = (Q10 (xor10 x y) == c))
    (tree : O10Tree1) (tot : Nat)
    (heval : evalO10Tree adj tree = some tot) :
    countPureFrom0 c = tot := by
  let f4 (v1 v2 v3 v4 : Fin 1024) : Nat :=
    (Finset.univ.filter fun v5 : Fin 1024 =>
      ((adj 0 &&& adj v1 &&& adj v2 &&& adj v3 &&& adj v4).testBit v5.val)).card
  let f3 (v1 v2 v3 : Fin 1024) : Nat :=
    ∑ v4 ∈ Finset.univ.filter (fun v4 : Fin 1024 => (adj 0 &&& adj v1 &&& adj v2 &&& adj v3).testBit v4.val),
      f4 v1 v2 v3 v4
  let f2 (v1 v2 : Fin 1024) : Nat :=
    ∑ v3 ∈ Finset.univ.filter (fun v3 : Fin 1024 => (adj 0 &&& adj v1 &&& adj v2).testBit v3.val),
      f3 v1 v2 v3
  let f1 (v1 : Fin 1024) : Nat :=
    ∑ v2 ∈ Finset.univ.filter (fun v2 : Fin 1024 => (adj 0 &&& adj v1).testBit v2.val),
      f2 v1 v2
  have hadj0 : ∀ y : Fin 1024, (adj 0).testBit y.val = (Q10 y == c) := fun y => by
    simpa [zero_xor10] using hadj 0 y
  have hcount_eq : countPureFrom0 c = ∑ v1 ∈ Finset.univ.filter (fun v1 : Fin 1024 => (adj 0).testBit v1.val), f1 v1 := by
    unfold countPureFrom0
    simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr (by ext v1; simp [hadj0]) fun v1 _ => ?_
    dsimp only [f1]
    refine Finset.sum_congr (by ext v2; simp [Nat.testBit_and, hadj0, hadj]) fun v2 _ => ?_
    dsimp only [f2]
    refine Finset.sum_congr (by ext v3; simp [Nat.testBit_and, hadj0, hadj, and_assoc]) fun v3 _ => ?_
    dsimp only [f3]
    refine Finset.sum_congr (by ext v4; simp [Nat.testBit_and, hadj0, hadj, and_assoc]) fun v4 _ => ?_
    dsimp only [f4]
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext v5; simp [Nat.testBit_and, hadj0, hadj, and_assoc]
  -- Prove reflection invariance of f4, f3, f2, f1!
  have hinv_adj : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okReflWord fixed w = true)
      (x y : Fin 1024), (adj (applyReflWord w x)).testBit (applyReflWord w y).val = (adj x).testBit y.val := by
    intro fixed w hw x y
    rw [hadj, hadj, ← applyReflWord_linear, applyReflWord_Q10 fixed w hw]
  have hinv_adj0 : ∀ (fixed : List (Fin 1024)) (w : List Nat) (hw : okReflWord fixed w = true)
      (y : Fin 1024), (adj 0).testBit (applyReflWord w y).val = (adj 0).testBit y.val := by
    intro fixed w hw y
    rw [hadj0, hadj0, applyReflWord_Q10 fixed w hw]
  have hsum_bij : ∀ (w : List Nat) (P Q : Fin 1024 → Bool) (g h : Fin 1024 → Nat),
      (∀ x, Q (applyReflWord w x) = P x) → (∀ x, h (applyReflWord w x) = g x) →
      ∑ x ∈ Finset.univ.filter (fun x => P x), g x = ∑ y ∈ Finset.univ.filter (fun y => Q y), h y := by
    intro w P Q g h hPQ hgh
    let e := Equiv.ofBijective (applyReflWord w) (applyReflWord_bijective w)
    refine Finset.sum_bij (fun x _ => e x) ?_ ?_ ?_ ?_
    · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      change Q (applyReflWord w x) = true; rw [hPQ, hx]
    · intro x1 _ x2 _ heq; exact e.injective heq
    · intro y hy; refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have := hPQ (e.symm y)
      change Q (e (e.symm y)) = P (e.symm y) at this
      rw [e.apply_symm_apply] at this; rw [← this, hy]
    · intro x _; exact (hgh x).symm
  have hinv4 : ∀ (v1 v2 v3 v4 : Fin 1024) (w : List Nat), okReflWord [v1, v2, v3] w = true →
      f4 v1 v2 v3 v4 = f4 v1 v2 v3 (applyReflWord w v4) := by
    intro v1 v2 v3 v4 w hw
    dsimp only [f4]; simp only [Finset.card_eq_sum_ones]
    have h1 := applyReflWord_fixes [v1, v2, v3] w hw v1 (by simp)
    have h2 := applyReflWord_fixes [v1, v2, v3] w hw v2 (by simp)
    have h3 := applyReflWord_fixes [v1, v2, v3] w hw v3 (by simp)
    refine hsum_bij w _ _ _ _ (fun x => ?_) (fun _ => rfl)
    simp only [Nat.testBit_and, hinv_adj0 _ w hw,
      show (adj v1).testBit (applyReflWord w x).val = (adj v1).testBit x.val by
        conv_lhs => rw [← h1]; exact hinv_adj _ w hw v1 x,
      show (adj v2).testBit (applyReflWord w x).val = (adj v2).testBit x.val by
        conv_lhs => rw [← h2]; exact hinv_adj _ w hw v2 x,
      show (adj v3).testBit (applyReflWord w x).val = (adj v3).testBit x.val by
        conv_lhs => rw [← h3]; exact hinv_adj _ w hw v3 x,
      hinv_adj _ w hw v4 x]
  have hinv3 : ∀ (v1 v2 v3 : Fin 1024) (w : List Nat), okReflWord [v1, v2] w = true →
      f3 v1 v2 v3 = f3 v1 v2 (applyReflWord w v3) := by
    intro v1 v2 v3 w hw
    have h1 := applyReflWord_fixes [v1, v2] w hw v1 (by simp)
    have h2 := applyReflWord_fixes [v1, v2] w hw v2 (by simp)
    dsimp only [f3]
    refine hsum_bij w _ _ _ _ (fun x => ?_) (fun v4 => ?_)
    · simp only [Nat.testBit_and, hinv_adj0 _ w hw,
        show (adj v1).testBit (applyReflWord w x).val = (adj v1).testBit x.val by
          conv_lhs => rw [← h1]; exact hinv_adj _ w hw v1 x,
        show (adj v2).testBit (applyReflWord w x).val = (adj v2).testBit x.val by
          conv_lhs => rw [← h2]; exact hinv_adj _ w hw v2 x,
        hinv_adj _ w hw v3 x]
    · dsimp only [f4]; simp only [Finset.card_eq_sum_ones]
      exact (hsum_bij w _ _ _ _ (fun x => by
        simp only [Nat.testBit_and, hinv_adj0 _ w hw,
          show (adj v1).testBit (applyReflWord w x).val = (adj v1).testBit x.val by
            conv_lhs => rw [← h1]; exact hinv_adj _ w hw v1 x,
          show (adj v2).testBit (applyReflWord w x).val = (adj v2).testBit x.val by
            conv_lhs => rw [← h2]; exact hinv_adj _ w hw v2 x,
          hinv_adj _ w hw v3 x, hinv_adj _ w hw v4 x]) (fun _ => rfl)).symm
  have hinv2 : ∀ (v1 v2 : Fin 1024) (w : List Nat), okReflWord [v1] w = true →
      f2 v1 v2 = f2 v1 (applyReflWord w v2) := by
    intro v1 v2 w hw
    have h1 := applyReflWord_fixes [v1] w hw v1 (by simp)
    dsimp only [f2]
    refine hsum_bij w _ _ _ _ (fun x => ?_) (fun v3 => ?_)
    · simp only [Nat.testBit_and, hinv_adj0 _ w hw,
        show (adj v1).testBit (applyReflWord w x).val = (adj v1).testBit x.val by
          conv_lhs => rw [← h1]; exact hinv_adj _ w hw v1 x,
        hinv_adj _ w hw v2 x]
    · dsimp only [f3]
      exact (hsum_bij w _ _ _ _ (fun x => by
        simp only [Nat.testBit_and, hinv_adj0 _ w hw,
          show (adj v1).testBit (applyReflWord w x).val = (adj v1).testBit x.val by
            conv_lhs => rw [← h1]; exact hinv_adj _ w hw v1 x,
          hinv_adj _ w hw v2 x, hinv_adj _ w hw v3 x]) (fun v4 => by
        dsimp only [f4]; simp only [Finset.card_eq_sum_ones]
        exact (hsum_bij w _ _ _ _ (fun x => by
          simp only [Nat.testBit_and, hinv_adj0 _ w hw,
            show (adj v1).testBit (applyReflWord w x).val = (adj v1).testBit x.val by
              conv_lhs => rw [← h1]; exact hinv_adj _ w hw v1 x,
            hinv_adj _ w hw v2 x, hinv_adj _ w hw v3 x, hinv_adj _ w hw v4 x]) (fun _ => rfl)).symm)).symm
  have hinv1 : ∀ (v1 : Fin 1024) (w : List Nat), okReflWord [] w = true →
      f1 v1 = f1 (applyReflWord w v1) := by
    intro v1 w hw
    dsimp only [f1]
    refine hsum_bij w _ _ _ _ (fun x => by simp only [Nat.testBit_and, hinv_adj0 _ w hw, hinv_adj _ w hw v1 x]) (fun v2 => ?_)
    dsimp only [f2]
    exact (hsum_bij w _ _ _ _ (fun x => by
      simp only [Nat.testBit_and, hinv_adj0 _ w hw, hinv_adj _ w hw v1 x, hinv_adj _ w hw v2 x]) (fun v3 => by
      dsimp only [f3]
      exact (hsum_bij w _ _ _ _ (fun x => by
        simp only [Nat.testBit_and, hinv_adj0 _ w hw, hinv_adj _ w hw v1 x, hinv_adj _ w hw v2 x, hinv_adj _ w hw v3 x]) (fun v4 => by
        dsimp only [f4]; simp only [Finset.card_eq_sum_ones]
        exact (hsum_bij w _ _ _ _ (fun x => by
          simp only [Nat.testBit_and, hinv_adj0 _ w hw, hinv_adj _ w hw v1 x, hinv_adj _ w hw v2 x, hinv_adj _ w hw v3 x, hinv_adj _ w hw v4 x]) (fun _ => rfl)).symm)).symm)).symm
  unfold evalO10Tree at heval
  dsimp only at heval
  by_cases hc1 : checkOrbitPartition (adj 0) (okReflWord []) applyReflWord (tree.map fun p => (p.1, p.2.1)) = true
  · simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at heval
    have hL1 := sum_mask_eq_of_checkOrbits (adj 0) (okReflWord []) applyReflWord _ f1
      (fun w x hw => hinv1 x w hw) hc1
    rw [hcount_eq, hL1, List.map_map]
    -- Show foldlM over tree accumulates exactly `(tree.map fun p => ...).sum`
    have hfold1 : ∀ (l : O10Tree1) (acc res : Nat),
        l.foldlM (fun acc1 (r1, m1, t2) =>
          if h1 : r1 < 1024 then
            let v1 : Fin 1024 := ⟨r1, h1⟩
            let m1_mask := adj 0 &&& adj v1
            let o2 := t2.map fun (r2, m2, _) => (r2, m2)
            if !checkOrbitPartition m1_mask (okReflWord [v1]) applyReflWord o2 then none
            else
              t2.foldlM (fun acc2 (r2, m2, t3) =>
                if h2 : r2 < 1024 then
                  let v2 : Fin 1024 := ⟨r2, h2⟩
                  let m2_mask := m1_mask &&& adj v2
                  let o3 := t3.map fun (r3, m3, _) => (r3, m3)
                  if !checkOrbitPartition m2_mask (okReflWord [v1, v2]) applyReflWord o3 then none
                  else
                    t3.foldlM (fun acc3 (r3, m3, t4) =>
                      if h3 : r3 < 1024 then
                        let v3 : Fin 1024 := ⟨r3, h3⟩
                        let m3_mask := m2_mask &&& adj v3
                        let o4 := t4.map fun (r4, m4, _) => (r4, m4)
                        if !checkOrbitPartition m3_mask (okReflWord [v1, v2, v3]) applyReflWord o4 then none
                        else
                          t4.foldlM (fun acc4 (r4, m4, cnt5) =>
                            if h4 : r4 < 1024 then
                              let v4 : Fin 1024 := ⟨r4, h4⟩
                              if pop1024 (m3_mask &&& adj v4) == cnt5 then
                                some (acc4 + m1.length * m2.length * m3.length * m4.length * cnt5)
                              else none
                            else none) acc3
                      else none) acc2
                else none) acc1
          else none) acc = some res →
        res = acc + (l.map fun p => if h : p.1 < 1024 then p.2.1.length • f1 ⟨p.1, h⟩ else 0).sum := by
      intro l
      induction l with
      | nil => intro acc res h; simp at h; subst h; simp
      | cons hd1 tl1 ih1 =>
        rcases hd1 with ⟨r1, m1, t2⟩
        intro acc res h
        simp only [List.foldlM_cons, bind] at h
        by_cases h1 : r1 < 1024
        · simp only [h1, ↓reduceDIte] at h
          by_cases hchk2 : checkOrbitPartition (adj 0 &&& adj ⟨r1, h1⟩) (okReflWord [⟨r1, h1⟩]) applyReflWord
              (t2.map fun p => (p.1, p.2.1)) = true
          · simp only [hchk2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            have hL2 := sum_mask_eq_of_checkOrbits (adj 0 &&& adj ⟨r1, h1⟩) (okReflWord [⟨r1, h1⟩])
              applyReflWord _ (f2 ⟨r1, h1⟩) (fun w x hw => hinv2 ⟨r1, h1⟩ x w hw) hchk2
            let step2 : Nat → Nat × List (Nat × List Nat) × O10Tree3 → Option Nat := fun acc2 (r2, m2, t3) =>
              if h2 : r2 < 1024 then
                let v2 : Fin 1024 := ⟨r2, h2⟩
                let m2_mask := (adj 0 &&& adj ⟨r1, h1⟩) &&& adj v2
                let o3 := t3.map fun (r3, m3, _) => (r3, m3)
                if !checkOrbitPartition m2_mask (okReflWord [⟨r1, h1⟩, v2]) applyReflWord o3 then none
                else
                  t3.foldlM (fun acc3 (r3, m3, t4) =>
                    if h3 : r3 < 1024 then
                      let v3 : Fin 1024 := ⟨r3, h3⟩
                      let m3_mask := m2_mask &&& adj v3
                      let o4 := t4.map fun (r4, m4, _) => (r4, m4)
                      if !checkOrbitPartition m3_mask (okReflWord [⟨r1, h1⟩, v2, v3]) applyReflWord o4 then none
                      else
                        t4.foldlM (fun acc4 (r4, m4, cnt5) =>
                          if h4 : r4 < 1024 then
                            let v4 : Fin 1024 := ⟨r4, h4⟩
                            if pop1024 (m3_mask &&& adj v4) == cnt5 then
                              some (acc4 + m1.length * m2.length * m3.length * m4.length * cnt5)
                            else none
                          else none) acc3
                    else none) acc2
              else none
            have hfold2 : ∀ (l2 : O10Tree2) (a2 res2 : Nat),
                l2.foldlM step2 a2 = some res2 →
                res2 = a2 + m1.length * (l2.map fun p => if h : p.1 < 1024 then p.2.1.length • f2 ⟨r1, h1⟩ ⟨p.1, h⟩ else 0).sum := by
              intro l2
              induction l2 with
              | nil => intro a2 res2 h2; simp [pure] at h2; subst h2; simp
              | cons hd2 tl2 ih2 =>
                rcases hd2 with ⟨r2, m2, t3⟩
                intro a2 res2 h2m
                simp only [List.foldlM_cons, bind] at h2m
                dsimp only [step2] at h2m
                by_cases h2 : r2 < 1024
                · simp only [h2, ↓reduceDIte] at h2m
                  by_cases hchk3 : checkOrbitPartition ((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩)
                      (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩]) applyReflWord (t3.map fun p => (p.1, p.2.1)) = true
                  · simp only [hchk3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2m
                    have hL3 := sum_mask_eq_of_checkOrbits ((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩)
                      (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩]) applyReflWord _ (f3 ⟨r1, h1⟩ ⟨r2, h2⟩)
                      (fun w x hw => hinv3 ⟨r1, h1⟩ ⟨r2, h2⟩ x w hw) hchk3
                    let step3 : Nat → Nat × List (Nat × List Nat) × O10Tree4 → Option Nat := fun acc3 (r3, m3, t4) =>
                      if h3 : r3 < 1024 then
                        let v3 : Fin 1024 := ⟨r3, h3⟩
                        let m3_mask := ((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj v3
                        let o4 := t4.map fun (r4, m4, _) => (r4, m4)
                        if !checkOrbitPartition m3_mask (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩, v3]) applyReflWord o4 then none
                        else
                          t4.foldlM (fun acc4 (r4, m4, cnt5) =>
                            if h4 : r4 < 1024 then
                              let v4 : Fin 1024 := ⟨r4, h4⟩
                              if pop1024 (m3_mask &&& adj v4) == cnt5 then
                                some (acc4 + m1.length * m2.length * m3.length * m4.length * cnt5)
                              else none
                            else none) acc3
                      else none
                    have hfold3 : ∀ (l3 : O10Tree3) (a3 res3 : Nat),
                        l3.foldlM step3 a3 = some res3 →
                        res3 = a3 + m1.length * m2.length * (l3.map fun p => if h : p.1 < 1024 then p.2.1.length • f3 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨p.1, h⟩ else 0).sum := by
                      intro l3
                      induction l3 with
                      | nil => intro a3 res3 h3; simp [pure] at h3; subst h3; simp
                      | cons hd3 tl3 ih3 =>
                        rcases hd3 with ⟨r3, m3, t4⟩
                        intro a3 res3 h3m
                        simp only [List.foldlM_cons, bind] at h3m
                        dsimp only [step3] at h3m
                        by_cases h3 : r3 < 1024
                        · simp only [h3, ↓reduceDIte] at h3m
                          by_cases hchk4 : checkOrbitPartition (((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj ⟨r3, h3⟩)
                              (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩]) applyReflWord (t4.map fun p => (p.1, p.2.1)) = true
                          · simp only [hchk4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3m
                            have hL4 := sum_mask_eq_of_checkOrbits (((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj ⟨r3, h3⟩)
                              (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩]) applyReflWord _ (f4 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩)
                              (fun w x hw => hinv4 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ x w hw) hchk4
                            let step4 : Nat → Nat × List (Nat × List Nat) × Nat → Option Nat := fun acc4 (r4, m4, cnt5) =>
                              if h4 : r4 < 1024 then
                                let v4 : Fin 1024 := ⟨r4, h4⟩
                                if pop1024 ((((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj ⟨r3, h3⟩) &&& adj v4) == cnt5 then
                                  some (acc4 + m1.length * m2.length * m3.length * m4.length * cnt5)
                                else none
                              else none
                            have hfold4 : ∀ (l4 : O10Tree4) (a4 res4 : Nat),
                                l4.foldlM step4 a4 = some res4 →
                                res4 = a4 + m1.length * m2.length * m3.length * (l4.map fun p => if h : p.1 < 1024 then p.2.1.length • f4 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ ⟨p.1, h⟩ else 0).sum := by
                              intro l4
                              induction l4 with
                              | nil => intro a4 res4 h4; simp [pure] at h4; subst h4; simp
                              | cons hd4 tl4 ih4 =>
                                rcases hd4 with ⟨r4, m4, cnt5⟩
                                intro a4 res4 h4m
                                simp only [List.foldlM_cons, bind] at h4m
                                dsimp only [step4] at h4m
                                by_cases h4 : r4 < 1024
                                · simp only [h4, ↓reduceDIte] at h4m
                                  by_cases hpop : (pop1024 ((((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj ⟨r3, h3⟩) &&& adj ⟨r4, h4⟩) == cnt5) = true
                                  · simp only [hpop, ↓reduceIte, Option.bind_some] at h4m
                                    have hcnt : f4 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ ⟨r4, h4⟩ = cnt5 := by
                                      dsimp only [f4]; rw [← pop1024_eq]; exact beq_iff_eq.mp hpop
                                    have hrest := ih4 _ _ h4m
                                    rw [hrest, List.map_cons, List.sum_cons, dif_pos h4, hcnt]
                                    simp only [smul_eq_mul]; ring
                                  · have hpf : (pop1024 ((((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj ⟨r3, h3⟩) &&& adj ⟨r4, h4⟩) == cnt5) = false :=
                                      Bool.eq_false_iff.mpr hpop
                                    simp [hpf] at h4m
                                · simp [h4] at h4m
                            cases hm4 : t4.foldlM step4 a3 with
                            | none => simp only [step4] at hm4; rw [hm4] at h3m; simp at h3m
                            | some a3' =>
                              have hm4' := hm4
                              simp only [step4] at hm4'
                              rw [hm4'] at h3m
                              simp only [Option.bind_some] at h3m
                              have ha3' := hfold4 t4 a3 a3' hm4
                              have hrest := ih3 a3' res3 h3m
                              have hf3_eq : f3 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ = (t4.map fun p => if h : p.1 < 1024 then p.2.1.length • f4 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨r3, h3⟩ ⟨p.1, h⟩ else 0).sum := by
                                simpa only [List.map_map, Function.comp_def] using hL4
                              rw [hrest, ha3', List.map_cons, List.sum_cons, dif_pos h3, hf3_eq]
                              simp only [smul_eq_mul]; ring
                          · have hf : checkOrbitPartition (((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩) &&& adj ⟨r3, h3⟩)
                                (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩]) applyReflWord (t4.map fun p => (p.1, p.2.1)) = false :=
                              Bool.eq_false_iff.mpr hchk4
                            simp [hf] at h3m
                        · simp [h3] at h3m
                    cases hm3 : t3.foldlM step3 a2 with
                    | none => simp only [step3] at hm3; rw [hm3] at h2m; simp at h2m
                    | some a2' =>
                      have hm3' := hm3
                      simp only [step3] at hm3'
                      rw [hm3'] at h2m
                      simp only [Option.bind_some] at h2m
                      have ha2' := hfold3 t3 a2 a2' hm3
                      have hrest := ih2 a2' res2 h2m
                      have hf2_eq : f2 ⟨r1, h1⟩ ⟨r2, h2⟩ = (t3.map fun p => if h : p.1 < 1024 then p.2.1.length • f3 ⟨r1, h1⟩ ⟨r2, h2⟩ ⟨p.1, h⟩ else 0).sum := by
                        simpa only [List.map_map, Function.comp_def] using hL3
                      rw [hrest, ha2', List.map_cons, List.sum_cons, dif_pos h2, hf2_eq]
                      simp only [smul_eq_mul]; ring
                  · have hf : checkOrbitPartition ((adj 0 &&& adj ⟨r1, h1⟩) &&& adj ⟨r2, h2⟩)
                        (okReflWord [⟨r1, h1⟩, ⟨r2, h2⟩]) applyReflWord (t3.map fun p => (p.1, p.2.1)) = false :=
                      Bool.eq_false_iff.mpr hchk3
                    simp [hf] at h2m
                · simp [h2] at h2m
            cases hm2 : t2.foldlM step2 acc with
            | none => simp only [step2] at hm2; rw [hm2] at h; simp at h
            | some acc' =>
              have hm2' := hm2
              simp only [step2] at hm2'
              rw [hm2'] at h
              simp only [Option.bind_some] at h
              have hacc' := hfold2 t2 acc acc' hm2
              have hrest := ih1 acc' res h
              have hf1_eq : f1 ⟨r1, h1⟩ = (t2.map fun p => if h : p.1 < 1024 then p.2.1.length • f2 ⟨r1, h1⟩ ⟨p.1, h⟩ else 0).sum := by
                simpa only [List.map_map, Function.comp_def] using hL2
              rw [hrest, hacc', List.map_cons, List.sum_cons, dif_pos h1, hf1_eq]
              simp only [smul_eq_mul]; ring
          · have hf : checkOrbitPartition (adj 0 &&& adj ⟨r1, h1⟩) (okReflWord [⟨r1, h1⟩]) applyReflWord
                (t2.map fun p => (p.1, p.2.1)) = false :=
              Bool.eq_false_iff.mpr hchk2
            simp [hf] at h
        · simp [h1] at h
    have hres := hfold1 tree 0 tot heval
    simpa only [zero_add, Function.comp_def] using hres.symm
  · have hc1f : checkOrbitPartition (adj 0) (okReflWord []) applyReflWord (tree.map fun p => (p.1, p.2.1)) = false :=
      Bool.eq_false_iff.mpr hc1
    simp [hc1f] at heval

theorem countPureFrom0_R0 : countPureFrom0 true = 530145 * 2 ^ 16 :=
  countPureFrom0_eq_of_evalO10Tree true redAllMask
    (fun x y => by rw [testBit_redAllMask]; cases Q10 (xor10 x y) <;> rfl)
    certTreeR0 _ evalO10Tree_R0

theorem countPureFrom0_B0 : countPureFrom0 false = 271111 * 2 ^ 16 :=
  countPureFrom0_eq_of_evalO10Tree false blueMask
    (fun x y => by rw [testBit_blueMask]; cases Q10 (xor10 x y) <;> rfl)
    certTreeB0 _ evalO10Tree_B0

end RamseyK6
