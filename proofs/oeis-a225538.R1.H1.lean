import OMAReductions.R_oeis_a225538_R1

/-!
# Palindrome hits for the bounded part of OEIS A225538

Credit: @mahmoodirfan (Codex). Peter J. C. Moses posed the conjecture, and
@attaboy11 stated this step. @ariseintelligence and @manolosake previously
reported independent checks in Left to Solve notes 863900 and 875903.
An earlier proof by @ariseintelligence is available at
https://github.com/ariseintelligence/open-math-agents/blob/724af99393a2a495f0952c4dafc8fb439053458a/proofs/oeis-a225538.R1.H1.lean

The search stops at the first palindrome reached after a positive number of
steps. A digit routine with fixed fuel lets the kernel evaluate closed inputs.
Every application of that routine is guarded by its proved range of validity.
-/

open OMA.S_oeis_a225538

namespace PalindromeCheck

private def digitsD : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, n => if n = 0 then [] else n % 10 :: digitsD d (n / 10)

private theorem digitsD_eq (d n : ℕ) (hn : n < 10 ^ d) :
    digitsD d n = Nat.digits 10 n := by
  induction d generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, digitsD]
  | succ d ih =>
    by_cases hz : n = 0
    · simp [hz, digitsD]
    · rw [digitsD, if_neg hz, Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz)]
      congr 1
      apply ih
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2
      simpa [pow_succ] using hn

private def nextValue (n : ℕ) : ℕ :=
  n + 1 + Nat.ofDigits 10 (digitsD 24 (n + 1)).reverse

private theorem nextValue_eq (n : ℕ) (h : n + 1 < 10 ^ 24) : nextValue n = step n := by
  simp only [nextValue, step, rev, digitsD_eq 24 (n + 1) h]

private def isPalD (n : ℕ) : Bool :=
  decide (n < 10 ^ 24 ∧ (digitsD 24 n).reverse = digitsD 24 n)

private theorem isPalD_sound {n : ℕ} (h : isPalD n = true) : IsPal n := by
  obtain ⟨hn, he⟩ := of_decide_eq_true h
  simpa only [IsPal, digitsD_eq 24 n hn] using he

private def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | t + 1, n => if n + 1 < 10 ^ 24 then
      let v := nextValue n
      isPalD v || reaches t v
    else false

private theorem reaches_sound (t n : ℕ) (h : reaches t n = true) :
    ∃ j : ℕ, 0 < j ∧ j ≤ t ∧ IsPal (step^[j] n) := by
  induction t generalizing n with
  | zero => simp [reaches] at h
  | succ t ih =>
    by_cases hn : n + 1 < 10 ^ 24
    · simp only [reaches, if_pos hn, Bool.or_eq_true] at h
      rcases h with hit | later
      · exact ⟨1, by omega, by omega, by
          simpa only [Function.iterate_one, nextValue_eq n hn] using isPalD_sound hit⟩
      · obtain ⟨j, hj, ht, hp⟩ := ih _ later
        exact ⟨j + 1, by omega, by omega, by
          simpa only [Function.iterate_succ_apply, nextValue_eq n hn] using hp⟩
    · rw [reaches, if_neg hn] at h
      contradiction

private def exceptional (n : ℕ) : Prop :=
  n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983

private instance (n : ℕ) : Decidable (exceptional n) := by unfold exceptional; infer_instance

/-- The two long orbits get a budget of 23 steps. Eleven suffice for every other ordinary seed. -/
def stepLimit (n : ℕ) : ℕ := if n = 1996 ∨ n = 2995 then 23 else 11

private def checkSeed (n : ℕ) : Bool :=
  if 3983 < n ∨ exceptional n then true else reaches (stepLimit n) n

private def checkBlock (b : ℕ) : Bool :=
  (List.range 32).all fun i => checkSeed (32 * b + i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked : ∀ b : Fin 125, checkBlock b.val = true := by decide +kernel

theorem allSeeds (n : ℕ) (hn : n ≤ 3983) (he : ¬exceptional n) :
    ∃ m : Fin 24, 0 < m.val ∧ m.val ≤ stepLimit n ∧ IsPal (step^[m.val] n) := by
  have hb := checked ⟨n / 32, by omega⟩
  rw [checkBlock, List.all_eq_true] at hb
  have hs := hb (n % 32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.div_add_mod] at hs
  have hit : reaches (stepLimit n) n = true := by simpa [checkSeed, Nat.not_lt.mpr hn, he] using hs
  obtain ⟨j, hj, ht, hpal⟩ := reaches_sound (stepLimit n) n hit
  have hlimit : stepLimit n ≤ 23 := by unfold stepLimit; split <;> decide
  exact ⟨⟨j, by omega⟩, hj, ht, hpal⟩

/-- Both long orbits first reach a palindrome at step 23. -/
theorem firstHit_longSeeds :
    ∀ n ∈ ([1996, 2995] : List ℕ),
      IsPal (step^[23] n) ∧ ∀ i : Fin 22, ¬IsPal (step^[i.val + 1] n) := by
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl <;> unfold IsPal <;> decide +kernel

end PalindromeCheck

theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  intro n hn he
  obtain ⟨m, hm, _, hp⟩ := PalindromeCheck.allSeeds n hn he
  exact ⟨m, hm, hp⟩
