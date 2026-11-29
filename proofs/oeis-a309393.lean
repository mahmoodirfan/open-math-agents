import OMAStatements.S_oeis_a309393

/-!
# OEIS A309393

The proof reduces the count at each positive output to two adjacent decimal blocks.
Each block is described by its prefix digit sum and a three-digit suffix. The finite
bounds use kernel-checked computation on groups of equivalent outputs.

Credit: @mahmoodirfan
-/

namespace OMA.R_oeis_a309393_R1

open OMA.S_oeis_a309393

/-- Check the nine proposed record heights and the outputs below the first full block. -/
def H1 : Prop :=
  let positions : Finset ℕ :=
    {1, 30, 66, 204, 819, 70032, 3000000000096, 20000000000000046, 8900000000000000000000127}
  (∀ k ∈ positions, preimages k = (positions.filter (· ≤ k)).card) ∧
    (∀ k : ℕ, 0 < k → k < 1000 → preimages k ≤ (positions.filter (· ≤ k)).card)

/-- Group an output by its three-digit suffix and the digit sum and trailing zeros of its prefix. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 ≤ k → k ≤ 8900000000000000000000127 →
    ∃ s z r : ℕ, 0 < s ∧ s ≤ 198 ∧ z ≤ 21 ∧ r < 1000 ∧
      let q := (((s - 1) % 9 + 2) * 10 ^ ((s - 1) / 9) - 1) * 10 ^ z
      1000 * q + r ≤ k ∧
        preimages k =
          ((Finset.range 1000).filter (fun t => t + transformed (s + digitSum t) = r)).card +
          ((Finset.range 1000).filter (fun t =>
            t + transformed (s + 9 * z - 1 + digitSum t) = 1000 + r)).card

/-- Bound each feasible class at its least positive-prefix output. -/
def H3 : Prop :=
  ∀ s z r : ℕ, 0 < s → s ≤ 198 → z ≤ 21 → r < 1000 →
    let q := (((s - 1) % 9 + 2) * 10 ^ ((s - 1) / 9) - 1) * 10 ^ z
    let k := 1000 * q + r
    let positions : Finset ℕ :=
      {1, 30, 66, 204, 819, 70032, 3000000000096, 20000000000000046, 8900000000000000000000127}
    k ≤ 8900000000000000000000127 →
      ((Finset.range 1000).filter (fun t => t + transformed (s + digitSum t) = r)).card +
      ((Finset.range 1000).filter (fun t =>
        t + transformed (s + 9 * z - 1 + digitSum t) = 1000 + r)).card ≤
        (positions.filter (· ≤ k)).card

lemma record_iff_mem (positions : Finset ℕ) (cap : ℕ)
    (one_mem : 1 ∈ positions) (pos : ∀ k ∈ positions, 0 < k)
    (exactCount : ∀ k ∈ positions, preimages k = (positions.filter (· ≤ k)).card)
    (bound : ∀ k : ℕ, 0 < k → k ≤ cap → preimages k ≤ (positions.filter (· ≤ k)).card)
    {k : ℕ} (hk : k ≤ cap) : IsRecord k ↔ k ∈ positions := by
  constructor
  · intro hrecord
    by_contra hmissing
    have nonempty : (positions.filter (· ≤ k)).Nonempty :=
      ⟨1, Finset.mem_filter.mpr ⟨one_mem, hrecord.1⟩⟩
    let m := (positions.filter (· ≤ k)).max' nonempty
    have hm : m ∈ positions ∧ m ≤ k :=
      Finset.mem_filter.mp (Finset.max'_mem _ nonempty)
    have hmk : m < k := lt_of_le_of_ne hm.2 (fun h => hmissing (h ▸ hm.1))
    have same : positions.filter (· ≤ k) = positions.filter (· ≤ m) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro hx
        exact ⟨hx.1, Finset.le_max' _ _ (Finset.mem_filter.mpr hx)⟩
      · intro hx
        exact ⟨hx.1, hx.2.trans hm.2⟩
    have hless := hrecord.2 m (pos m hm.1) hmk
    have hbound := bound k hrecord.1 hk
    rw [same, ← exactCount m hm.1] at hbound
    omega
  · intro hmem
    refine ⟨pos k hmem, ?_⟩
    intro m hm hmk
    have sub : positions.filter (· ≤ m) ⊂ positions.filter (· ≤ k) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨hxmem, hxle⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxmem, hxle.trans hmk.le⟩
      · intro heq
        have hlarge : k ∈ positions.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hmem, le_rfl⟩
        have hsmall : k ∈ positions.filter (· ≤ m) := heq.symm ▸ hlarge
        exact Nat.not_le_of_gt hmk (Finset.mem_filter.mp hsmall).2
    rw [exactCount k hmem]
    exact (bound m hm (hmk.le.trans hk)).trans_lt (Finset.card_lt_card sub)

lemma nth_eq_of_records (positions : Finset ℕ) {k : ℕ}
    (hrecs : ∀ m ≤ k, IsRecord m ↔ m ∈ positions) (hk : k ∈ positions) :
    Nat.nth IsRecord ((positions.filter (· < k)).card) = k := by
  classical
  have same : (Finset.range k).filter IsRecord = positions.filter (· < k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hm, hr⟩
      exact ⟨(hrecs m hm.le).mp hr, hm⟩
    · rintro ⟨hm, hlt⟩
      exact ⟨hlt, (hrecs m hlt.le).mpr hm⟩
  have hn := Nat.nth_count ((hrecs k le_rfl).mpr hk)
  rw [Nat.count_eq_card_filter_range, same] at hn
  exact hn

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a309393.main := by
  intro h1 h2 h3
  let positions : Finset ℕ :=
    {1, 30, 66, 204, 819, 70032, 3000000000096, 20000000000000046, 8900000000000000000000127}
  have h1' : (∀ k ∈ positions, preimages k = (positions.filter (· ≤ k)).card) ∧
      (∀ k : ℕ, 0 < k → k < 1000 → preimages k ≤ (positions.filter (· ≤ k)).card) := h1
  have bound (k : ℕ) (hk : 0 < k) (hcap : k ≤ 8900000000000000000000127) :
      preimages k ≤ (positions.filter (· ≤ k)).card := by
    by_cases hsmall : k < 1000
    · exact h1'.2 k hk hsmall
    · obtain ⟨s, z, r, hs, hsmax, hz, hr, hmin, hcount⟩ := h2 k (by omega) hcap
      rw [hcount]
      apply (h3 s z r hs hsmax hz hr (hmin.trans hcap)).trans
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxmem, hxle⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxmem, hxle.trans hmin⟩
  have hpos : ∀ k ∈ positions, 0 < k := by decide
  have hrec (k : ℕ) (hk : k ≤ 8900000000000000000000127) : IsRecord k ↔ k ∈ positions :=
    record_iff_mem positions _ (by decide) hpos h1'.1 bound hk
  constructor
  · have h8 := nth_eq_of_records positions (k := 20000000000000046)
      (fun m hm => hrec m (hm.trans (by decide))) (by decide)
    have idx : (positions.filter (· < 20000000000000046)).card = 7 := by decide
    rwa [idx] at h8
  · have h9 := nth_eq_of_records positions (k := 8900000000000000000000127)
      hrec (by decide)
    have idx : (positions.filter (· < 8900000000000000000000127)).card = 8 := by decide
    rwa [idx] at h9

end OMA.R_oeis_a309393_R1

namespace A309393Proof

open OMA.S_oeis_a309393

lemma digitSum_add_digit (q r : ℕ) (hr : r < 10) :
    digitSum (10 * q + r) = digitSum q + r := by
  by_cases hn : 10 * q + r = 0
  · have hzero : q = 0 ∧ r = 0 := by omega
    obtain ⟨rfl, rfl⟩ := hzero
    rfl
  · unfold digitSum
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < (10 : ℕ)) hn, List.sum_cons]
    have hmod : (10 * q + r) % 10 = r := by omega
    have hdiv : (10 * q + r) / 10 = q := by omega
    rw [hmod, hdiv, Nat.add_comm]

lemma digitSum_divmod (n : ℕ) : digitSum n = digitSum (n / 10) + n % 10 := by
  calc
    digitSum n = digitSum (10 * (n / 10) + n % 10) := by congr 1; omega
    _ = _ := digitSum_add_digit _ _ (by omega)

lemma digitSum_le (n : ℕ) : digitSum n ≤ n := Nat.digit_sum_le 10 n

lemma digitSum_two_thirds {n : ℕ} (hn : 10 ≤ n) : 3 * digitSum n ≤ 2 * n := by
  rw [digitSum_divmod]
  have hs := digitSum_le (n / 10)
  omega

lemma digitSum_lt {n : ℕ} (hn : 10 ≤ n) : digitSum n < n := by
  have hs := digitSum_two_thirds hn
  omega

def chain (n : ℕ) : ℕ :=
  if _h : n < 10 then n else n + chain (digitSum n)
termination_by n
decreasing_by exact digitSum_lt (by omega)

lemma chain_small {n : ℕ} (hn : n < 10) : chain n = n := by
  rw [chain]
  simp [hn]

lemma chain_large {n : ℕ} (hn : 10 ≤ n) : chain n = n + chain (digitSum n) := by
  conv_lhs => rw [chain]
  simp [show ¬ n < 10 by omega]

lemma le_chain (n : ℕ) : n ≤ chain n := by
  by_cases h : n < 10
  · rw [chain_small h]
  · rw [chain_large (by omega)]
    omega

lemma chain_le (n : ℕ) : chain n ≤ 3 * n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 10
    · rw [chain_small h]
      omega
    · rw [chain_large (by omega)]
      have hrec := ih (digitSum n) (digitSum_lt (by omega))
      have hs := digitSum_two_thirds (n := n) (by omega)
      omega

lemma chain_first_stop (n : ℕ) :
    ∃ j, (digitSum^[j]) n < 10 ∧ (∀ i < j, 10 ≤ (digitSum^[i]) n) ∧
      chain n = (Finset.range (j + 1)).sum (fun i => (digitSum^[i]) n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 10
    · refine ⟨0, ?_, ?_, ?_⟩
      · simpa using hn
      · intro i hi
        omega
      · rw [chain_small hn]
        simp
    · obtain ⟨j, hj, hfirst, hchain⟩ := ih (digitSum n) (digitSum_lt (by omega))
      refine ⟨j + 1, ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply]
        exact hj
      · intro i hi
        cases i with
        | zero => simpa using (show 10 ≤ n by omega)
        | succ i =>
          rw [Function.iterate_succ_apply]
          exact hfirst i (by omega)
      · rw [chain_large (by omega), Finset.sum_range_succ']
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
        rw [← hchain, Nat.add_comm]

lemma transformed_eq_chain (n : ℕ) : transformed n = chain n := by
  obtain ⟨j, hj, hfirst, hchain⟩ := chain_first_stop n
  let stops : Set ℕ := {i | (digitSum^[i]) n < 10}
  have hj' : j ∈ stops := hj
  have hmin : sInf stops = j := by
    apply le_antisymm (Nat.sInf_le hj')
    have hm : sInf stops ∈ stops := Nat.sInf_mem ⟨j, hj'⟩
    by_contra! h
    have hh := hfirst (sInf stops) h
    change (digitSum^[sInf stops]) n < 10 at hm
    omega
  unfold transformed
  change (Finset.range (sInf stops + 1)).sum (fun i => (digitSum^[i]) n) = chain n
  rw [hmin, hchain]

lemma digitSum_block (d q r : ℕ) (hr : r < 10 ^ d) :
    digitSum (10 ^ d * q + r) = digitSum q + digitSum r := by
  induction d generalizing r with
  | zero =>
    have hr' : r = 0 := by simpa using hr
    subst r
    simp [digitSum]
  | succ d ih =>
    have hrd : r / 10 < 10 ^ d := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (10 : ℕ))).2
      simpa [pow_succ] using hr
    have hd : 10 ^ (d + 1) * q = 10 * (10 ^ d * q) := by rw [pow_succ]; ring
    have he : 10 ^ (d + 1) * q + r = 10 * (10 ^ d * q + r / 10) + r % 10 := by
      rw [hd]
      omega
    rw [he, digitSum_add_digit _ _ (by omega), ih _ hrd, digitSum_divmod r, Nat.add_assoc]

lemma digitSum_bounded {d n : ℕ} (hn : n < 10 ^ d) :
    digitSum n ≤ 9 * d ∧ (digitSum n = 9 * d → n + 1 = 10 ^ d) := by
  induction d generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    subst n
    simp [digitSum]
  | succ d ih =>
    have hnd : n / 10 < 10 ^ d := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (10 : ℕ))).2
      simpa [pow_succ] using hn
    obtain ⟨hle, heq⟩ := ih hnd
    rw [digitSum_divmod n]
    constructor
    · omega
    · intro h
      have hquot : digitSum (n / 10) = 9 * d := by omega
      have hpow := heq hquot
      rw [pow_succ]
      omega

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

lemma prefix_shape (q : ℕ) (hq : 0 < q) :
    ∃ u z : ℕ, 0 < u ∧ u % 10 ≠ 0 ∧ q = 10 ^ z * u ∧
      digitSum q = digitSum u ∧ digitSum (q - 1) = digitSum u + 9 * z - 1 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    by_cases hz : q % 10 = 0
    · have hp : 0 < q / 10 := by omega
      obtain ⟨u, z, hu, huunits, hmul, hsum, hprev⟩ := ih (q / 10) (by omega) hp
      refine ⟨u, z + 1, hu, huunits, ?_, ?_, ?_⟩
      · calc
          q = 10 * (q / 10) := by omega
          _ = 10 ^ (z + 1) * u := by rw [hmul, pow_succ]; ring
      · rw [digitSum_divmod q, hz, Nat.add_zero, hsum]
      · have hqprev : q - 1 = 10 * (q / 10 - 1) + 9 := by omega
        rw [hqprev, digitSum_add_digit _ _ (by decide), hprev]
        have hsu : 0 < digitSum u := by rw [digitSum_divmod u]; omega
        omega
    · refine ⟨q, 0, hq, hz, by simp, rfl, ?_⟩
      have hqprev : q - 1 = 10 * (q / 10) + (q % 10 - 1) := by omega
      rw [hqprev, digitSum_add_digit _ _ (by omega), digitSum_divmod q]
      omega

lemma least_with_sum_le (n : ℕ) (hn : 0 < digitSum n) :
    (((digitSum n - 1) % 9 + 2) * 10 ^ ((digitSum n - 1) / 9) - 1) ≤ n := by
  let d := (digitSum n - 1) / 9
  let a := (digitSum n - 1) % 9 + 1
  let B : ℕ := 10 ^ d
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : digitSum n = 9 * d + a := by dsimp [d, a]; omega
  have hnSplit : n = B * (n / B) + n % B := by
    have h := Nat.mod_add_div n B
    omega
  have hrem : n % B < 10 ^ d := Nat.mod_lt _ hB
  have hsum : digitSum n = digitSum (n / B) + digitSum (n % B) := by
    calc
      digitSum n = digitSum (B * (n / B) + n % B) := congrArg _ hnSplit
      _ = _ := digitSum_block d _ _ hrem
  obtain ⟨hremle, hremeq⟩ := digitSum_bounded hrem
  have hbound := digitSum_le (n / B)
  have haquot : a ≤ n / B := by omega
  change (a + 1) * B - 1 ≤ n
  rcases eq_or_lt_of_le haquot with heq | hlt
  · have hmax : digitSum (n % B) = 9 * d := by omega
    have hlast : n % B + 1 = B := hremeq hmax
    have hprod : (a + 1) * B = B * (n / B) + B := by rw [← heq]; ring
    omega
  · have hprod := Nat.mul_le_mul_left B (show a + 1 ≤ n / B by omega)
    rw [Nat.mul_comm B (a + 1)] at hprod
    omega

lemma offset_bound {n : ℕ} (hn : n ≤ 8900000000000000000000127) :
    chain (digitSum n) < 1000 := by
  have hd : n < 10 ^ 25 := by norm_num; omega
  have hsum := (digitSum_bounded hd).1
  have hchain := chain_le (digitSum n)
  omega

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

lemma transformed_block_add (p t : ℕ) (ht : t < 1000) (hx : 10 ≤ 1000 * p + t) :
    transformed (1000 * p + t) = 1000 * p + (t + transformed (digitSum p + digitSum t)) := by
  have hs : digitSum (1000 * p + t) = digitSum p + digitSum t := digitSum_block 3 p t ht
  rw [transformed_eq_chain, chain_large hx, hs, ← transformed_eq_chain, Nat.add_assoc]

lemma group_count (q r : ℕ) (hq : 0 < q) (hr : r < 1000)
    (hcap : 1000 * q + r ≤ 8900000000000000000000127) :
    preimages (1000 * q + r) =
      ((Finset.range 1000).filter (fun t =>
        t + transformed (digitSum q + digitSum t) = r)).card +
      ((Finset.range 1000).filter (fun t =>
        t + transformed (digitSum (q - 1) + digitSum t) = 1000 + r)).card := by
  classical
  let current := (Finset.range 1000).filter (fun t =>
    t + transformed (digitSum q + digitSum t) = r)
  let previous := (Finset.range 1000).filter (fun t =>
    t + transformed (digitSum (q - 1) + digitSum t) = 1000 + r)
  let shift (p : ℕ) : ℕ ↪ ℕ := ⟨fun t => 1000 * p + t, by
    intro a b hab
    dsimp at hab
    omega⟩
  have split : (current.map (shift q)) ∪ (previous.map (shift (q - 1))) =
      (Finset.Icc 1 (1000 * q + r)).filter (fun x => transformed x = 1000 * q + r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_map,
      current, previous, Finset.mem_range]
    constructor
    · rintro (⟨t, ⟨ht, hval⟩, rfl⟩ | ⟨t, ⟨ht, hval⟩, rfl⟩)
      · change (1 ≤ 1000 * q + t ∧ 1000 * q + t ≤ 1000 * q + r) ∧
          transformed (1000 * q + t) = 1000 * q + r
        have hlarge : 10 ≤ 1000 * q + t := by omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [transformed_block_add _ _ ht hlarge, hval]
      · change (1 ≤ 1000 * (q - 1) + t ∧ 1000 * (q - 1) + t ≤ 1000 * q + r) ∧
          transformed (1000 * (q - 1) + t) = 1000 * q + r
        have hlarge : 10 ≤ 1000 * (q - 1) + t := by
          by_contra! hsmall
          have hp : q - 1 = 0 := by omega
          have hzero : digitSum 0 = 0 := rfl
          rw [hp, hzero, Nat.zero_add, transformed_eq_chain] at hval
          have hchain := chain_le (digitSum t)
          have hds := digitSum_le t
          omega
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [transformed_block_add _ _ ht hlarge, hval]
        omega
    · rintro ⟨⟨hxpos, hxle⟩, hval⟩
      have hlarge : 10 ≤ x := by
        by_contra! hsmall
        have hj := hval
        rw [transformed_eq_chain, chain_small hsmall] at hj
        omega
      have hEq := hval
      rw [transformed_eq_chain, chain_large hlarge] at hEq
      have hOffset := offset_bound (hxle.trans hcap)
      have hq' : x / 1000 = q ∨ x / 1000 = q - 1 := by omega
      let t := x % 1000
      have ht : t < 1000 := by dsimp [t]; omega
      have hx (p : ℕ) (hp : x / 1000 = p) : 1000 * p + t = x := by dsimp [t]; omega
      rcases hq' with h | h
      · refine Or.inl ⟨t, ⟨ht, ?_⟩, hx q h⟩
        rw [← hx q h, transformed_block_add _ _ ht (hx q h ▸ hlarge)] at hval
        omega
      · refine Or.inr ⟨t, ⟨ht, ?_⟩, hx (q - 1) h⟩
        rw [← hx (q - 1) h, transformed_block_add _ _ ht (hx (q - 1) h ▸ hlarge)] at hval
        omega
  have dis : Disjoint (current.map (shift q)) (previous.map (shift (q - 1))) := by
    apply Finset.disjoint_left.mpr
    intro x hc hp
    obtain ⟨a, ha, heqa⟩ := Finset.mem_map.mp hc
    obtain ⟨b, hb, heqb⟩ := Finset.mem_map.mp hp
    have hb' : b < 1000 := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    change 1000 * q + a = x at heqa
    change 1000 * (q - 1) + b = x at heqb
    omega
  change ((Finset.Icc 1 (1000 * q + r)).filter
    (fun x => transformed x = 1000 * q + r)).card = current.card + previous.card
  rw [← split, Finset.card_union_of_disjoint dis, Finset.card_map, Finset.card_map]

lemma prefix_grouping : OMA.R_oeis_a309393_R1.H2 := by
  intro k hk hcap
  let q := k / 1000
  let r := k % 1000
  have heq : k = 1000 * q + r := by dsimp [q, r]; omega
  have hq : 0 < q := by dsimp [q]; omega
  have hr : r < 1000 := by dsimp [r]; omega
  have hqsize : q < 10 ^ 22 := by norm_num [q]; omega
  obtain ⟨u, z, hu, huunit, hprod, hqs, hprev⟩ := prefix_shape q hq
  let s := digitSum u
  have hs : 0 < s := by dsimp [s]; rw [digitSum_divmod u]; omega
  have hsmax : s ≤ 198 := by
    have hb := (digitSum_bounded hqsize).1
    rw [hqs] at hb
    exact hb
  have hz : z ≤ 21 := by
    by_contra! hz
    have hp := Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show 22 ≤ z by omega)
    have hmul := Nat.mul_le_mul_left (10 ^ z) (show 1 ≤ u by omega)
    rw [Nat.mul_one, ← hprod] at hmul
    exact (not_le_of_gt hqsize) (hp.trans hmul)
  refine ⟨s, z, r, hs, hsmax, hz, hr, ?_, ?_⟩
  · have hu' := least_with_sum_le u hs
    have hmin := Nat.mul_le_mul_right (10 ^ z) hu'
    rw [Nat.mul_comm u (10 ^ z), ← hprod] at hmin
    have h := Nat.mul_le_mul_left 1000 hmin
    dsimp only [s]
    omega
  · calc
      preimages k = preimages (1000 * q + r) := congrArg _ heq
      _ = _ := by rw [group_count q r hq hr (heq ▸ hcap), hqs, hprev]

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

def sumTwo (n : ℕ) : ℕ := n / 10 + n % 10

def sumThree (n : ℕ) : ℕ := sumTwo (n / 10) + n % 10

lemma sumTwo_eq {n : ℕ} (hn : n < 100) : sumTwo n = digitSum n := by
  unfold sumTwo
  rw [digitSum_divmod n, digitSum_divmod (n / 10)]
  have hz : n / 10 / 10 = 0 := by omega
  have hc : n / 10 % 10 = n / 10 := by omega
  rw [hz, hc]
  have hzero : digitSum 0 = 0 := rfl
  rw [hzero, Nat.zero_add]

lemma sumThree_eq {n : ℕ} (hn : n < 1000) : sumThree n = digitSum n := by
  rw [sumThree, sumTwo_eq (by omega), ← digitSum_divmod]

def quickTail (n : ℕ) : ℕ :=
  if n < 10 then n else
    let a := sumThree n
    if a < 10 then n + a else
      let b := sumTwo a
      if b < 10 then n + a + b else n + a + b + sumTwo b

lemma quickTail_eq {n : ℕ} (hn : n < 1000) : quickTail n = chain n := by
  by_cases hsmall : n < 10
  · simp only [quickTail, if_pos hsmall, chain_small hsmall]
  rw [quickTail, if_neg hsmall, sumThree_eq hn, chain_large (by omega)]
  have ha : digitSum n ≤ 27 := (digitSum_bounded (d := 3) hn).1
  by_cases haSmall : digitSum n < 10
  · simp only [if_pos haSmall, chain_small haSmall]
  rw [if_neg haSmall, chain_large (by omega : 10 ≤ digitSum n), sumTwo_eq (by omega)]
  have hb : digitSum (digitSum n) ≤ 18 := (digitSum_bounded (d := 2) (by omega)).1
  by_cases hbSmall : digitSum (digitSum n) < 10
  · simp only [if_pos hbSmall, chain_small hbSmall, Nat.add_assoc]
  rw [if_neg hbSmall, chain_large (by omega : 10 ≤ digitSum (digitSum n)),
    sumTwo_eq (by omega)]
  have hc : digitSum (digitSum (digitSum n)) < 10 := by
    rw [← sumTwo_eq (by omega)]
    unfold sumTwo
    omega
  rw [chain_small hc]
  omega

end A309393Proof

namespace A309393Proof

def bucketsBounded (limit : ℕ → ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, start, xs => decide (xs.length ≤ limit start)
  | d + 1, start, xs =>
    if xs.length ≤ limit start then true else
      let mid := start + 2 ^ d
      bucketsBounded limit d start (xs.filter (fun t => decide (t < mid))) &&
        bucketsBounded limit d mid (xs.filter (fun t => decide (mid ≤ t)))

lemma bucketsBounded_sound (limit : ℕ → ℕ) (hmono : Monotone limit)
    (d start : ℕ) (xs : List ℕ) (r : ℕ) (hlo : start ≤ r) (hhi : r < start + 2 ^ d)
    (hcheck : bucketsBounded limit d start xs = true) : xs.count r ≤ limit r := by
  induction d generalizing start xs with
  | zero =>
    have hb : xs.length ≤ limit start := of_decide_eq_true hcheck
    exact (List.count_le_length.trans hb).trans (hmono hlo)
  | succ d ih =>
    by_cases hb : xs.length ≤ limit start
    · exact (List.count_le_length.trans hb).trans (hmono hlo)
    let mid := start + 2 ^ d
    have hcheck' : bucketsBounded limit d start (xs.filter (fun t => decide (t < mid))) = true ∧
        bucketsBounded limit d mid (xs.filter (fun t => decide (mid ≤ t))) = true := by
      simpa [bucketsBounded, hb, mid] using hcheck
    by_cases hm : r < mid
    · have hcount : (xs.filter (fun t => decide (t < mid))).count r = xs.count r :=
        List.count_filter (by simpa using hm)
      rw [← hcount]
      exact ih _ _ hlo hm hcheck'.1
    · have hml : mid ≤ r := by omega
      have hmh : r < mid + 2 ^ d := by rw [pow_succ] at hhi; dsimp [mid]; omega
      have hcount : (xs.filter (fun t => decide (mid ≤ t))).count r = xs.count r :=
        List.count_filter (by simpa using hml)
      rw [← hcount]
      exact ih _ _ hml hmh hcheck'.2

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

def records : List ℕ :=
  [1, 30, 66, 204, 819, 70032, 3000000000096, 20000000000000046, 8900000000000000000000127]

def positions : Finset ℕ := records.toFinset

def recordLimit (k : ℕ) : ℕ := (records.filter (fun t => decide (t ≤ k))).length

lemma recordLimit_eq (k : ℕ) : recordLimit k = (positions.filter (· ≤ k)).card := by
  have h : (records.filter (fun t => decide (t ≤ k))).toFinset = positions.filter (· ≤ k) := by
    ext t
    simp [positions]
  have hnd : records.Nodup := by decide
  rw [← h, List.toFinset_card_of_nodup (hnd.filter _), recordLimit]

def rowOutputs (s : ℕ) : List ℕ :=
  (List.range 1000).map (fun t => t + quickTail (s + sumThree t))

lemma row_count (s r : ℕ) (hs : s ≤ 400) :
    (rowOutputs s).count r = ((Finset.range 1000).filter (fun t =>
      t + transformed (s + digitSum t) = r)).card := by
  rw [rowOutputs, List.count_eq_countP, List.countP_map, ← Nat.count_eq_card_filter_range]
  change List.countP _ (List.range 1000) = List.countP _ (List.range 1000)
  apply List.countP_congr
  intro t ht
  have ht' : t < 1000 := List.mem_range.mp ht
  have hd := (digitSum_bounded (d := 3) ht').1
  simp only [Function.comp_apply, sumThree_eq ht', quickTail_eq (by omega : s + digitSum t < 1000),
    ← transformed_eq_chain, beq_iff_eq, decide_eq_true_eq]

def blockStart (s z : ℕ) : ℕ :=
  1000 * ((((s - 1) % 9 + 2) * 10 ^ ((s - 1) / 9) - 1) * 10 ^ z)

def classLimit (start r : ℕ) : ℕ :=
  if start + r ≤ 8900000000000000000000127 then recordLimit (start + r) else 2000

lemma recordLimit_mono : Monotone recordLimit := by
  intro a b hab
  rw [recordLimit_eq, recordLimit_eq]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hmem, hle.trans hab⟩

lemma classLimit_mono (start : ℕ) : Monotone (classLimit start) := by
  intro a b hab
  unfold classLimit
  split_ifs with ha hb hb
  · exact recordLimit_mono (Nat.add_le_add_left hab _)
  · have hn : (records.filter (fun t => decide (t ≤ start + a))).length ≤ records.length :=
      List.length_filter_le _ _
    have hl : records.length = 9 := rfl
    unfold recordLimit
    omega
  · omega
  · rfl

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

def nearCount (k : ℕ) : ℕ := Nat.count (fun i => i < k ∧ chain (k - i) = k) 1000

lemma preimages_eq_nearCount {k : ℕ} (hk : k ≤ 8900000000000000000000127) :
    preimages k = nearCount k := by
  rw [preimages, nearCount, Nat.count_eq_card_filter_range]
  refine Finset.card_bij' (fun x _ => k - x) (fun i _ => k - i) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨hxlo, hxhi⟩, hval⟩ := Finset.mem_filter.mp hx |>.imp Finset.mem_Icc.mp id
    rw [transformed_eq_chain] at hval
    have hi : k - x < 1000 := by
      by_cases hsmall : x < 10
      · rw [chain_small hsmall] at hval
        omega
      · rw [chain_large (by omega)] at hval
        have hoff := offset_bound (hxhi.trans hk)
        omega
    apply Finset.mem_filter.mpr
    have hoffset : k - x < k := by omega
    have hinverse : k - (k - x) = x := by omega
    refine ⟨Finset.mem_range.mpr hi, hoffset, ?_⟩
    rwa [hinverse]
  · intro i hi
    obtain ⟨_, hpos, hf⟩ := Finset.mem_filter.mp hi
    have hxpos : 1 ≤ k - i := by omega
    have hxle : k - i ≤ k := Nat.sub_le _ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxpos, hxle⟩,
      (transformed_eq_chain (k - i)).trans hf⟩
  · intro x hx
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    change k - (k - x) = x
    omega
  · intro i hi
    have hle := (Finset.mem_filter.mp hi).2.1
    change k - (k - i) = i
    omega

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma exact_counts (k : ℕ) (hk : k ∈ positions) :
    preimages k = (positions.filter (· ≤ k)).card := by
  simp only [positions, List.mem_toFinset, records, List.mem_cons, List.not_mem_nil,
    or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rw [preimages_eq_nearCount (by decide)] <;> decide +kernel

def smallOutputs : List ℕ :=
  ((List.range 1000).filter (fun t => decide (0 < t))).map quickTail

lemma smallOutputs_count (k : ℕ) (hk : k < 1000) :
    smallOutputs.count k = preimages k := by
  rw [smallOutputs, List.count_eq_countP, List.countP_map, List.countP_filter, preimages]
  have hcount : List.countP
      (fun t => ((quickTail t) == k) && decide (0 < t)) (List.range 1000) =
      Nat.count (fun t => 0 < t ∧ transformed t = k) 1000 := by
    change List.countP _ (List.range 1000) = List.countP _ (List.range 1000)
    apply List.countP_congr
    intro t ht
    have ht' : t < 1000 := List.mem_range.mp ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, quickTail_eq ht',
      Function.comp_apply, ← transformed_eq_chain, and_comm]
  dsimp [Function.comp_def]
  rw [hcount, Nat.count_eq_card_filter_range]
  apply congrArg (Finset.card : Finset ℕ → ℕ)
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨ht, hp, heq⟩
    have hn : t ≤ transformed t := by rw [transformed_eq_chain]; exact le_chain t
    exact ⟨⟨hp, heq ▸ hn⟩, heq⟩
  · rintro ⟨⟨hp, ht⟩, heq⟩
    exact ⟨ht.trans_lt hk, hp, heq⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
lemma small_checked : bucketsBounded recordLimit 11 0 smallOutputs = true := by decide +kernel

lemma checked_heights : OMA.R_oeis_a309393_R1.H1 := by
  refine ⟨exact_counts, ?_⟩
  intro k _ hk
  have h := bucketsBounded_sound recordLimit recordLimit_mono 11 0 smallOutputs k
    (Nat.zero_le _) (show k < 0 + 2 ^ 11 by norm_num; omega) small_checked
  rw [smallOutputs_count k hk, recordLimit_eq] at h
  exact h

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

-- The possible shifts are all below a three-digit block. Only the first
-- 256 outputs of a block and the final 256 inputs of its predecessor can overlap.
lemma quickTail_bounded (n : ℕ) (hn : n ≤ 225) : quickTail n ≤ 234 := by
  have checked : (List.range 226).all (fun t => decide (quickTail t ≤ 234)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked n (List.mem_range.mpr (by omega)))

def rowValue (s t : ℕ) : ℕ := t + quickTail (s + sumThree t)

lemma rowValue_bounded (s t : ℕ) (hs : s ≤ 198) (ht : t < 1000) : rowValue s t ≤ t + 234 := by
  have hsum := (digitSum_bounded (d := 3) ht).1
  rw [← sumThree_eq ht] at hsum
  exact Nat.add_le_add_left (quickTail_bounded _ (by omega)) _

def headOutputs (s : ℕ) : List ℕ :=
  ((List.range 256).map (rowValue s)).filter (fun y => decide (y < 256))

def tailOutputs (s : ℕ) : List ℕ :=
  ((((List.range 256).map (fun t => rowValue s (744 + t))).filter
    (fun y => decide (1000 ≤ y))).map (· - 1000))

lemma head_row_count (s r : ℕ) (hr : r < 256) :
    (headOutputs s).count r = (rowOutputs s).count r := by
  have split : List.range 1000 = List.range 256 ++ (List.range 744).map (256 + ·) := by decide +kernel
  have hfilter : (headOutputs s).count r = ((List.range 256).map (rowValue s)).count r :=
    List.count_filter (by simpa using hr)
  change (headOutputs s).count r = ((List.range 1000).map (rowValue s)).count r
  rw [hfilter, split, List.map_append, List.count_append]
  have hn : r ∉ (((List.range 744).map (256 + ·)).map (rowValue s)) := by
    simp only [List.mem_map, List.mem_range]
    rintro ⟨_, ⟨t, _, rfl⟩, heq⟩
    unfold rowValue at heq
    omega
  rw [List.count_eq_zero.mpr hn, Nat.add_zero]

lemma tail_row_count (s r : ℕ) (hs : s ≤ 198) :
    (tailOutputs s).count r = (rowOutputs s).count (1000 + r) := by
  have split : List.range 1000 = List.range 744 ++ (List.range 256).map (744 + ·) := by decide +kernel
  change (tailOutputs s).count r = ((List.range 1000).map (rowValue s)).count (1000 + r)
  rw [split, List.map_append, List.count_append, List.map_map]
  have hn : 1000 + r ∉ ((List.range 744).map (rowValue s)) := by
    simp only [List.mem_map, List.mem_range]
    rintro ⟨t, ht, hval⟩
    have h := rowValue_bounded s t hs (by omega)
    omega
  rw [List.count_eq_zero.mpr hn, Nat.zero_add, tailOutputs,
    List.count_eq_countP, List.countP_map, List.countP_filter, List.count_eq_countP]
  apply List.countP_congr
  intro t _
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  omega

lemma no_tail_at_large_suffix (s r : ℕ) (hs : s ≤ 198) (hr : 256 ≤ r) :
    (rowOutputs s).count (1000 + r) = 0 := by
  apply List.count_eq_zero.mpr
  simp only [rowOutputs, List.mem_map, List.mem_range]
  rintro ⟨t, ht, hval⟩
  have h := rowValue_bounded s t hs ht
  change rowValue s t = 1000 + r at hval
  omega

-- These suggested bounds are checked against the defining rows below.
def headPeaks : List ℕ :=
  [4, 4, 4, 4, 4, 4, 5, 5, 4, 4, 4, 5, 5, 5, 4, 5, 5, 5, 4, 4,
   4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 5, 5, 5, 5, 5, 3,
   3, 3, 3, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2,
   2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4,
   4, 4, 5, 5, 4, 4, 5, 5, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
   4, 4, 3, 4, 5, 5, 5, 5, 5, 3, 3, 3, 3, 3, 3, 4, 4, 4, 3, 3,
   3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4]

def tailPeaks : List ℕ :=
  [3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
   3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
   2, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 3, 2, 3, 3, 3, 3,
   4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 4, 4, 5, 5,
   4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 5, 5, 5, 5,
   5, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 4, 4, 3,
   3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
   2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3,
   3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]

def headPeak (s : ℕ) : ℕ := headPeaks[s]?.getD 0

def tailPeak (s : ℕ) : ℕ := tailPeaks[s]?.getD 0

def rowChecked (s : ℕ) : Bool :=
  bucketsBounded (fun _ => 5) 11 0 (rowOutputs s) &&
  (bucketsBounded (fun _ => headPeak s) 8 0 (headOutputs s) &&
    bucketsBounded (fun _ => tailPeak s) 8 0 (tailOutputs s))

def mixedChecked (s z : ℕ) : Bool :=
  let b := s + 9 * z - 1
  let start := blockStart s z
  if s = 0 ∨ 8900000000000000000000127 < start then true else
    decide (b ≤ 198) &&
      (if headPeak s + tailPeak b ≤ recordLimit start then true else
        bucketsBounded (classLimit start) 8 0 (headOutputs s ++ tailOutputs b))

end A309393Proof

namespace A309393Proof

open OMA.S_oeis_a309393

lemma positive_block (s z : ℕ) : 1000 ≤ blockStart s z := by
  unfold blockStart
  have hp : 0 < (10 : ℕ) ^ ((s - 1) / 9) := by positivity
  have hq := Nat.mul_le_mul_left ((s - 1) % 9 + 2) (show 1 ≤ 10 ^ ((s - 1) / 9) by omega)
  rw [Nat.mul_one] at hq
  have hbase : 0 < (((s - 1) % 9 + 2) * 10 ^ ((s - 1) / 9) - 1) := by omega
  have hzpos : 0 < (10 : ℕ) ^ z := by positivity
  have hprod := Nat.mul_pos hbase hzpos
  omega

lemma rowChecked_parts (s : ℕ) (h : rowChecked s = true) :
    bucketsBounded (fun _ => 5) 11 0 (rowOutputs s) = true ∧
      bucketsBounded (fun _ => headPeak s) 8 0 (headOutputs s) = true ∧
      bucketsBounded (fun _ => tailPeak s) 8 0 (tailOutputs s) = true := by
  simpa only [rowChecked, Bool.and_eq_true] using h

lemma class_bound (s z r : ℕ) (hs : 0 < s) (hr : r < 1000)
    (hk : blockStart s z + r ≤ 8900000000000000000000127)
    (row : ∀ p ≤ 198, rowChecked p = true)
    (hsm : s ≤ 198) (mixed : mixedChecked s z = true) :
    (rowOutputs s).count r + (rowOutputs (s + 9 * z - 1)).count (1000 + r) ≤
      recordLimit (blockStart s z + r) := by
  let b := s + 9 * z - 1
  let start := blockStart s z
  have hvalid : ¬ (s = 0 ∨ 8900000000000000000000127 < blockStart s z) := by omega
  have hmix : b ≤ 198 ∧
      (if headPeak s + tailPeak b ≤ recordLimit start then true else
        bucketsBounded (classLimit start) 8 0 (headOutputs s ++ tailOutputs b)) = true := by
    simpa only [mixedChecked, if_neg hvalid, Bool.and_eq_true, decide_eq_true_eq] using mixed
  have hrow := rowChecked_parts s (row s hsm)
  have hprevious := rowChecked_parts b (row b hmix.1)
  have hmon : recordLimit start ≤ recordLimit (start + r) := recordLimit_mono (by omega)
  by_cases hsmall : r < 256
  · rw [← head_row_count s r hsmall, ← tail_row_count b r hmix.1]
    have hr' : r < 0 + 2 ^ 8 := by norm_num; omega
    by_cases hpeaks : headPeak s + tailPeak b ≤ recordLimit start
    · have hlo := bucketsBounded_sound (fun _ => headPeak s) (fun _ _ _ => le_rfl)
        8 0 (headOutputs s) r (Nat.zero_le _) hr' hrow.2.1
      have hhi := bucketsBounded_sound (fun _ => tailPeak b) (fun _ _ _ => le_rfl)
        8 0 (tailOutputs b) r (Nat.zero_le _) hr' hprevious.2.2
      exact (Nat.add_le_add hlo hhi).trans (hpeaks.trans hmon)
    · have hsplt := hmix.2
      rw [if_neg hpeaks] at hsplt
      have hc := bucketsBounded_sound _ (classLimit_mono start) 8 0
        (headOutputs s ++ tailOutputs b) r (Nat.zero_le _) hr' hsplt
      rwa [List.count_append, classLimit, if_pos hk] at hc
  · rw [no_tail_at_large_suffix b r hmix.1 (by omega), Nat.add_zero]
    have hc := bucketsBounded_sound (fun _ => 5) (fun _ _ _ => le_rfl)
      11 0 (rowOutputs s) r (Nat.zero_le _) (show r < 0 + 2 ^ 11 by norm_num; omega) hrow.1
    have hlo : 5 ≤ recordLimit start := by
      have hscore : recordLimit 1000 = 5 := by decide +kernel
      rw [← hscore]
      exact recordLimit_mono (positive_block s z)
    exact hc.trans (hlo.trans hmon)

lemma conclude_class_bound
    (cert : ∀ s : ℕ, s ≤ 198 →
      rowChecked s = true ∧ (List.range 22).all (mixedChecked s) = true) :
    OMA.R_oeis_a309393_R1.H3 := by
  intro s z r hs hsm hz hr
  change blockStart s z + r ≤ 8900000000000000000000127 →
    ((Finset.range 1000).filter (fun t => t + transformed (s + digitSum t) = r)).card +
      ((Finset.range 1000).filter (fun t =>
        t + transformed (s + 9 * z - 1 + digitSum t) = 1000 + r)).card ≤
      (positions.filter (· ≤ blockStart s z + r)).card
  intro hk
  have hcases : mixedChecked s z = true :=
    List.all_eq_true.mp (cert s hsm).2 z (List.mem_range.mpr (by omega))
  have h := class_bound s z r hs hr hk (fun p hp => (cert p hp).1) hsm hcases
  rwa [row_count s r (by omega), row_count (s + 9 * z - 1) (1000 + r) (by omega),
    recordLimit_eq] at h

end A309393Proof

namespace A309393Proof

def certificateCheck (s : ℕ) : Bool :=
  if 198 < s then true else rowChecked s && (List.range 22).all (mixedChecked s)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch0 :
    (List.range 16).all (fun i => certificateCheck (0 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch1 :
    (List.range 16).all (fun i => certificateCheck (16 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch2 :
    (List.range 16).all (fun i => certificateCheck (32 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch3 :
    (List.range 16).all (fun i => certificateCheck (48 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch4 :
    (List.range 16).all (fun i => certificateCheck (64 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch5 :
    (List.range 16).all (fun i => certificateCheck (80 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch6 :
    (List.range 16).all (fun i => certificateCheck (96 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch7 :
    (List.range 16).all (fun i => certificateCheck (112 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch8 :
    (List.range 16).all (fun i => certificateCheck (128 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch9 :
    (List.range 16).all (fun i => certificateCheck (144 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch10 :
    (List.range 16).all (fun i => certificateCheck (160 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch11 :
    (List.range 16).all (fun i => certificateCheck (176 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private lemma checkedBatch12 :
    (List.range 16).all (fun i => certificateCheck (192 + i)) = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
lemma checked_batches (j : Fin 13) :
    (List.range 16).all (fun i => certificateCheck (16 * j.val + i)) = true := by
  fin_cases j
  · exact checkedBatch0
  · exact checkedBatch1
  · exact checkedBatch2
  · exact checkedBatch3
  · exact checkedBatch4
  · exact checkedBatch5
  · exact checkedBatch6
  · exact checkedBatch7
  · exact checkedBatch8
  · exact checkedBatch9
  · exact checkedBatch10
  · exact checkedBatch11
  · exact checkedBatch12

lemma all_certificates (s : ℕ) (hs : s ≤ 198) :
    rowChecked s = true ∧ (List.range 22).all (mixedChecked s) = true := by
  let j : Fin 13 := ⟨s / 16, by omega⟩
  have hi : s % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have hc := List.all_eq_true.mp (checked_batches j) _ hi
  have heq : 16 * j.val + s % 16 = s := by dsimp [j]; omega
  simp only [heq, certificateCheck, if_neg (Nat.not_lt_of_ge hs), Bool.and_eq_true] at hc
  exact hc

lemma checked_classes : OMA.R_oeis_a309393_R1.H3 :=
  conclude_class_bound all_certificates

end A309393Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a309393.main :=
  OMA.R_oeis_a309393_R1.main A309393Proof.checked_heights A309393Proof.prefix_grouping
    A309393Proof.checked_classes
