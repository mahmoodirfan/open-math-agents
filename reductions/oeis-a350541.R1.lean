import OMAStatements.S_oeis_a350541

/-!
# The shortest span of three twin-prime pairs

For centers above six the least possible span is eighteen. At that span the
middle center has offset six or twelve, and these alternatives are disjoint.
This gives an exact finite counting identity for A350541 at every cutoff.
The two hypotheses below are the remaining analytic estimates, one per pattern.

Source: OEIS A350541, https://oeis.org/A350541
Credit: @mahmoodirfan, with Codex. The spacing observation is in the OEIS entry.
-/

namespace OMA.R_oeis_a350541_R1

open OMA.S_oeis_a350541 Classical

private theorem nonzeroResidue {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (hlt : d < p) :
    p % d ≠ 0 := by
  intro h
  have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)
  omega

private theorem centerModSix {x : ℕ} (hx : 6 < x) (h : isTwinAvg x) :
    x % 6 = 0 := by
  obtain ⟨h₁, h₂⟩ := h
  have a := nonzeroResidue h₁ (d := 2) (by decide) (by omega)
  have b := nonzeroResidue h₁ (d := 3) (by decide) (by omega)
  have c := nonzeroResidue h₂ (d := 3) (by decide) (by omega)
  have e₂ : x % 2 = 0 := by omega
  have e₃ : x % 3 = 0 := by
    have hb : (x % 3 + 2) % 3 ≠ 0 := by
      rw [Nat.mod_add_mod, ← show x - 1 + 3 = x + 2 by omega, Nat.add_mod_right]
      exact b
    have hc : (x % 3 + 1) % 3 ≠ 0 := by simpa only [Nat.mod_add_mod] using c
    have bound := Nat.mod_lt x (by decide : 0 < 3)
    generalize he : x % 3 = r at hb hc bound ⊢
    interval_cases r <;> norm_num at *
  have r₂ := (Nat.mod_mod_of_dvd x (by decide : 2 ∣ 6)).trans e₂
  have r₃ := (Nat.mod_mod_of_dvd x (by decide : 3 ∣ 6)).trans e₃
  have small := Nat.mod_lt x (by decide : 0 < 6)
  generalize he : x % 6 = r at r₂ r₃ small ⊢
  interval_cases r <;> norm_num at *

private theorem noThreeSixApart {x : ℕ} (hx : 6 < x) (h₀ : isTwinAvg x)
    (h₆ : isTwinAvg (x + 6)) (h₁₂ : isTwinAvg (x + 12)) : False := by
  obtain ⟨a, b⟩ := h₀
  obtain ⟨c, d⟩ := h₆
  obtain ⟨_, f⟩ := h₁₂
  have ha := nonzeroResidue a (d := 5) (by decide) (by omega)
  have hb := nonzeroResidue b (d := 5) (by decide) (by omega)
  have hc := nonzeroResidue c (d := 5) (by decide) (by omega)
  have hd := nonzeroResidue d (d := 5) (by decide) (by omega)
  have hf := nonzeroResidue f (d := 5) (by decide) (by omega)
  omega

/-- Every three distinct ordered centers after six span at least eighteen.
The centers 12, 18 and 30 attain this bound. -/
theorem minimumSpan :
    (∀ x y z : ℕ, 6 < x → x < y → y < z → isTwinAvg x → isTwinAvg y →
      isTwinAvg z → x + 18 ≤ z) ∧
    (isTwinAvg 12 ∧ isTwinAvg 18 ∧ isTwinAvg 30) := by
  constructor
  · intro x y z hx hxy hyz tx ty tz
    have hx₆ := centerModSix hx tx
    have hy₆ := centerModSix (by omega) ty
    have hz₆ := centerModSix (by omega) tz
    by_contra! h
    have hy : y = x + 6 := by omega
    have hz : z = x + 12 := by omega
    subst y
    subst z
    exact noThreeSixApart hx tx ty tz
  · norm_num [isTwinAvg]

private theorem aboveSix {x : ℕ} (h : isTwinAvg x) (h' : isTwinAvg (x + 18)) :
    6 < x := by
  by_contra! hx
  interval_cases x <;> norm_num [isTwinAvg] at *

private theorem middleOptions {x y : ℕ} (hx : 6 < x) (hxy : x < y)
    (hy : y < x + 18) (tx : isTwinAvg x) (ty : isTwinAvg y) :
    y = x + 6 ∨ y = x + 12 := by
  have := centerModSix hx tx
  have := centerModSix (by omega) ty
  omega

theorem disjointPatterns (x : ℕ) :
    ¬ ((isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18)) ∧
       (isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18))) := by
  rintro ⟨⟨tx, t₆, t₁₈⟩, _, t₁₂, _⟩
  exact noThreeSixApart (aboveSix tx t₁₈) tx t₆ t₁₂

/-- All terms, including those at small cutoffs, have exactly one of the two patterns. -/
theorem exactPatterns (x : ℕ) : isA350541 x ↔
    (isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18)) ∨
    (isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18)) := by
  constructor
  · rintro ⟨tx, tz, y, ⟨hxy, hyz, ty⟩, _⟩
    rcases middleOptions (aboveSix tx tz) hxy hyz tx ty with h | h
    · exact Or.inl ⟨tx, h ▸ ty, tz⟩
    · exact Or.inr ⟨tx, h ▸ ty, tz⟩
  · rintro (⟨tx, tm, tz⟩ | ⟨tx, tm, tz⟩)
    · refine ⟨tx, tz, x + 6, ⟨by omega, by omega, tm⟩, ?_⟩
      rintro y ⟨hxy, hyz, ty⟩
      rcases middleOptions (aboveSix tx tz) hxy hyz tx ty with h | h
      · exact h
      · exact (noThreeSixApart (aboveSix tx tz) tx tm (h ▸ ty)).elim
    · refine ⟨tx, tz, x + 12, ⟨by omega, by omega, tm⟩, ?_⟩
      rintro y ⟨hxy, hyz, ty⟩
      rcases middleOptions (aboveSix tx tz) hxy hyz tx ty with h | h
      · exact (noThreeSixApart (aboveSix tx tz) tx (h ▸ ty) tm).elim
      · exact h

/-- The two possible triples occupy only two starting residues modulo thirty. -/
theorem residueSieve {x : ℕ} (h : isA350541 x) : x % 30 = 12 ∨ x % 30 = 0 := by
  have hx := aboveSix h.1 h.2.1
  have r₆ := (Nat.mod_mod_of_dvd x (by decide : 6 ∣ 30)).trans (centerModSix hx h.1)
  have translated (k : ℕ) (hk : 5 < x + k) (hp : (x+k).Prime) :
      (x % 5 + k) % 5 ≠ 0 := by
    rw [Nat.mod_add_mod]
    exact nonzeroResidue hp (d := 5) (by decide) hk
  have lower (hp : (x-1).Prime) : (x % 5 + 4) % 5 ≠ 0 := by
    rw [Nat.mod_add_mod, ← show x - 1 + 5 = x + 4 by omega, Nat.add_mod_right]
    exact nonzeroResidue hp (d := 5) (by decide) (by omega)
  have r₅ : x % 5 = 2 ∨ x % 5 = 0 := by
    rcases (exactPatterns x).mp h with ⟨⟨a, b⟩, ⟨c, _⟩, ⟨e, _⟩⟩ |
      ⟨⟨a, b⟩, ⟨_, d⟩, ⟨e, _⟩⟩
    · have ra := lower a
      have rb := translated 1 (by omega) b
      have rc := translated 5 (by omega) (by simpa only [show x+6-1=x+5 by omega] using c)
      have re := translated 17 (by omega) (by simpa only [show x+18-1=x+17 by omega] using e)
      have bound := Nat.mod_lt x (by decide : 0 < 5)
      generalize he : x % 5 = r at ra rb rc re bound ⊢
      interval_cases r <;> norm_num at *
    · have ra := lower a
      have rb := translated 1 (by omega) b
      have rd := translated 13 (by omega) (by simpa only [show x+12+1=x+13 by omega] using d)
      have re := translated 17 (by omega) (by simpa only [show x+18-1=x+17 by omega] using e)
      have bound := Nat.mod_lt x (by decide : 0 < 5)
      generalize he : x % 5 = r at ra rb rd re bound ⊢
      interval_cases r <;> norm_num at *
  rw [← Nat.mod_mod_of_dvd x (by decide : 5 ∣ 30)] at r₅
  have small := Nat.mod_lt x (by decide : 0 < 30)
  generalize he : x % 30 = r at r₅ r₆ small ⊢
  interval_cases r <;> norm_num at *

/-- Both alternatives actually occur. -/
theorem patternExamples :
    (isTwinAvg 12 ∧ isTwinAvg 18 ∧ isTwinAvg 30) ∧
    (isTwinAvg 180 ∧ isTwinAvg 192 ∧ isTwinAvg 198) := by
  norm_num [isTwinAvg]

theorem countSplit (n : ℕ) : countA350541 n =
    ((Finset.range n).filter fun x => isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18)).card +
    ((Finset.range n).filter fun x => isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18)).card := by
  classical
  have split : (Finset.range n).filter isA350541 =
      (Finset.range n).filter (fun x =>
        (isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18)) ∨
        (isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18))) := by
    ext x
    simp only [Finset.mem_filter, exactPatterns]
  unfold countA350541
  rw [split, Finset.filter_or, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact disjointPatterns x ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩

/-- Hardy–Littlewood estimate for the first six prime shifts, with middle offset six. -/
def H1 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (((Finset.range n).filter fun x =>
      isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18)).card : ℝ))
    (fun n => hlConstant H₁ * (∫ t in (2 : ℝ)..(n : ℝ), 1 / (Real.log t) ^ 6))

/-- Hardy–Littlewood estimate for the second six prime shifts, with middle offset twelve. -/
def H2 : Prop :=
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (((Finset.range n).filter fun x =>
      isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18)).card : ℝ))
    (fun n => hlConstant H₂ * (∫ t in (2 : ℝ)..(n : ℝ), 1 / (Real.log t) ^ 6))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350541.main := by
  intro h₁ h₂
  change Asymptotics.IsEquivalent _ _ _ at h₁ h₂
  have h := (Asymptotics.IsEquivalent.add_add_of_nonneg
    (fun n => Nat.cast_nonneg (((Finset.range n).filter fun x =>
      isTwinAvg x ∧ isTwinAvg (x + 6) ∧ isTwinAvg (x + 18)).card))
    (fun n => Nat.cast_nonneg (((Finset.range n).filter fun x =>
      isTwinAvg x ∧ isTwinAvg (x + 12) ∧ isTwinAvg (x + 18)).card)) h₁.symm h₂.symm).symm
  refine (h.congr_left ?_).congr_right ?_
  · exact Filter.Eventually.of_forall (fun n => by simp [countSplit, Pi.add_apply])
  · exact Filter.Eventually.of_forall (fun n => by simp [Pi.add_apply, add_mul])

end OMA.R_oeis_a350541_R1
