import Target
import Mathlib

open Filter Asymptotics

private def candidate (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ)

private theorem candidate_products :
    Set.range (fun k : Finsupp ℕ ℕ => k.prod (fun i e => candidate i ^ e)) =
      (fun m : ℕ => (m : ℝ)) '' {m | 0 < m} := by
  classical
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    let m := k.prod (fun i e => (i + 2) ^ e)
    refine ⟨m, ?_, ?_⟩
    · unfold m Finsupp.prod
      exact Finset.prod_pos fun i _ => pow_pos (Nat.succ_pos (i + 1)) _
    · unfold m Finsupp.prod candidate
      push_cast
      rfl
  · rintro ⟨m, hm, rfl⟩
    by_cases h : m = 1
    · subst m
      exact ⟨0, by simp⟩
    · have hm' : m - 2 + 2 = m := by
        change 0 < m at hm
        omega
      refine ⟨Finsupp.single (m - 2) 1, ?_⟩
      simpa only [candidate, Finsupp.prod_single_index, pow_one, pow_zero, hm']

private theorem candidate_count (x : ℝ) :
    {z : ℝ | z ∈ Set.range (fun k : Finsupp ℕ ℕ =>
      k.prod (fun i e => candidate i ^ e)) ∧ z < x}.ncard = ⌈x⌉₊ - 1 := by
  rw [candidate_products]
  have heq : {z : ℝ | z ∈ (fun m : ℕ => (m : ℝ)) '' {m | 0 < m} ∧ z < x} =
      (fun m : ℕ => (m : ℝ)) '' Set.Ico 1 ⌈x⌉₊ := by
    ext z
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, hz⟩
      exact ⟨m, ⟨hm, Nat.lt_ceil.mpr hz⟩, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨⟨m, hm.1, rfl⟩, Nat.lt_ceil.mp hm.2⟩
  rw [heq, Set.ncard_image_of_injective _ Nat.cast_injective]
  rw [← Finset.coe_Ico, Set.ncard_coe_finset]
  exact Nat.card_Ico 1 ⌈x⌉₊

private theorem candidate_error :
    IsLittleO atTop
      (fun x : ℝ => (({z : ℝ | z ∈ Set.range (fun k : Finsupp ℕ ℕ =>
        k.prod (fun i e => candidate i ^ e)) ∧ z < x}.ncard : ℕ) : ℝ) - x)
      Real.log := by
  apply IsLittleO.of_bound
  intro c hc
  have hlog : ∀ᶠ x : ℝ in atTop, 1 / c ≤ Real.log x :=
    (tendsto_atTop.1 Real.tendsto_log_atTop) (1 / c)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlog] with x hx hlogx
  have hceil : 1 ≤ ⌈x⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by linarith))
  have h₁ : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
  have hbound : |((⌈x⌉₊ - 1 : ℕ) : ℝ) - x| ≤ 1 := by
    rw [Nat.cast_sub hceil, Nat.cast_one, abs_le]
    exact ⟨by linarith, by linarith⟩
  rw [candidate_count, Real.norm_eq_abs, Real.norm_eq_abs]
  refine hbound.trans ?_
  have hprod : 1 ≤ Real.log x * c := (div_le_iff₀ hc).mp hlogx
  rw [abs_of_nonneg ((div_nonneg zero_le_one hc.le).trans hlogx), mul_comm]
  exact hprod

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hone (n : ℕ) : 1 < candidate n := by
    unfold candidate
    exact_mod_cast (show 1 < n + 2 by omega)
  have hmono : StrictMono candidate := fun n m hnm => by
    unfold candidate
    exact_mod_cast (Nat.add_lt_add_right hnm 2)
  have hlim : Tendsto candidate atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) _ tendsto_natCast_atTop_atTop
    intro n
    unfold candidate
    exact_mod_cast (show n ≤ n + 2 by omega)
  have htwo := h candidate hone hmono hlim candidate_error 2
  rw [Nat.nth_prime_two_eq_five] at htwo
  norm_num [candidate] at htwo
