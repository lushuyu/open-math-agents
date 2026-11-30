import OMAStatements.S_mo_327692

-- Problem: Number of words of length N that reduce to the identity in a specific Coxeter group
-- Upstream: formal-conjectures statements/mo-327692.lean:0 (declaration OMA.S_mo_327692.main)
-- Credit: @lushuyu (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_327692 PowerSeries

namespace O16M

noncomputable def c (N : ℕ) (g : DihedralGroup 3) : ℕ :=
  (Finset.univ.filter fun w : Fin N → Fin 2 => (List.ofFn fun i => gen (w i)).prod = g).card

lemma gen_mul_self (a : Fin 2) : gen a * gen a = 1 := by
  simp [gen]

lemma iff_gen (a : Fin 2) (x g : DihedralGroup 3) : gen a * x = g ↔ x = gen a * g := by
  constructor
  · intro h; rw [← h, ← mul_assoc, gen_mul_self, one_mul]
  · intro h; rw [h, ← mul_assoc, gen_mul_self, one_mul]

lemma step (N : ℕ) (g : DihedralGroup 3) : c (N + 1) g = c N (gen 0 * g) + c N (gen 1 * g) := by
  simp only [c, Finset.card_filter]
  rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (N + 1) => Fin 2), Fintype.sum_prod_type,
    Fin.sum_univ_two]
  simp [Fin.consEquiv, List.ofFn_succ, iff_gen]

lemma base (g : DihedralGroup 3) : c 0 g = if g = 1 then 1 else 0 := by
  simp only [c, List.ofFn_zero, List.prod_nil]
  by_cases h : g = 1
  · subst h; simp
  · simp [h, Ne.symm h]

def AB : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | m + 1 => (2 * (AB m).1 + 2 * (AB m).2, (AB m).1 + 3 * (AB m).2)

def coefA : DihedralGroup 3 → ℕ
  | .r k => if k = 0 then 1 else 0
  | .sr _ => 0

def coefB : DihedralGroup 3 → ℕ
  | .r k => if k = 0 then 0 else 1
  | .sr _ => 0

lemma keyA : ∀ g : DihedralGroup 3,
    coefA (gen 0 * (gen 0 * g)) + coefA (gen 1 * (gen 0 * g)) + coefA (gen 0 * (gen 1 * g))
      + coefA (gen 1 * (gen 1 * g)) = 2 * coefA g + coefB g := by
  decide

lemma keyB : ∀ g : DihedralGroup 3,
    coefB (gen 0 * (gen 0 * g)) + coefB (gen 1 * (gen 0 * g)) + coefB (gen 0 * (gen 1 * g))
      + coefB (gen 1 * (gen 1 * g)) = 2 * coefA g + 3 * coefB g := by
  decide

lemma base_coef : ∀ g : DihedralGroup 3, (if g = 1 then 1 else 0) = coefA g := by
  decide

lemma even_formula (m : ℕ) : ∀ g, c (2 * m) g = coefA g * (AB m).1 + coefB g * (AB m).2 := by
  induction m with
  | zero =>
    intro g
    rw [Nat.mul_zero, base, base_coef]
    simp [AB]
  | succ m ih =>
    intro g
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, step, step, step, ih, ih, ih, ih]
    have hA := keyA g
    have hB := keyB g
    set x := (AB m).1
    set y := (AB m).2
    have e : (AB (m + 1)) = (2 * x + 2 * y, x + 3 * y) := rfl
    rw [e]
    calc _ = (coefA (gen 0 * (gen 0 * g)) + coefA (gen 1 * (gen 0 * g)) + coefA (gen 0 * (gen 1 * g))
              + coefA (gen 1 * (gen 1 * g))) * x +
            (coefB (gen 0 * (gen 0 * g)) + coefB (gen 1 * (gen 0 * g)) + coefB (gen 0 * (gen 1 * g))
              + coefB (gen 1 * (gen 1 * g))) * y := by ring
      _ = _ := by rw [hA, hB]; ring

lemma AB_spec (m : ℕ) : 3 * (AB m).1 = 4 ^ m + 2 ∧ 3 * (AB m).2 + 1 = 4 ^ m := by
  induction m with
  | zero => simp [AB]
  | succ m ih =>
    simp only [AB, pow_succ]
    omega

lemma count_even (m : ℕ) : c (2 * m) 1 = (AB m).1 := by
  rw [even_formula]
  have h1 : coefA 1 = 1 := by decide
  have h2 : coefB 1 = 0 := by decide
  rw [h1, h2]; ring

lemma count_odd (m : ℕ) : c (2 * m + 1) 1 = 0 := by
  rw [step, mul_one, mul_one, even_formula, even_formula]
  have h1 : coefA (gen 0) = 0 := by decide
  have h2 : coefB (gen 0) = 0 := by decide
  have h3 : coefA (gen 1) = 0 := by decide
  have h4 : coefB (gen 1) = 0 := by decide
  rw [h1, h2, h3, h4]; ring

lemma inv1 : ((1 : PowerSeries ℚ) - X ^ 2)⁻¹ = mk (fun n => if Even n then (1 : ℚ) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [coeff_mk]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [show n + 1 + 1 - 2 = n by omega, show 2 ≤ n + 1 + 1 by omega, if_true,
      show n + 1 + 1 ≠ 0 by omega, if_false]
    by_cases h : Even n
    · have : Even (n + 1 + 1) := by rw [Nat.even_add_one, Nat.even_add_one]; simpa using h
      simp [h, this]
    · have : ¬ Even (n + 1 + 1) := by rw [Nat.even_add_one, Nat.even_add_one]; simpa using h
      simp [h, this]

lemma inv2 : ((1 : PowerSeries ℚ) - 4 * X ^ 2)⁻¹ =
    mk (fun n => if Even n then (4 : ℚ) ^ (n / 2) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
  ext n
  have e : ∀ f : PowerSeries ℚ, f * (4 * X ^ 2) = C (4 : ℚ) * (f * X ^ 2) := by
    intro f; rw [map_ofNat]; ring
  rw [mul_sub, mul_one, e, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one]
  simp only [coeff_mk]
  rcases n with _ | _ | n
  · simp
  · simp
  · simp only [show n + 1 + 1 - 2 = n by omega, show 2 ≤ n + 1 + 1 by omega, if_true,
      show n + 1 + 1 ≠ 0 by omega, if_false, show (n + 1 + 1) / 2 = n / 2 + 1 by omega]
    by_cases h : Even n
    · have : Even (n + 1 + 1) := by rw [Nat.even_add_one, Nat.even_add_one]; simpa using h
      simp [h, this, pow_succ]; ring
    · have : ¬ Even (n + 1 + 1) := by rw [Nat.even_add_one, Nat.even_add_one]; simpa using h
      simp [h, this]

theorem final :
    (PowerSeries.mk fun N : ℕ =>
        (((Finset.univ.filter fun w : Fin N → Fin 2 =>
          (List.ofFn fun i => gen (w i)).prod = 1).card : ℕ) : ℚ)) =
      PowerSeries.C (1 / 3 : ℚ) *
        (2 * (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹ +
          (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2)⁻¹) := by
  rw [inv1, inv2, two_mul]
  ext N
  rw [coeff_mk, coeff_C_mul, map_add, map_add, coeff_mk, coeff_mk]
  change ((c N 1 : ℕ) : ℚ) = _
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [count_even]
    have h := (AB_spec m).1
    have hm : (2 * m) / 2 = m := by omega
    have hc : (3 : ℚ) * ((AB m).1 : ℚ) = (4 : ℚ) ^ m + 2 := by exact_mod_cast h
    simp only [even_two_mul, if_true, hm]
    linarith
  · rw [count_odd]
    have : ¬ Even (2 * m + 1) := by simp [Nat.even_add_one]
    simp [this]

end O16M

theorem OMA.solution : type_of% @OMA.S_mo_327692.main := by
  exact O16M.final
