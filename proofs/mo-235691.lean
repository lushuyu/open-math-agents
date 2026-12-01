import OMAStatements.S_mo_235691

open Finset MvPolynomial AddMonoidAlgebra

namespace OMA.MO235691

open OMA.S_mo_235691
theorem lex_zero_le {k : ℕ} {x y : Lex (Fin (k + 1) →₀ ℕ)} (h : x ≤ y) :
    ofLex x 0 ≤ ofLex y 0 := by
  by_contra hlt
  have hlt' : ofLex y 0 < ofLex x 0 := lt_of_not_ge hlt
  have : y < x := by
    rw [Finsupp.Lex.lt_iff]
    exact ⟨0, fun j hj => absurd hj (Fin.not_lt_zero j), hlt'⟩
  exact absurd h (not_le.mpr this)

theorem acc_zero {k : ℕ} (t : Fin (k + 1) → ℕ) :
    Fin.accumulate (k + 1) (k + 1) t 0 = ∑ i, t i := by
  simp [Fin.accumulate_apply]

theorem key (k : ℕ) (A : MvPolynomial (Fin (k + 1)) ℤ) :
    A.totalDegree ≤
      degreeOf 0 (aeval (fun i : Fin (k + 1) => esymm (Fin (k + 1)) ℤ (i.val + 1)) A) := by
  classical
  by_cases hA : A = 0
  · simp [hA]
  let f : (Fin (k + 1) →₀ ℕ) → MvPolynomial (Fin (k + 1)) ℤ :=
    fun t => esymmAlgHomMonomial (Fin (k + 1)) t (A.coeff t)
  have hsum : aeval (fun i : Fin (k + 1) => esymm (Fin (k + 1)) ℤ (i.val + 1)) A =
      ∑ t ∈ A.support, f t := by
    conv_lhs => rw [A.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp only [f, esymmAlgHomMonomial, esymmAlgHom_apply]
  have hne : A.support.Nonempty := support_nonempty.mpr hA
  obtain ⟨t0, ht0, hmax⟩ :=
    Finset.exists_max_image A.support (fun t => supDegree toLex (f t)) hne
  have hsd : ∀ t ∈ A.support,
      ⇑(ofLex (supDegree toLex (f t))) = Fin.accumulate (k + 1) (k + 1) t := by
    intro t ht
    rw [mem_support_iff] at ht
    exact supDegree_esymmAlgHomMonomial ht t le_rfl
  have hlt : ∀ t ∈ A.support, t ≠ t0 → supDegree toLex (f t) < supDegree toLex (f t0) := by
    intro t ht hne'
    refine lt_of_le_of_ne (hmax t ht) (fun he => hne' ?_)
    have h1 := hsd t ht
    have h2 := hsd t0 ht0
    rw [he, h2] at h1
    exact DFunLike.ext' (Fin.accumulate_injective le_rfl h1.symm)
  have hlc := supDegree_leadingCoeff_sum_eq (D := toLex) ht0 hlt
  have hlc0 : leadingCoeff toLex (f t0) = A.coeff t0 :=
    leadingCoeff_esymmAlgHomMonomial t0 le_rfl
  have hnz : leadingCoeff toLex (∑ t ∈ A.support, f t) ≠ 0 := by
    rw [hlc.2, hlc0]; exact (mem_support_iff.mp ht0)
  have hS0 : (∑ t ∈ A.support, f t) ≠ 0 := by
    intro h0; apply hnz; rw [h0]; exact leadingCoeff_zero
  obtain ⟨a, ha, hae⟩ := exists_supDegree_mem_support toLex hS0
  have hamem : a ∈ (∑ t ∈ A.support, f t).support := ha
  have hdeg : a 0 ≤ degreeOf 0 (∑ t ∈ A.support, f t) := monomial_le_degreeOf 0 hamem
  have ha0 : a 0 = ∑ i, t0 i := by
    have : a = ofLex (supDegree toLex (∑ t ∈ A.support, f t)) := by rw [hae]; rfl
    rw [this, hlc.1, hsd t0 ht0, acc_zero]
  rw [hsum]
  refine le_trans ?_ hdeg
  rw [ha0]
  apply Finset.sup_le
  intro t ht
  have h1 := lex_zero_le (hmax t ht)
  rw [hsd t ht, hsd t0 ht0, acc_zero, acc_zero] at h1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact h1

theorem step_le (a i m : ℕ) (h : i + 1 ≤ a) : (a - (i + 1)) * m + m ≤ (a - i) * m := by
  have : a - i = (a - (i + 1)) + 1 := by omega
  rw [this, Nat.add_mul, one_mul]

theorem coeff_prod_bound {σ ι : Type*} (v : σ) (m : ℕ) (c : ι → MvPolynomial σ ℤ)
    (T : Finset ι) (hc : ∀ t ∈ T, degreeOf v (c t) ≤ m) :
    (∀ i, T.card < i → (∏ t ∈ T, (Polynomial.X - Polynomial.C (c t))).coeff i = 0) ∧
    ∀ i, degreeOf v ((∏ t ∈ T, (Polynomial.X - Polynomial.C (c t))).coeff i) ≤ (T.card - i) * m := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · simp only [prod_empty, Polynomial.coeff_one]
      rw [if_neg]; simp at hi; omega
    · simp only [prod_empty, Polynomial.coeff_one]
      split_ifs <;> simp
  | insert a T haT ih =>
    have hcT : ∀ t ∈ T, degreeOf v (c t) ≤ m := fun t ht => hc t (mem_insert_of_mem ht)
    have hca : degreeOf v (c a) ≤ m := hc a (mem_insert_self a T)
    obtain ⟨ih1, ih2⟩ := ih hcT
    rw [prod_insert haT, card_insert_of_notMem haT, mul_comm]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [Polynomial.coeff_mul_X_sub_C, ih1 j (by omega), ih1 (j + 1) (by omega)]
      simp
    · rcases i with _ | j
      · rw [Polynomial.mul_coeff_zero]
        simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
          mul_neg]
        rw [degreeOf_neg]
        refine (degreeOf_mul_le _ _ _).trans ?_
        have := ih2 0
        simp only [Nat.sub_zero] at this ⊢
        rw [Nat.add_mul, one_mul]
        omega
      · rw [Polynomial.coeff_mul_X_sub_C]
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
        · have := ih2 j
          have e : T.card + 1 - (j + 1) = T.card - j := by omega
          rw [e]; exact this
        · have e : T.card + 1 - (j + 1) = T.card - j := by omega
          rw [e]
          by_cases hj : j + 1 ≤ T.card
          · refine (degreeOf_mul_le _ _ _).trans ?_
            have := ih2 (j + 1)
            have := step_le T.card j m hj
            omega
          · rw [ih1 (j + 1) (by omega), zero_mul, degreeOf_zero]
            exact Nat.zero_le _

theorem prod_pow_deg {n : ℕ} (v : Fin n) (m : ℕ) (s : Finset (Fin n)) :
    degreeOf v (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) ^ m) ≤ m := by
  classical
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc ∑ i ∈ s, degreeOf v ((X i : MvPolynomial (Fin n) ℤ) ^ m)
      ≤ ∑ i ∈ s, (if v = i then m else 0) := by
        refine sum_le_sum (fun i _ => ?_)
        refine (degreeOf_pow_le _ _ _).trans ?_
        rw [degreeOf_X]
        split_ifs <;> simp
    _ ≤ m := by
        rw [sum_ite_eq]
        split_ifs <;> simp

theorem orbit_symm (n m : ℕ) (e : Equiv.Perm (Fin n)) :
    Polynomial.map (rename e : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom
      (orbitPolynomial n m) = orbitPolynomial n m := by
  classical
  unfold orbitPolynomial
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hr : ∀ s : Finset (Fin n),
      (rename e : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom
        (∏ i ∈ s, (X i : MvPolynomial (Fin n) ℤ) ^ m) =
        ∏ i ∈ s.map e.toEmbedding, (X i : MvPolynomial (Fin n) ℤ) ^ m := by
    intro s
    rw [prod_map]
    simp [map_prod, rename_X]
  simp only [hr]
  refine Finset.prod_nbij' (fun s => s.map e.toEmbedding) (fun s => s.map e.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, mem_powersetCard] at hs ⊢
    exact ⟨subset_univ _, by rw [card_map]; exact hs.2⟩
  · intro s hs
    simp only [Finset.mem_coe, mem_powersetCard] at hs ⊢
    exact ⟨subset_univ _, by rw [card_map]; exact hs.2⟩
  · intro s _
    ext x; simp
  · intro s _
    ext x; simp
  · intro s _
    rfl

theorem coeff_symm (n m k : ℕ) :
    ((orbitPolynomial n m).coeff k).IsSymmetric := by
  intro e
  have h := congrArg (fun p => Polynomial.coeff p k) (orbit_symm n m e)
  simp only [Polynomial.coeff_map] at h
  exact h

theorem main_proof : ∀ (n m j : ℕ), m ≤ n → j ≤ n.choose m →
    ∃! A : MvPolynomial (Fin n) ℤ,
      aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) A =
        (orbitPolynomial n m).coeff (n.choose m - j) ∧
      A.totalDegree ≤ j * m := by
  intro n m j hm hj
  have hFs : (orbitPolynomial n m).coeff (n.choose m - j) ∈ symmetricSubalgebra (Fin n) ℤ :=
    (mem_symmetricSubalgebra _).mpr (coeff_symm n m _)
  obtain ⟨A, hA⟩ := (esymmAlgHom_fin_bijective ℤ n).2 ⟨_, hFs⟩
  have hAF : aeval (fun i : Fin n => esymm (Fin n) ℤ (i.val + 1)) A =
      (orbitPolynomial n m).coeff (n.choose m - j) := by
    rw [← esymmAlgHom_apply, hA]
  refine ⟨A, ⟨hAF, ?_⟩, ?_⟩
  · rcases n with _ | k
    · have h0 : A.totalDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        apply Finset.sup_le
        intro t _
        have : t = 0 := Subsingleton.elim _ _
        simp [this]
      rw [h0]
      exact Nat.zero_le _
    · refine (key k A).trans ?_
      rw [hAF]
      have hb := (coeff_prod_bound (0 : Fin (k + 1)) m
        (fun s => ∏ i ∈ s, (X i : MvPolynomial (Fin (k + 1)) ℤ) ^ m)
        ((univ : Finset (Fin (k + 1))).powersetCard (k + 1 - m))
        (fun s _ => prod_pow_deg 0 m s)).2 ((k + 1).choose m - j)
      have hcard : ((univ : Finset (Fin (k + 1))).powersetCard (k + 1 - m)).card =
          (k + 1).choose m := by
        rw [card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm hm]
      rw [hcard] at hb
      have e : (k + 1).choose m - ((k + 1).choose m - j) = j := by omega
      rw [e] at hb
      exact hb
  · rintro B ⟨hB, _⟩
    apply (esymmAlgHom_fin_bijective ℤ n).1
    apply Subtype.ext
    rw [esymmAlgHom_apply, esymmAlgHom_apply, hB, hAF]

end OMA.MO235691

theorem OMA.solution : type_of% @OMA.S_mo_235691.main := by
  exact OMA.MO235691.main_proof

