import OMAStatements.S_mo_433826

open Set MeasureTheory
open scoped ENNReal

namespace OMA.MO433826

open OMA.S_mo_433826

/-- The Liouville numbers: a dense G-delta set of Lebesgue measure zero. -/
def N : Set ℝ := {x | Liouville x}

theorem shift_dense (t : ℝ) : Dense {x : ℝ | x + t ∈ N} :=
  dense_liouville.preimage (isOpenMap_add_right t)

theorem shift_Gδ (t : ℝ) : IsGδ {x : ℝ | x + t ∈ N} :=
  IsGδ.setOfPred_liouville.preimage (continuous_id.add continuous_const)

theorem Ico_sub_closure {c d : ℝ} (hcd : c < d) {D : Set ℝ} (hD : Dense D) :
    Ico c d ⊆ closure (Ico c d ∩ D) := by
  calc Ico c d ⊆ Icc c d := Ico_subset_Icc_self
    _ = closure (Ioo c d) := (closure_Ioo hcd.ne).symm
    _ ⊆ closure (Ioo c d ∩ D) :=
        closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
    _ ⊆ closure (Ico c d ∩ D) :=
        closure_mono (inter_subset_inter_left _ Ioo_subset_Ico_self)

theorem not_small : ¬ OMA.S_mo_433826.Small N := by
  intro h
  obtain ⟨a, b, t, hcov, -, hpdisj, hsub⟩ := h 1 one_pos
  let J : ℕ → Set ℝ := fun i => Ioo (a i - t i) (b i - t i)
  have hJsub : ∀ i, J i ⊆ Icc 0 1 := by
    intro i x hx
    have hlt : a i - t i < b i - t i := lt_trans hx.1 hx.2
    have h1 : Ico (a i - t i) (b i - t i) ⊆ closure (OMA.S_mo_433826.piece N (a i) (b i) (t i)) :=
      Ico_sub_closure hlt (shift_dense (t i))
    have h2 : closure (OMA.S_mo_433826.piece N (a i) (b i) (t i)) ⊆ Icc (0 : ℝ) 1 := by
      refine closure_minimal ?_ isClosed_Icc
      intro y hy
      have := hsub (mem_iUnion.mpr ⟨i, hy⟩)
      exact Ico_subset_Icc_self this
    exact h2 (h1 (Ioo_subset_Ico_self hx))
  have hJdisj : Pairwise (Function.onFun Disjoint J) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hd : Dense ({y : ℝ | y + t i ∈ N} ∩ {y : ℝ | y + t j ∈ N}) :=
      (shift_dense (t i)).inter_of_Gδ (shift_Gδ (t i)) (shift_Gδ (t j)) (shift_dense (t j))
    obtain ⟨y, ⟨hyi, hyj⟩, hy1, hy2⟩ :=
      hd.inter_open_nonempty (J i ∩ J j) (isOpen_Ioo.inter isOpen_Ioo) ⟨x, hxi, hxj⟩
    have hp : Disjoint (OMA.S_mo_433826.piece N (a i) (b i) (t i))
        (OMA.S_mo_433826.piece N (a j) (b j) (t j)) := hpdisj hij
    rw [Set.disjoint_left] at hp
    exact hp ⟨Ioo_subset_Ico_self hyi, hy1⟩ ⟨Ioo_subset_Ico_self hyj, hy2⟩
  have hvolJ : ∀ i, volume (Ico (a i) (b i)) = volume (J i) := by
    intro i
    simp only [J, Real.volume_Ico, Real.volume_Ioo]
    congr 1
    ring
  have hle1 : volume (⋃ i, J i) ≤ 1 := by
    calc volume (⋃ i, J i) ≤ volume (Icc (0 : ℝ) 1) := measure_mono (iUnion_subset hJsub)
      _ = 1 := by simp [Real.volume_Icc]
  have hsum : volume (⋃ i, J i) = ∑' i, volume (J i) :=
    measure_iUnion hJdisj (fun i => measurableSet_Ioo)
  have htop : (⊤ : ℝ≥0∞) ≤ ∑' i, volume (Ico (a i) (b i)) := by
    calc (⊤ : ℝ≥0∞) = volume (univ : Set ℝ) := Real.volume_univ.symm
      _ = volume (⋃ i, Ico (a i) (b i)) := by rw [hcov]
      _ ≤ ∑' i, volume (Ico (a i) (b i)) := measure_iUnion_le _
  have : (⊤ : ℝ≥0∞) ≤ 1 := by
    calc (⊤ : ℝ≥0∞) ≤ ∑' i, volume (Ico (a i) (b i)) := htop
      _ = ∑' i, volume (J i) := by simp only [hvolJ]
      _ = volume (⋃ i, J i) := hsum.symm
      _ ≤ 1 := hle1
  exact absurd this (by simp)

end OMA.MO433826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433826.main) := by
  rintro ⟨D, _, μ, h1, h2⟩
  have hnull : volume OMA.MO433826.N = 0 := volume_setOfPred_liouville
  obtain ⟨hmem, hμ⟩ := h1 OMA.MO433826.N (NullMeasurableSet.of_null hnull)
  rw [hnull] at hμ
  exact OMA.MO433826.not_small ((h2 OMA.MO433826.N).mpr ⟨hmem, hμ⟩)
