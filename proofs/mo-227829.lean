import OMAStatements.S_mo_227829

namespace OMA.MO227829

/-- The real line under addition, with the discrete topology. -/
def D : Type := Multiplicative ℝ

instance : CommGroup D := inferInstanceAs (CommGroup (Multiplicative ℝ))

instance : TopologicalSpace D := ⊥

instance : DiscreteTopology D := ⟨rfl⟩

instance : IsTopologicalGroup D := inferInstance

instance : LocallyCompactSpace D := inferInstance

instance : TopologicalSpace.MetrizableSpace D := inferInstance

theorem D_uncountable : ¬ Countable D := by
  intro h
  haveI : Countable (Multiplicative ℝ) := h
  have : Countable ℝ := (Multiplicative.ofAdd : ℝ ≃ Multiplicative ℝ).injective.countable
  exact Cardinal.not_countable_real (Set.countable_univ)

theorem no_approx (H : Subgroup D) (hc : (H : Set D).Countable)
    (hq : CompactSpace (D ⧸ H)) : False := by
  have hdisc : DiscreteTopology (D ⧸ H) :=
    ⟨eq_bot_of_singletons_open fun _ => isOpen_coinduced.mpr (isOpen_discrete _)⟩
  have hfin : Finite (D ⧸ H) := finite_of_compact_of_discrete
  have hH : Countable H := hc.to_subtype
  have : Countable D :=
    (Subgroup.groupEquivQuotientProdSubgroup (s := H)).injective.countable
  exact D_uncountable this

end OMA.MO227829

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_227829.main) := by
  intro h
  obtain ⟨H, _, hc, _, hq, _⟩ := h OMA.MO227829.D
  exact OMA.MO227829.no_approx (H 0) (hc 0) (hq 0)
