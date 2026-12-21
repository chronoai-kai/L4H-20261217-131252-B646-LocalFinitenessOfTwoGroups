import Mathlib.GroupTheory.Nilpotent

namespace TwoGroups

open Subgroup Group
open scoped commutatorElement

/-- If a subgroup contains an upper central term, the next term normalizes it. -/
private theorem upperCentralSeries_succ_le_normalizer {G : Type*} [Group G]
    (M : Subgroup G) (n : ℕ) (lower : upperCentralSeries G n ≤ M) :
    upperCentralSeries G (n + 1) ≤ normalizer M := by
  intro x hx
  rw [mem_normalizer_iff']
  intro y
  have hcomm : ⁅x, y⁆ ∈ M := lower (mem_upperCentralSeries_succ_iff.mp hx y)
  have swap : ⁅x, y⁆ * (y * x) = x * y := by
    rw [commutatorElement_def]
    group
  rw [← swap, M.mul_mem_cancel_left hcomm]

/-- Growth of an intersection with a fixed subgroup takes place in the ambient normalizer. -/
private theorem upperCentralSeries_map_le_normalizer {G : Type*} [Group G]
    (P M : Subgroup G) (hMP : M ≤ P) (n : ℕ)
    (lower : (upperCentralSeries P n).map P.subtype ≤ M) :
    (upperCentralSeries P (n + 1)).map P.subtype ≤ normalizer M := by
  have lower' : upperCentralSeries P n ≤ M.subgroupOf P := by
    intro x hx
    exact lower (mem_map_of_mem P.subtype hx)
  have hRange : M ≤ P.subtype.range := by
    simpa using hMP
  exact map_le_iff_le_comap.mpr (by
    rw [comap_normalizer_eq_of_le_range hRange]
    exact upperCentralSeries_succ_le_normalizer (M.subgroupOf P) n lower')

/-- The intersection argument from AlyciaBHZ's response to Suchkov's Question 20.97.
The family is represented by its maximal members. Each nontrivial intersection
has its normalizer contained in another member of the same family. -/
theorem maximal_subgroups_trivial_intersection {G : Type*} [Group G]
    (family : Set (Subgroup G))
    (nilpotent : ∀ P ∈ family, IsNilpotent P)
    (maximal : ∀ P ∈ family, ∀ Q ∈ family, P ≤ Q → P = Q)
    (extend : ∀ {P Q}, P ∈ family → Q ∈ family → P ⊓ Q ≠ ⊥ →
      ∃ R ∈ family, normalizer (P ⊓ Q) ≤ R)
    {P Q : Subgroup G} (hP : P ∈ family) (hQ : Q ∈ family) (distinct : Q ≠ P) :
    P ⊓ Q = ⊥ := by
  by_contra overlap
  let : IsNilpotent P := nilpotent P hP
  have grow (n : ℕ) : ∃ S ∈ family, S ≠ P ∧ P ⊓ Q ≤ P ⊓ S ∧
      (upperCentralSeries P n).map P.subtype ≤ P ⊓ S := by
    induction n with
    | zero =>
      exact ⟨Q, hQ, distinct, le_rfl, by simp [upperCentralSeries_zero]⟩
    | succ n ih =>
      obtain ⟨S, hS, hs, preserves, lower⟩ := ih
      have nontrivial : P ⊓ S ≠ ⊥ := fun h => overlap (le_antisymm (h ▸ preserves) bot_le)
      obtain ⟨R, hR, hnorm⟩ := extend hP hS nontrivial
      have hproper : (P ⊓ S).subgroupOf S < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro h
        have hSP : S ≤ P := by
          intro s hsg
          have hs' : (⟨s, hsg⟩ : S) ∈ (P ⊓ S).subgroupOf S := by rw [h]; exact mem_top _
          exact hs'.1
        exact hs (maximal S hS P hP hSP)
      let : IsNilpotent S := nilpotent S hS
      have strict := normalizerCondition_of_isNilpotent ((P ⊓ S).subgroupOf S) hproper
      have hRange : P ⊓ S ≤ S.subtype.range := by
        simp
      have hRne : R ≠ P := by
        intro hr
        have hle : normalizer ((P ⊓ S).subgroupOf S) ≤ (P ⊓ S).subgroupOf S := by
          change normalizer ((P ⊓ S).comap S.subtype : Subgroup S) ≤ (P ⊓ S).subgroupOf S
          rw [← comap_normalizer_eq_of_le_range hRange]
          intro s hsn
          have hp : (s : G) ∈ P := hr ▸ hnorm hsn
          exact ⟨hp, s.property⟩
        exact (not_le_of_gt strict) hle
      refine ⟨R, hR, hRne, preserves.trans (le_inf inf_le_left (le_normalizer.trans hnorm)), ?_⟩
      have inP : (upperCentralSeries P (n + 1)).map P.subtype ≤ P := by
        rintro _ ⟨x, _, rfl⟩
        exact x.property
      exact le_inf inP
        ((upperCentralSeries_map_le_normalizer P (P ⊓ S) inf_le_left n lower).trans hnorm)
  obtain ⟨R, hR, hr, _, all⟩ := grow (nilpotencyClass P)
  rw [upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr le_rfl, Subgroup.map_top, range_subtype] at all
  have hPR : P ≤ R := all.trans inf_le_right
  exact hr (maximal P hP R hR hPR).symm

end TwoGroups

#print axioms TwoGroups.maximal_subgroups_trivial_intersection
