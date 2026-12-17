import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

def locallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)

def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G], IsPGroup 2 G →
    (∀ t : G, t ≠ 1 → t ^ 2 = 1 →
      locallyFiniteGroup (Subgroup.centralizer ({t} : Set G))) →
    locallyFiniteGroup G