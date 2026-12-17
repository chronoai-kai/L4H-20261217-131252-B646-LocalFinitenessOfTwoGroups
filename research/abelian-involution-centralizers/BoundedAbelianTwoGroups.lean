import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Hom.Basic

namespace BoundedAbelianTwoGroups

/-- A bound on the 2-torsion and on the exponent bounds the whole group. -/
theorem finite_and_card_le (n : ℕ) {A : Type*} [CommGroup A]
    (exponent : ∀ a : A, a ^ (2 ^ n : ℕ) = 1)
    (finiteRoots : Finite (powMonoidHom (α := A) 2).ker) :
    Finite A ∧ Nat.card A ≤ (Nat.card (powMonoidHom (α := A) 2).ker) ^ n := by
  induction n generalizing A with
  | zero =>
    have : Subsingleton A := ⟨fun a b => by
      have ha : a = 1 := by simpa using exponent a
      have hb : b = 1 := by simpa using exponent b
      rw [ha, hb]⟩
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    let f : A →* A := powMonoidHom 2
    have exponentRange (y : f.range) : y ^ (2 ^ n : ℕ) = 1 := by
      apply Subtype.ext
      obtain ⟨x, hx⟩ := y.property
      change (f x) = (y : A) at hx
      change (y : A) ^ (2 ^ n : ℕ) = 1
      rw [← hx]
      change (x ^ (2 : ℕ)) ^ (2 ^ n : ℕ) = 1
      rw [← pow_mul, mul_comm 2, ← pow_succ]
      exact exponent x
    let rootRange : (powMonoidHom (α := f.range) 2).ker → f.ker :=
      fun x => ⟨x.val.val, by
        change x.val.val ^ (2 : ℕ) = 1
        exact congrArg Subtype.val x.property⟩
    have injective : Function.Injective rootRange := by
      intro x y h
      have values : (x.val : A) = (y.val : A) :=
        congrArg (fun z : f.ker => (z : A)) h
      exact Subtype.ext (Subtype.ext values)
    have rootsFinite := Finite.of_injective rootRange injective
    obtain ⟨rangeFinite, rangeBound⟩ := ih exponentRange rootsFinite
    have rootsBound := Nat.card_le_card_of_injective rootRange injective
    refine ⟨f.finite_iff_finite_ker_range.mpr ⟨finiteRoots, rangeFinite⟩, ?_⟩
    rw [← Subgroup.card_ker_mul_card_range f, pow_succ']
    exact Nat.mul_le_mul_left _ (rangeBound.trans (Nat.pow_le_pow_left rootsBound _))

end BoundedAbelianTwoGroups

#print axioms BoundedAbelianTwoGroups.finite_and_card_le
