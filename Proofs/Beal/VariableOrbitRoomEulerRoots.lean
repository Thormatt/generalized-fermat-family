module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-! # The union of the prescribed power-one residue classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEulerRoots
open Finset
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

def roots (J : Finset ℕ) (r : ℕ) := (range r).filter fun a => ∃ j ∈ J, a^j ≡ 1 [MOD r]

variable {r j a q : ℕ} {J : Finset ℕ}

theorem member (pr : r.Prime) (pos : 0<q) :
    q%r ∈ roots J r ↔ ∃ j ∈ J, r ∣ q^j-1 := by
  rw [roots,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ pr.pos)]
  constructor
  · rintro ⟨i,m,e⟩
    refine ⟨i,m,(Nat.modEq_iff_dvd' (show 1≤q^i from pow_pos pos i)).mp ?_⟩
    exact e.symm.trans ((Nat.mod_modEq q r).pow i)
  rintro ⟨i,m,d⟩
  exact ⟨i,m,((Nat.mod_modEq q r).pow i).trans
    ((Nat.modEq_iff_dvd' (show 1≤q^i from pow_pos pos i)).mpr d).symm⟩

theorem lt (h : a ∈ roots J r) : a<r :=
  mem_range.mp (mem_filter.mp h).1

theorem cop (pr : r.Prime) (jp : ∀ i ∈ J, 0 < i) (h : a ∈ roots J r) :
    a.Coprime r := by
  let _ : Fact r.Prime := ⟨pr⟩
  obtain ⟨i,m,e⟩ := (mem_filter.mp h).2
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at e
  apply (ZMod.isUnit_iff_coprime _ _).mp
  apply isUnit_iff_ne_zero.mpr
  intro zero
  rw [zero,zero_pow (jp i m).ne'] at e
  exact zero_ne_one e

theorem single (pr : r.Prime) (jp : 0<j) :
    (roots {j} r).card = Nat.gcd j (r-1) := by
  let _ : Fact r.Prime := ⟨pr⟩
  let S := (powMonoidHom j : (ZMod r)ˣ →* (ZMod r)ˣ).ker
  let f (x : S) := (x.val : ZMod r).val
  have inj : Function.Injective f := fun _ _ eq =>
    Subtype.ext (Units.ext (ZMod.val_injective _ eq))
  have eq : roots {j} r = univ.image f := by
    ext a
    constructor
    · intro h
      have ca := cop pr (by simpa using jp : ∀ i ∈ ({j} : Finset ℕ), 0 < i) h
      let u := ZMod.unitOfCoprime a ca
      have hu : (u : ZMod r) = (a : ZMod r) := rfl
      have hj : a^j ≡ 1 [MOD r] := by simpa using (mem_filter.mp h).2
      rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at hj
      have um : u ∈ S := by
        change u^j=1
        apply Units.ext
        rw [Units.val_pow_eq_pow_val,hu,hj,Units.val_one]
      refine mem_image.mpr ⟨⟨u,um⟩,mem_univ _,?_⟩
      change (u : ZMod r).val = a
      rw [hu,ZMod.val_natCast,Nat.mod_eq_of_lt (lt h)]
    intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have e : x.val ^ j = 1 := x.property
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),j,mem_singleton_self _,?_⟩
    unfold f
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,ZMod.natCast_zmod_val,
      ←Units.val_pow_eq_pow_val,e,Units.val_one]
  rw [eq,card_image_of_injective _ inj,card_univ,←Nat.card_eq_fintype_card]
  unfold S
  rw [IsCyclic.card_powMonoidHom_ker,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
    Nat.totient_prime pr,Nat.gcd_comm]

theorem card_le (pr : r.Prime) (jp : ∀ i ∈ J, 0 < i) :
    (roots J r).card ≤ ∑ i ∈ J, i := by
  have sub : roots J r ⊆ J.biUnion (fun i => roots {i} r) := by
    intro a ha
    obtain ⟨m,i,hi,e⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨m,i,mem_singleton_self _,e⟩⟩
  refine (card_le_card sub).trans ((card_biUnion_le).trans (sum_le_sum fun i hi => ?_))
  rw [single pr (jp i hi)]
  exact Nat.le_of_dvd (jp i hi) (Nat.gcd_dvd_left _ _)

#print axioms member
#print axioms cop
#print axioms single
#print axioms card_le

end Proofs.Beal.VariableOrbitRoomEulerRoots
