module

public import Proofs.Beal.VariableOrbitOddDeepDivisor
import all Proofs.Beal.VariableOrbitOddDeepDivisor
import Mathlib.Tactic

/-! # A half-residue factor with cofactor congruent to two -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddDeepExtra
open VariableOrbitOddDeepDivisor (M)
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {q : ℕ} [hq : Fact q.Prime]

theorem build (hl : 3<q) {C : ℕ} (pos : 0<C) (res : C%(q-1)=1) :
    ∃ h B : ℕ, (q-1)*M q*C=h*B ∧ q-1∣h ∧ B%(q-1)=2 ∧ (h:ZMod q)*2=1 := by
  obtain ⟨C,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have two : (2:ZMod q)≠0 := by
    rw [←Nat.cast_two,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let x := (2:ZMod q)⁻¹+1
  have nx : x≠1 := fun e => inv_ne_zero two (add_eq_right.mp e)
  have hm : x.val ∈ (range q).erase 1 := by
    refine mem_erase.mpr ⟨?_,mem_range.mpr (ZMod.val_lt x)⟩
    intro e
    apply nx
    simpa using congrArg (fun a : ℕ => (a:ZMod q)) e
  obtain ⟨B,eq,v⟩ := VariableOrbitOddDeepDivisor.factor hl res x.val hm
  refine ⟨(q-1)*(1+(q-1)*x.val),2*B,by rw [eq];ring,dvd_mul_right _ _,?_,?_⟩
  · rw [Nat.mul_mod,v,mul_one,Nat.mod_eq_of_lt (by omega : 2<q-1),
      Nat.mod_eq_of_lt (by omega : 2<q-1)]
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hq.out.one_le,
    Nat.cast_one,ZMod.natCast_self,ZMod.natCast_zmod_val]
  unfold x
  linear_combination inv_mul_cancel₀ two

#print axioms build

end
end Proofs.Beal.VariableOrbitOddDeepExtra
