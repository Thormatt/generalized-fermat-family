module

public import Proofs.Beal.VariableOrbitLastCriterion
public import Proofs.Beal.VariableOrbitBadCoordinate
import Mathlib.Tactic

/-! # The eigenline kernel may always be taken literally -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayKernel
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitAffineEnd (On AtEnd)
open VariableOrbitLastDescent (Kernel)
variable {I C : Type*} [CommGroup C] {H : I → Type*} [∀ v, CommGroup (H v)]
    {q g : ℕ} [hq : Fact q.Prime] (σ : C →* C) (adm : C → Prop)
    (loc : ∀ v, C →* H v) (t : ∀ v, H v)

def Line (q g : ℕ) (w : ℕ) (x : C) : Prop :=
  1 ≤ w ∧ w ≤ q-1 ∧ adm x ∧ x≠1 ∧ (∀ v, On (t v) (loc v x)) ∧ σ x=x^(g^w:ℕ)

theorem all (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) (tor : ∀ x : C, x^q=1) :
    Kernel q g σ adm loc t (Line σ adm loc t q g) := by
  intro x hx nx places n low
  let w := q-1-n%(q-1)
  have wn : 1≤w := Nat.sub_pos_of_lt (Nat.mod_lt _ (Nat.sub_pos_of_lt hq.out.one_lt))
  have le : w≤q-1 := Nat.sub_le _ _
  have inv : (g:ZMod q)^n*((g^w:ℕ):ZMod q)=1 := by
    rw [Nat.cast_pow,←pow_add,gen.pow_eq_one_iff_dvd]
    have lt := Nat.mod_lt n (Nat.sub_pos_of_lt hq.out.one_lt)
    exact ⟨n/(q-1)+1,by
      rw [Nat.mul_add,Nat.mul_one]
      have e := Nat.mod_add_div n (q-1)
      dsimp [w]
      omega⟩
  have eig := (VariableOrbitBadCoordinate.inverse (tor x) (tor (σ x)) inv).mp low
  exact ⟨w,x,1,wn,le,⟨wn,le,hx,nx,places,eig⟩,eig,(pow_one x).symm⟩

#print axioms all

end
end Proofs.Beal.VariableOrbitRayKernel
