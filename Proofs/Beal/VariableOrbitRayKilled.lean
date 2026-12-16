module

public import Proofs.Beal.VariableOrbitRayKernel
import Mathlib.Tactic

/-! # A nontrivial tame eigenvalue forces trivial image on invariant lines -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayKilled
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitAffineEnd (On AtEnd)
open VariableOrbitLastDescent (Kernel)
variable {I C : Type*} [CommGroup C] {H : I → Type*} [∀ v, CommGroup (H v)]
    {q g : ℕ} [hq : Fact q.Prime] (σ : C →* C) (adm : C → Prop)
    (loc : ∀ v, C →* H v) (t : ∀ v, H v)
open VariableOrbitRayKernel (Line)

theorem killed (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) (large : 2<q)
    (tor : ∀ v, ∀ y : H v, y^q=1)
    (u : ∀ v, H v →* H v) (comm : ∀ v x, loc v (σ x)=u v (loc v x))
    (fix : ∀ v, u v (t v)=t v)
    {c : C} (h : Line σ adm loc t q g 1 c) (v : I) : loc v c=1 := by
  obtain ⟨_,_,_,_,places,eig⟩ := h
  obtain ⟨k,val⟩ := places v
  have e : (loc v c)^g=(loc v c)^1 := by
    rw [pow_one] at eig
    rw [pow_one,←map_pow,←eig,comm,val,map_zpow,fix]
  by_contra nz
  exact gen.ne_one (by omega) (by
    simpa using VariableSplitMulti.eigen_eq (tor v _) nz e)

#print axioms killed

end
end Proofs.Beal.VariableOrbitRayKilled
