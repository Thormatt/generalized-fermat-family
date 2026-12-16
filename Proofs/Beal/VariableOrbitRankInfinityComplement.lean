module

public import Proofs.Beal.VariableOrbitRankInfinityFactor
public import Proofs.Beal.VariableOrbitRankInfinityWeight
import Mathlib.Tactic

/-! # The two contributions to the cross-ratio digit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityComplement
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 7400

open VariableAmbient VariableWitt
open VariableOrbitRankProduct (δ)
open VariableOrbitRankCross (cross complement)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinityFactor (At edge)
open VariableOrbitRankInfinityWeight (digit weight)
open VariableOrbitRankInfinityTest (Test)
open VariableOrbitRayShiftDigit (D delta)

variable {q : ℕ} [hq : Fact q.Prime] {K : Type*} [Field K] [Finite K] [CharP K q]
local notation "π" => ρ q K
local notation "ι" => incl q K

theorem pair {x j k l : T q K} {u v r s t y : K}
    (lk : At (l-k) u) (ja : At (j-x) v)
    (jk : At (j-k) r) (la : At (l-x) s)
    (jl : At (j-l) t) (ka : At (k-x) y) :
    At (cross x j k l) ((u+v)-(r+s)) ∧
    At (1-cross x j k l) ((t+y)-(r+s)) := by
  rw [complement _ _ _ _ (sub_ne_zero.mp jk.ne) (sub_ne_zero.mp la.ne)]
  exact ⟨(lk.mul ja).div (jk.mul la),(jl.mul ka).div (jk.mul la)⟩

variable {p : ℕ} [hp : Fact p.Prime] {w : K} (hw : IsPrimitiveRoot w p)
    (odd : Odd q) (big : 32<p)
include hw odd big

theorem both (o : Bool) :
    ∃ a b : K, At (C o (Z q w)) a ∧ At (1-C o (Z q w)) b ∧ a+b=digit q o w := by
  have e₁ := edge (q:=q) hw (j:=1) (i:=3) (by decide) (by omega)
  have e₂ := edge (q:=q) hw (j:=1) (i:=4) (by decide) (by omega)
  have e₃ := edge (q:=q) hw (j:=1) (i:=12) (by decide) (by omega)
  have e₄ := edge (q:=q) hw (j:=3) (i:=4) (by decide) (by omega)
  have e₅ := edge (q:=q) hw (j:=3) (i:=12) (by decide) (by omega)
  have e₆ := edge (q:=q) hw (j:=4) (i:=12) (by decide) (by omega)
  rw [pow_one] at e₁ e₂ e₃
  cases o
  · obtain ⟨a,b⟩ := pair (e₆.flip odd) (e₁.flip odd) e₄ (e₃.flip odd) e₅ (e₂.flip odd)
    exact ⟨_,_,a,b,rfl⟩
  · obtain ⟨a,b⟩ := pair e₄ (e₃.flip odd) (e₆.flip odd) (e₁.flip odd) (e₅.flip odd) (e₂.flip odd)
    exact ⟨_,_,a,b,rfl⟩

theorem test_iff (o : Bool) : Test q o w ↔ digit q o w ≠ 0 := by
  obtain ⟨a,b,h,k,e⟩ := both hw odd big o
  obtain ⟨u,hu,nu,du⟩ := h.mul k
  rw [e,D] at du
  have unique (c : W q K) (hc : ι c=C o (Z q w)) : c*(1-c)=u :=
    incl_injective q K (by rw [map_mul,map_sub,map_one,hc,hu])
  constructor
  · rintro ⟨c,hc,nc⟩
    rw [unique c hc] at nc
    rw [←du]
    exact div_ne_zero nc (pow_ne_zero _ nu)
  · intro nz
    obtain ⟨c,hc,_⟩ := h
    refine ⟨c,hc,?_⟩
    rw [unique c hc]
    intro z
    rw [z,zero_div] at du
    exact nz du.symm

#print axioms pair
#print axioms both
#print axioms test_iff

end
end Proofs.Beal.VariableOrbitRankInfinityComplement
