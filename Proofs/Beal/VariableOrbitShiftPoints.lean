module

public import Proofs.Beal.VariableOrbitShiftDistinct
public import Proofs.Beal.VariableOrbitShiftWitt
import all Proofs.Beal.VariableRealFactor
import Mathlib.Tactic

/-! # The shifted conjugate points satisfy the same fixed axis equation -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftPoints
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableRealFactor VariableSubstitution VariableCusp
open VariableOrbitProjectAxisNormalize (t)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable {B : Type*} [Field B] [NumberField B]
  [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p)
variable {a b : ℤ} {j : ZMod p} {y : B}

local notation "δ" => (2-(v+v⁻¹))
local notation "σ" => IsCMField.complexConj B
local notation "θ" => Branch.axis.scale p q δ

def ord (q : ℕ) (a b : ℤ) (v : B) (j : ZMod p) :=
  Branch.axis.scale p q (2-(v+v⁻¹))*(1-2*t a b v j)

include hv in
theorem fixed : σ δ=δ := by
  rw [map_sub,map_ofNat,map_add,map_inv₀,conj_root hv,inv_inv,add_comm]

include hv in
theorem mirror (a b : ℤ) (j : ZMod p) :
    σ (t a b v j)=t a b v (-j) :=
  VariableOrbitProjectAxisNormalize.conjugate hv (IsCMField.complexConj B).toRingHom (conj_root hv) a b j

include hv in
omit hq in
theorem negative (a b : ℤ) (j : ZMod p) :
    σ (ord q a b v j)=ord q a b v (-j) := by
  unfold ord
  rw [map_mul,map_sub,map_one,map_mul,map_ofNat,mirror hv]
  simp only [Branch.scale,map_div₀,map_pow,map_ofNat,fixed hv]

include hv in
omit hq in
theorem paired (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    (σ y)^q=1-δ*t a b v (-j)*(1-t a b v (-j)) := by
  rw [← map_pow,eq,map_sub,map_one,map_mul,map_mul,fixed hv,mirror hv,map_sub,map_one,mirror hv]

include hv in
omit hq in
theorem curve (odd : Odd q) (eq : y^q=1-δ*t a b v j*(1-t a b v j)) :
    (δ*y)^q=(ord q a b v j)^2 - VariableSubstitution.constant δ θ := by
  have nd : δ≠0 := by
    rw [←map_D hv];exact (map_ne_zero _).mpr (D_ne_zero hv)
  have aux := axis_point odd nd (u:=(1:B)) one_ne_zero (a:=1-t a b v j) (b:=t a b v j)
    (by rw [sub_add_cancel,one_pow]) (y:=y) (by rw [eq];ring)
  simp only [one_pow,div_one,mul_one] at aux
  rw [←add_sub_cancel_right ((δ*y)^q) (VariableSubstitution.constant δ θ),Branch.scale,←aux]
  simp only [ord,Branch.scale]
  ring

#print axioms negative
#print axioms paired
#print axioms curve

end
end Proofs.Beal.VariableOrbitShiftPoints
