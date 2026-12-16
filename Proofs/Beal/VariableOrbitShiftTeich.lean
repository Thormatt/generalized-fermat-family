module

public import Proofs.Beal.VariableOrbitClassGlobal
import Mathlib.Tactic

/-! # The weighted prime-conductor Jacobi identity kills the reflected character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftTeich
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableClassAction Finset
open VariableOrbitRaySlopeCharacter (aut)
variable {q : ℕ} [hq : Fact q.Prime] {G : Type*} [CommGroup G]
variable {B : Type*} [Field B] [NumberField B] [IsCMField B]
    [IsCyclotomicExtension {q} ℚ B] {z : B}
local notation "U" => (ZMod q)ˣ
local notation "Cl" => ClassGroup (𝓞 B)

theorem trivial (hz : IsPrimitiveRoot z q) (large : 2<q) (χ : Cl →* G)
    (kill : ∀ C, χ C ^ q=1)
    (eig : ∀ i : U, ∀ C, χ (action B (aut B i) C)=χ C^(i:ZMod q).val)
    (C : Cl) : χ C=1 := by
  have w := congrArg χ (VariableOrbitClassGlobal.weighted hz large C)
  rw [map_prod,map_one] at w
  have e : χ C ^ (q-1)=1 := by
    rw [←w]
    calc
      _ = ∏ _ : U, χ C := by rw [prod_const,card_univ,ZMod.card_units]
      _ = _ := by
        refine prod_congr rfl fun i _ => ?_
        rw [map_pow,eig,←pow_mul]
        have eq : ((i⁻¹:U):ZMod q).val * (i:ZMod q).val ≡ 1 [MOD q] := by
          rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
            ZMod.natCast_zmod_val,Units.inv_mul,Nat.cast_one]
        exact (show (χ C)^(((i⁻¹:U):ZMod q).val * (i:ZMod q).val) = χ C from
          (pow_eq_pow_of_modEq eq (kill C)).trans (pow_one _)).symm
  have f := kill C
  exact (show (χ C)^(q-1+1)=χ C by rw [pow_succ,e,one_mul]).symm.trans
    (by rw [Nat.sub_add_cancel hq.out.one_le,f])

#print axioms trivial

end
end Proofs.Beal.VariableOrbitShiftTeich
