module

public import Proofs.Beal.VariableConductorGenerator
public import Proofs.Beal.VariableOrbitRayCanonical
import Mathlib.Tactic

/-! # The tame cyclotomic automorphism and its restriction to the branch field -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTame
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableAwayFields IsCyclotomicExtension.Rat
variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : Range p q) (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
open VariableConductorGenerator (crt)

include gen in
theorem coprime : g.Coprime q := by
  apply Nat.Coprime.symm
  apply hq.out.coprime_iff_not_dvd.mpr
  exact (ZMod.natCast_eq_zero_iff g q).not.mp
    (gen.ne_zero (Nat.sub_pos_of_lt hq.out.one_lt).ne')

def unit (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) : (ZMod (p*q))ˣ where
  val := (crt h).symm (1,g)
  inv := (crt h).symm (1,(g:ZMod q)⁻¹)
  val_inv := by rw [←map_mul];simp [gen.ne_zero (Nat.sub_pos_of_lt hq.out.one_lt).ne']
  inv_val := by rw [←map_mul];simp [gen.ne_zero (Nat.sub_pos_of_lt hq.out.one_lt).ne']

theorem spec :
    ((unit h gen).val.val : ZMod p) = 1 ∧ ((unit h gen).val.val : ZMod q) = g := by
  have he : crt h (((unit h gen).val.val : ℕ) : ZMod (p*q)) = (1,(g:ZMod q)) := by
    rw [ZMod.natCast_zmod_val]
    exact (crt h).apply_symm_apply _
  rw [map_natCast] at he
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

variable (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
def gal (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) : E ≃ₐ[ℚ] E :=
  (galEquivZMod (p*q) E).symm (unit h gen)
local notation "σ₀" => gal h E gen
local notation "ι₀" => algebraMap (k E h) E

theorem fix {x : E} (hx : x^p=1) : σ₀ x=x := by
  have eq : x^(p*q)=1 := by rw [pow_mul,hx,one_pow]
  rw [galEquivZMod_apply_of_pow_eq (p*q) E _ eq,gal,MulEquiv.apply_symm_apply]
  have hd : (unit h gen).val.val ≡ 1 [MOD p] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_one,(spec h gen).1]
  exact (pow_eq_pow_of_modEq hd hx).trans (pow_one _)

theorem raise {x : E} (hx : x^q=1) : σ₀ x=x^g := by
  have eq : x^(p*q)=1 := by rw [Nat.mul_comm,pow_mul,hx,one_pow]
  rw [galEquivZMod_apply_of_pow_eq (p*q) E _ eq,gal,MulEquiv.apply_symm_apply]
  exact pow_eq_pow_of_modEq (ZMod.natCast_eq_natCast_iff _ _ _ |>.mp (spec h gen).2) hx

theorem commute (x : E) : j E h (σ₀ x)=σ₀ (j E h x) := by
  have eq : sigma E h * σ₀=σ₀ * sigma E h := by
    apply (galEquivZMod (p*q) E).injective
    rw [map_mul,map_mul]
    exact mul_comm _ _
  exact DFunLike.congr_fun eq x

def delta (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) : k E h →+* k E h :=
  (((gal h E gen).toRingEquiv.toRingHom).comp ι₀).codRestrict (fixedField E h) (by
    intro x
    apply (mem_fixed E h _).mpr
    change j E h (gal h E gen (ι₀ x)) = gal h E gen (ι₀ x)
    rw [commute,fixed])

theorem delta_eq (x : k E h) : ι₀ (delta h E gen x)=σ₀ (ι₀ x) := rfl

theorem delta_r : delta h E gen (r E h)=r E h^g := by
  apply (ι₀).injective
  rw [delta_eq,map_pow]
  exact raise h gen E (xi_primitive E h).pow_eq_one

#print axioms delta_r

end
end Proofs.Beal.VariableOrbitRayTame
