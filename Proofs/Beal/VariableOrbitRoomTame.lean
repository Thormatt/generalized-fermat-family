module

public import Proofs.Beal.VariableOrbitRankInvolutions
public import Proofs.Beal.VariableOrbitRayTraceBranch
public import Proofs.Beal.VariableOrbitWittInclude
import Mathlib.Tactic

/-! # The tame inversion across finite residue extensions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomTame
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open NumberField VariableAmbient VariableWitt
open VariableAwayAssembly (f f_z f_xi)
open VariableAwayFields (product_primitive z xi z_primitive xi_primitive)
open VariableOrbitRankInvolutions (τ τ_z τ_xi)
open VariableOrbitWittAction (power power_root power_Z)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitWittInclude (ext)

section Local
variable (q : ℕ) [hq : Fact q.Prime] (K : Type) [Field K] [Finite K] [CharP K q]

theorem cop : (q-1).Coprime q := by
  have := hq.out.one_lt
  exact (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by omega : 0 < q-1) (by omega))).symm

def invRoot : T q K →+* T q K := power q K (q-1) (cop q)

theorem root : invRoot q K (ξ q K) = (ξ q K)⁻¹ := by
  rw [invRoot,power_root]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ, Nat.sub_add_cancel hq.out.pos, (ξ_primitive q K).pow_eq_one]

theorem teich (w : K) : invRoot q K (Z q w) = Z q w :=
  power_Z q K (q-1) (cop q) w

variable {K} {M : Type} [Field M] [Finite M] [CharP M q]

theorem natural (i : K →+* M) (x : T q K) :
    invRoot q M (ext q i x) = ext q i (invRoot q K x) :=
  (VariableOrbitWittInclude.natural q i (q-1) (cop q) x).symm
end Local

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K} (hw : IsPrimitiveRoot w p)

theorem compat (d : (ZMod p)ˣ) (x : E) :
    small E h hw d (τ E h x) = invRoot q K (small E h hw d x) := by
  let a := (small E h hw d).comp (τ E h).toRingHom
  let b := (invRoot q K).comp (small E h hw d)
  have hr := product_primitive E h (z_primitive E h) (xi_primitive E h)
  have eq : a.toRatAlgHom = b.toRatAlgHom := by
    apply (hr.powerBasis ℚ).algHom_ext
    rw [hr.powerBasis_gen ℚ]
    change small E h hw d (τ E h (z E h * xi E h)) =
      invRoot q K (small E h hw d (z E h * xi E h))
    unfold small
    rw [map_mul, τ_z, τ_xi, map_mul, map_inv₀, map_mul, f_z, f_xi, map_mul, teich, root]
  exact DFunLike.congr_fun eq x

#print axioms root
#print axioms natural
#print axioms compat

end
end Proofs.Beal.VariableOrbitRoomTame
