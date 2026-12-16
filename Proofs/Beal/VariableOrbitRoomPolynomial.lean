module

public import Proofs.Beal.VariableOrbitRoomJet
public import Proofs.Beal.VariableOrbitRoomProject
import Mathlib.Tactic

/-! # A projected integral polynomial with a nonconstant Frobenius quotient -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomPolynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open NumberField VariableCover VariableLocalization VariableAmbient
open VariableAwayFields (z xi z_primitive xi_primitive j j_z j_xi)
open VariableOrbitRankInvolutions (τ τ_z τ_xi)
open VariableOrbitRoomProject (project)
open VariableOrbitRoomEval (pair Test)
open VariableOrbitRoomSingle (Moved)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitProjectZero (Virtual)
open VariableExclusion (powerClass)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayOrbitSum (phase)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 8500

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K : Type} [Field K] [Finite K] [CharP K q] {w : K} (hw : IsPrimitiveRoot w p)
    (u : Eˣ) (F : ℤ[X])

omit [NumberField E] in
private theorem pred {n : ℕ} [NeZero n] {r : E} (hr : IsPrimitiveRoot r n) :
    r⁻¹=r^(n-1) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ,Nat.sub_add_cancel (NeZero.pos n),hr.pow_eq_one]

theorem quotient (evaluation : (u:E)=aeval (z E h * xi E h) F) :
    (project E h u:E) = pair q F (z E h) (xi E h) /
      pair q F (z E h ^ (p-1)) (xi E h) := by
  have e (s : E ≃+* E) (r : E) : s (aeval r F) = aeval (s r) F :=
    VariableOrbitRoomEval.eval_map s.toRingHom F r
  rw [VariableOrbitRoomProject.project_val,VariableOrbitRoomProject.top_val,
    VariableOrbitRoomProject.bottom_val,evaluation]
  simp only [e,_root_.map_mul,τ_z,τ_xi,j_z E h (z_primitive E h).pow_eq_one,
    j_xi E h (xi_primitive E h).pow_eq_one,_root_.map_pow,
    pred E (z_primitive E h),pred E (xi_primitive E h),pair]

theorem value (evaluation : (u:E)=aeval (z E h * xi E h) F) :
    small E h hw 1 (project E h u:E)=VariableOrbitRoomJet.value p q F w := by
  have one : phase w (1:ZMod p)=w := by
    let _ : Fact (1<p) := ⟨hp.out.one_lt⟩
    rw [phase,ZMod.val_one,pow_one]
  have left : small E h hw 1 (z E h) = Z q w := by
    rw [small,VariableAwayAssembly.f_z,Units.val_one,one]
  have right : small E h hw 1 (xi E h) = ξ q K := VariableAwayAssembly.f_xi ..
  rw [quotient E h u F evaluation,map_div₀,VariableOrbitRoomEval.pair_map,
    VariableOrbitRoomEval.pair_map,_root_.map_pow,left,right]
  rfl

theorem moved (a : Preliminary p q) (evaluation : (u:E)=aeval (z E a.h * xi E a.h) F)
    (virt : Virtual q (powerClass q u)) (test : Test p q F w) :
    Moved E a hw := by
  refine ⟨powerClass q (project E a.h u),VariableOrbitRoomProject.mem E a.h u virt,1,?_⟩
  exact VariableOrbitRoomJet.moved test
    (Units.map (small E a.h hw 1).toMonoidHom (project E a.h u))
    (value E a.h hw u F evaluation)

#print axioms quotient
#print axioms value
#print axioms moved

end
end Proofs.Beal.VariableOrbitRoomPolynomial
