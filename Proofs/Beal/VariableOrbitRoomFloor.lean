module

public import Proofs.Beal.VariableOrbitRoomNull
import Mathlib.Tactic

/-! # Vanishing of translated floor sums for all CM null vectors -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomFloor
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

open Finset
open VariableAwayFields (Range exponent residue_spec)
open VariableOrbitCMKernel (kernel x)
open VariableOrbitCMFloor (t)
open VariableOrbitCMPure (s)
open VariableOrbitCMBlock (missing cheap)
open VariableOrbitCMLine (space)
open VariableOrbitRoomNull (act move two signs at_x at_s)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : Range p q) (large : 2<q)
    {v : (ZMod (p*q))ˣ → ZMod q} (hv : v ∈ space q (kernel h))
local notation "U" => (ZMod (p*q))ˣ
local notation "θ" => exponent h
local notation "F" => ZMod q

include h in
theorem distinct : (q:ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  intro d
  exact ((Nat.dvd_prime hq.out).mp d).elim hp.out.ne_one h.ne.symm

private theorem reduce (u : U) :
    (ZMod.unitsMap (dvd_mul_right p q) u : ZMod p) = ((u:ZMod (p*q)).val:ZMod p) := by
  rw [ZMod.unitsMap_val,ZMod.cast_eq_val]

include h in
theorem translate : ∃ b : U, ∀ u : U, (missing p q u : ℤ) = s p (b*u) := by
  obtain ⟨b,hb⟩ := ZMod.unitsMap_surjective (dvd_mul_right p q)
    (Units.mk0 ((q:ZMod p)⁻¹) (inv_ne_zero (distinct h)))
  refine ⟨b,fun u => ?_⟩
  have eq : ((b*u:U).val.val:ZMod p) = ((u:ZMod (p*q)).val:ZMod p) / q := by
    rw [←reduce,←reduce,map_mul,hb,Units.val_mul,Units.val_mk0,div_eq_mul_inv,mul_comm]
  rw [missing,←eq,s,ZMod.val_natCast]

include large hv

/-- Functions that only depend on the q-component contribute zero. -/
theorem invariant (f : U → ℤ) (same : ∀ u, f (θ*u) = f u) (a : U) : act v f a = 0 := by
  have eq : act v f a = -act v f a := by
    unfold act
    rw [←sum_neg_distrib]
    symm
    apply Fintype.sum_bijective (fun u => θ*u) (Group.mulLeft_bijective θ)
    intro u
    rw [same,mul_comm θ u,←mul_assoc,(signs h large hv (a*u)).2,mul_neg]
  apply mul_left_cancel₀ (two large)
  rw [mul_zero,two_mul]
  exact eq_neg_iff_add_eq_zero.mp eq

theorem at_missing (a : U) : act v (fun u => (missing p q u : ℤ)) a = 0 := by
  obtain ⟨b,hb⟩ := translate h
  simp_rw [hb]
  rw [move,at_s h large hv]

theorem at_t (a : U) : act v (t q) a = 0 := by
  let c := (((p:ℤ)-1)*((q:ℤ)-1))/2
  have eq : act v (x p q) a = -act v (t q) a +
      act v (fun u => (missing p q u : ℤ)) a - act v (fun _ => c) a := by
    simp only [act,VariableOrbitCMBlock.simplify h,cheap,c,Int.cast_sub,Int.cast_add,
      Int.cast_mul,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,zero_sub]
    simp only [sub_mul,add_mul,neg_mul,one_mul,sum_sub_distrib,sum_add_distrib,sum_neg_distrib]
  rw [at_x h large hv,at_missing h large hv,invariant h large hv (fun _ => c) (fun _ => rfl),
    add_zero,sub_zero] at eq
  exact neg_eq_zero.mp eq.symm

theorem all (a b : U) : act v (fun u => t q (b*u)) a = 0 := by
  rw [move,at_t h large hv]

#print axioms invariant
#print axioms at_t
#print axioms all

end
end Proofs.Beal.VariableOrbitRoomFloor
