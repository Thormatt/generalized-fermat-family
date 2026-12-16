module

public import Proofs.Beal.VariableOrbitRoomRecover
public import Proofs.Beal.VariableOrbitRoomNorm
import Mathlib.Tactic

/-! # The integral correlation identity for every split Jacobi histogram -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCorrelation
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomLog (hist)
open VariableOrbitJacobi (J shift)
open Finset
variable {N ℓ : ℕ} [NeZero N]

def offset (N ℓ : ℕ) := (ℓ-1)/N*(ℓ-4)
def goal (ℓ : ℕ) (d : ZMod N) : ℕ := offset N ℓ + if d=0 then ℓ else 0

theorem flat (z : ℂ) :
    J (goal (N:=N) ℓ) z = (offset N ℓ:ℂ) * ∑ i : ZMod N, z^i.val + ℓ := by
  simp only [J,goal,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,sum_add_distrib,
    ←Finset.mul_sum]
  simp

omit [NeZero N] in
theorem calc_offset (large : 2<N) (dv : N ∣ ℓ-1) (hl : 1<ℓ) :
    (offset N ℓ:ℂ) * (N:ℂ) + ℓ = ((ℓ:ℂ)-2)^2 := by
  have big := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) dv
  have eq : offset N ℓ * N = (ℓ-1)*(ℓ-4) := by
    rw [offset,mul_right_comm,Nat.div_mul_cancel dv]
  rw [←Nat.cast_mul,eq,Nat.cast_mul,Nat.cast_sub (by omega : 4≤ℓ),
    Nat.cast_sub hl.le,Nat.cast_one,Nat.cast_ofNat]
  ring

variable [Fact (1<N)] [hl : Fact ℓ.Prime] {r : ZMod ℓ}
    (hr : IsPrimitiveRoot r N) (k : (ZMod N)ˣ) (hk : IsUnit ((k:ZMod N)+1))
include hk

theorem vector (large : 2<N) :
    (fun d : ZMod N => ∑ i, hist hr k (d+i)*hist hr k i) = goal ℓ := by
  apply VariableOrbitRoomRecover.equal (by omega)
  intro z hz
  have nz : z ≠ 0 := fun e => by rw [e,zero_pow (NeZero.ne N)] at hz;exact zero_ne_one hz
  rw [flat]
  have eq := shift hz (mul_inv_cancel₀ nz) (fun i => (hist hr k i:ℂ)) (fun i => (hist hr k i:ℂ))
  simp only [←Nat.cast_mul,←Nat.cast_sum] at eq
  change J (hist hr k) z * J (hist hr k) z⁻¹ = J _ z at eq
  rw [←eq]
  by_cases ez : z=1
  · subst z
    rw [inv_one,VariableOrbitRoomNorm.total,←sq]
    simp only [one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    exact (calc_offset large (VariableOrbitCompositeCharacter.divides hr) hl.out.one_lt).symm
  rw [VariableOrbitRoomNorm.norm hr hz k hk ez,VariableOrbitRoomInverse.zero
    (by omega : 1<N) hz (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ez)),mul_zero,zero_add]

theorem correlation (large : 2<N) (d : ZMod N) :
    (∑ i, hist hr k (d+i)*hist hr k i) = offset N ℓ + if d=0 then ℓ else 0 :=
  congrFun (vector hr k hk large) d

#print axioms correlation

end
end Proofs.Beal.VariableOrbitRoomCorrelation
