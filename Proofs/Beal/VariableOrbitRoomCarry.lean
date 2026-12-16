module

public import Proofs.Beal.VariableOrbitRoomFloor
import Mathlib.Tactic

/-! # The Jacobi support rows of any CM null vector -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCarry
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

open Finset
open VariableAwayFields (Range exponent residue_spec)
open VariableOrbitCMKernel (kernel)
open VariableOrbitCMFloor (t mod_mul)
open VariableOrbitCMLine (space)
open VariableOrbitRoomNull (act move lower weight cop on_unit)
open VariableOrbitRoomFloor (invariant at_t)

section Count
variable {N q : ℕ} [NeZero N] [NeZero q]
local notation "U" => (ZMod N)ˣ

def hit (k u : U) : ℤ := if lower k u = true then 1 else 0

theorem criterion (v : U → ZMod q) (k : U) (a : ZMod N) (ha : a.val.Coprime N)
    (null : ∀ b, act v (hit k) b = 0) :
    q ∣ ∑ i : ZMod N, if lower k (a*i) = true then weight v i else 0 := by
  let b := ZMod.unitOfCoprime a.val ha
  have eq : (b : ZMod N) = a := ZMod.natCast_zmod_val _
  have e := move v (hit k) 1 b
  rw [null] at e
  rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  refine Eq.trans ?_ e
  symm
  unfold act
  apply Fintype.sum_of_injective (fun u : U => (u:ZMod N)) Units.val_injective
  · intro i out
    have w : weight v i = 0 := by
      by_contra nz
      exact out ⟨ZMod.unitOfCoprime i.val (cop v i nz),ZMod.natCast_zmod_val _⟩
    simp [w]
  · intro u
    simp only [hit,Units.val_mul,eq,one_mul,Int.cast_ite,Int.cast_one,Int.cast_zero,
      ite_mul,one_mul,zero_mul,Nat.cast_ite,on_unit,ZMod.natCast_zmod_val,Nat.cast_zero]

end Count

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (h : Range p q) (large : 2<q)
    {v : (ZMod (p*q))ˣ → ZMod q} (hv : v ∈ space q (kernel h))
local notation "R" => ZMod (p*q)
local notation "U" => (ZMod (p*q))ˣ
local notation "θ" => exponent h
local notation "F" => ZMod q

/-- The only error in replacing a carry modulo pq by three floor terms
depends just on the two residues modulo q. -/
def rest (k u : U) : ℤ :=
  (p:ℤ) - if q ≤ u.val.val % q + (k*u:U).val.val % q then 1 else 0

theorem carry (k b u : U) (eq : (b:R) = (k:R)+1) :
    (p:ℤ) * hit k u = rest k u - t q u - t q (k*u) + t q (b*u) := by
  have add : ((b*u:U):R) = (u:R) + (k*u:U) := by
    rw [Units.val_mul,eq,add_mul,one_mul,add_comm,Units.val_mul]
  have step := Nat.add_div (a:=u.val.val) (b:=(k*u:U).val.val) hq.out.pos
  change (p:ℤ) * (if decide (u.val.val + (k*u:U).val.val < p*q) = true then 1 else 0) =
    _ - _ - _ + _
  simp only [decide_eq_true_eq,rest,t,add]
  by_cases low : u.val.val + (k*u:U).val.val < p*q
  · rw [ite_eq_left low,mul_one,ZMod.val_add_of_lt low]
    split_ifs at * <;> omega
  · rw [ite_eq_right low,mul_zero]
    rw [ZMod.val_add_val_of_le (le_of_not_gt low),
      Nat.add_div_of_dvd_left (dvd_mul_left q p),Nat.mul_div_cancel _ hq.out.pos] at step
    split_ifs at * <;> omega

theorem same (k u : U) : rest k (θ*u) = rest k u := by
  rw [rest,rest,mul_left_comm k θ u,mod_mul (dvd_mul_left q p) θ u (residue_spec h).2,
    mod_mul (dvd_mul_left q p) θ (k*u) (residue_spec h).2]

include large hv

theorem vanishes (k : U) (hk : IsUnit ((k:R)+1)) (a : U) :
    act v (hit k) a = 0 := by
  have nz : (p:F) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro d
    exact ((Nat.dvd_prime hp.out).mp d).elim hq.out.ne_one h.ne
  apply mul_left_cancel₀ nz
  have eq : (p:F) * act v (hit k) a =
      act v (rest k) a - act v (t q) a - act v (fun u => t q (k*u)) a +
        act v (fun u => t q (hk.unit*u)) a := by
    have step (u : U) := congrArg (Int.cast : ℤ → F) (carry k hk.unit u hk.unit_spec)
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_sub] at step
    simp only [act,mul_sum,←mul_assoc,step,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [eq,invariant h large hv _ (same h k),at_t h large hv,VariableOrbitRoomFloor.all h large hv,
    VariableOrbitRoomFloor.all h large hv,mul_zero,sub_zero,sub_zero,add_zero]

theorem rows (k : U) (hk : IsUnit ((k:R)+1)) (a : R) (ha : a.val.Coprime (p*q)) :
    q ∣ ∑ i : R, if lower k (a*i) = true then weight v i else 0 :=
  criterion v k a ha (vanishes h large hv k hk)

#print axioms carry
#print axioms vanishes
#print axioms rows

end
end Proofs.Beal.VariableOrbitRoomCarry
