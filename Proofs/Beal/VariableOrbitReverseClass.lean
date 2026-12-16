module

public import Proofs.Beal.VariableOrbitReverseAxis
public import Proofs.Beal.VariableOrbitReverseGenerator
import Mathlib.Tactic

/-! # At least an eighth of the possible full real progressions have an odd numerator -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseClass
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset Filter
open VariableOrbitReverseAxis (Active)
open VariableOrbitReverseGenerator (indices many small order)
open VariableOrbitReverseScale (mult)
variable {p : ℕ} [Fact p.Prime]
local notation "P" => ZMod p

theorem active {s : ℕ} (mod : p%4=3) (lt : s<p) (res : s%4=2)
    (gen : orderOf (s:P)=p-1) : Active (-(s:P)) := by
  let d := (p-1)/2
  have size : 2*d=p-1 := by unfold d;omega
  have o : Odd d := ⟨p/4,by unfold d;omega⟩
  have u : (s:P)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) lt
  have per := IsPrimitiveRoot.iff_orderOf.mpr gen
  have sign : (s:P)^d= -1 :=
    (IsPrimitiveRoot.pow (by omega : 0<p-1) per (by omega : p-1=d*2)).eq_neg_one_of_two_right
  have upper : (-(s:P))^d=1 := by rw [o.neg_pow,sign,neg_neg]
  have exactOrder : orderOf (-(s:P))=d := by
    apply le_antisymm (orderOf_le_of_pow_eq_one o.pos upper)
    have back : (s:P)^(2*orderOf (-(s:P)))=1 := by
      rw [pow_mul,←neg_sq (s:P),pow_right_comm,pow_orderOf_eq_one,one_pow]
    have pos := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one upper) o.pos
    have l := orderOf_le_of_pow_eq_one (show 0<2*orderOf (-(s:P)) by omega) back
    omega
  rw [Active,exactOrder]
  exact ⟨isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr u),o,size,
    VariableOrbitReverseOrbit.odd size o exactOrder lt res rfl⟩

def residue (p : ℕ) (i : ℕ) : ZMod p := -((4*i+2:ℕ):ZMod p)

def classes (p : ℕ) [Fact p.Prime] := (indices p).image (residue p)

theorem family (mod : p%4=3) {a : P} (mem : a ∈ classes p) : Active a := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  exact active mod (small mod hi) (by omega) (order hi)

theorem count (large : 16≤p) (mod : p%4=3) (bd : 1024^3*(mult p)^6 < p-1) :
    (p-1).totient < 8*(classes p).card := by
  have inj : Set.InjOn (residue p) ↑(indices p) := by
    intro i hi j hj e
    unfold residue at e
    have h := congrArg ZMod.val (neg_injective e)
    rw [ZMod.val_natCast_of_lt (small mod hi),ZMod.val_natCast_of_lt (small mod hj)] at h
    omega
  rw [classes,card_image_of_injOn inj]
  exact many large mod bd

#print axioms active
#print axioms family
#print axioms count

end
end Proofs.Beal.VariableOrbitReverseClass
