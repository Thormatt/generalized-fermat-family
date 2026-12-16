module

public import Proofs.Beal.VariableOrbitCompositeCharacter
public import Proofs.Beal.VariableOrbitJacobi
import Mathlib.Tactic

/-! # The exponent histogram for an arbitrary split Jacobi sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomLog
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeCharacter (divides)
open VariableOrbitJacobi (J)
variable {N ℓ : ℕ} [NeZero N] [hl : Fact ℓ.Prime] {r : ZMod ℓ} (hr : IsPrimitiveRoot r N)
local notation "h" => (ℓ-1)/N
local notation "U" => (ZMod N)ˣ

include hr in
theorem root (x : (ZMod ℓ)ˣ) : ∃ i : ZMod N, r^i.val=(x:ZMod ℓ)^h := by
  have e : ((x:ZMod ℓ)^h)^N=1 := by
    rw [←pow_mul,Nat.div_mul_cancel (divides hr),ZMod.pow_card_sub_one_eq_one x.ne_zero]
  obtain ⟨a,ha,w⟩ := hr.eq_pow_of_pow_eq_one e
  exact ⟨a,by rw [ZMod.val_natCast_of_lt ha,w]⟩

def log (x : ZMod ℓ) : ZMod N :=
  if hx : x=0 then 0 else (root hr (Units.mk0 x hx)).choose

theorem spec (x : ZMod ℓ) (hx : x ≠ 0) : r^(log hr x).val=x^h := by
  rw [log,dite_eq_right hx]
  exact (root hr (Units.mk0 x hx)).choose_spec

theorem one : log hr 1 = 0 := by
  apply ZMod.val_injective
  apply hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [spec hr _ one_ne_zero,one_pow,ZMod.val_zero,pow_zero]

theorem mul (x y : (ZMod ℓ)ˣ) : log hr (x*y : (ZMod ℓ)ˣ) = log hr x + log hr y := by
  apply ZMod.val_injective
  apply hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [spec hr _ (x*y).ne_zero,Units.val_mul,mul_pow,ZMod.val_add,←pow_eq_pow_mod _ hr.pow_eq_one,
    pow_add,spec hr _ x.ne_zero,spec hr _ y.ne_zero]

theorem reaches : ∃ x : (ZMod ℓ)ˣ, log hr x = 1 := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod ℓ)ˣ)
  rw [Nat.card_eq_fintype_card,ZMod.card_units] at hx
  let a := (log hr x).val
  have cop : a.Coprime N := by
    have ord : IsPrimitiveRoot ((x:ZMod ℓ)^h) N := by
      constructor
      · rw [←pow_mul,Nat.div_mul_cancel (divides hr), ZMod.pow_card_sub_one_eq_one x.ne_zero]
      intro k hk
      have hw : x^(h*k)=1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val,pow_mul,hk,Units.val_one]
      have dv := orderOf_dvd_of_pow_eq_one hw
      rw [hx] at dv
      apply Nat.dvd_of_mul_dvd_mul_left
        (Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hl.out.one_lt) (divides hr)) (NeZero.pos N))
      rwa [Nat.div_mul_cancel (divides hr)]
    rw [←spec hr _ x.ne_zero] at ord
    exact (hr.pow_iff_coprime (NeZero.pos N) _).mp ord
  have unit : IsUnit (log hr x) := by
    simpa [a] using (ZMod.isUnit_iff_coprime a N).mpr cop
  let b := (log hr x)⁻¹
  refine ⟨x^b.val,ZMod.val_injective _ (hr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)⟩
  rw [spec hr _ (x^b.val).ne_zero,Units.val_pow_eq_pow_val,pow_right_comm,
    ←spec hr _ x.ne_zero,←pow_mul,pow_eq_pow_mod _ hr.pow_eq_one,←ZMod.val_mul,
    show log hr x * b = 1 from ZMod.mul_inv_of_unit _ unit]

variable {K : Type*} [Field K] {z : K} (hz : z^N=1)

def character (hr : IsPrimitiveRoot r N) (hz : z^N=1) : MulChar (ZMod ℓ) K :=
  let Z := ((isUnit_pow_iff (NeZero.ne N) (a:=z)).mp (by rw [hz];exact isUnit_one)).unit
  MulChar.ofUnitHom
    { toFun := fun x => Z^(log hr x).val
      map_one' := by simp [one]
      map_mul' := by
        intro x y
        have a : Z^N = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val,Units.val_one]
          exact hz
        rw [mul,ZMod.val_add,←pow_eq_pow_mod _ a,pow_add] }

theorem apply (x : ZMod ℓ) (hx : x ≠ 0) :
    character hr hz x = z^(log hr x).val := by
  let y := Units.mk0 x hx
  change character hr hz (y:ZMod ℓ) = _
  rw [character,MulChar.ofUnitHom_coe]
  exact Units.val_pow_eq_pow_val _ _

def exponent (k : U) (x : ZMod ℓ) := log hr x + (k:ZMod N) * log hr (1-x)

def hist (k : U) (i : ZMod N) : ℕ :=
  ∑ x ∈ (univ \ {0,1} : Finset (ZMod ℓ)), if exponent hr k x = i then 1 else 0

theorem jacobi [Fact (1<N)] (k : U) :
    J (hist hr k) z = jacobiSum (character hr hz) (character hr hz ^ (k:ZMod N).val) := by
  rw [jacobiSum_eq_sum_sdiff,J]
  simp only [hist,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have nx : x ≠ 0 ∧ x ≠ 1 := by simpa using hx
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rw [MulChar.pow_apply' _ ((ZMod.val_ne_zero _).mpr k.ne_zero),
    apply hr hz x nx.1,apply hr hz (1-x) (sub_ne_zero.mpr nx.2.symm),exponent,
    ZMod.val_add,←pow_eq_pow_mod _ hz,pow_add,ZMod.val_mul,←pow_eq_pow_mod _ hz,
    Nat.mul_comm (k:ZMod N).val,pow_mul]

#print axioms reaches
#print axioms jacobi

end
end Proofs.Beal.VariableOrbitRoomLog
