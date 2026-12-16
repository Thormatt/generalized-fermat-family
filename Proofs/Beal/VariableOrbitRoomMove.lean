module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # A moved class and its translate give two independent directions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomMove
set_option maxHeartbeats 550000

variable {q d : ℕ} [hq : Fact q.Prime] {G : Type*} [CommGroup G]
    (f : G →* G) {x : G} (tors : x^q = 1) (pos : 0 < d)
    (co : d.Coprime (q-1)) (cyc : f^[d] x = x) (move : f x ≠ x)

include tors pos co cyc move

/-- A power relation on the orbit forces a scalar of order dividing
both d and q−1, hence the identity. -/
theorem independent (a : ℕ) : f x ≠ x^a := by
  intro eq
  have it (n : ℕ) : f^[n] x = x^(a^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,map_pow,eq,←pow_mul,←pow_succ']
  have live : x ≠ 1 := by
    rintro rfl
    exact move (map_one f)
  have fix : x^(a^d) = x^1 := by rw [←it,cyc,pow_one]
  have md := pow_eq_pow_iff_modEq.mp fix
  rw [orderOf_eq_prime tors live,←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at md
  have nz : (a : ZMod q) ≠ 0 := by
    intro zero
    rw [zero,zero_pow pos.ne'] at md
    exact zero_ne_one md
  have one := (pow_eq_one_iff_of_coprime co).mp ⟨md,ZMod.pow_card_sub_one_eq_one nz⟩
  have m : a ≡ 1 [MOD q] := by rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  exact move (eq.trans ((pow_eq_pow_of_modEq m tors).trans (pow_one x)))

theorem injective :
    Function.Injective (fun u : Fin q × Fin q => x^u.1.val * (f x)^u.2.val) := by
  have sep (i j k l : Fin q) (lt : l.val < j.val)
      (eq : x^i.val * (f x)^j.val = x^k.val * (f x)^l.val) : False := by
    have cut : (f x)^(j.val-l.val) = x^(q-i.val+k.val) := by
      apply mul_left_cancel (a:=x^i.val)
      apply mul_right_cancel (b:=(f x)^l.val)
      rw [mul_assoc,←pow_add,Nat.sub_add_cancel lt.le,eq,←pow_add,←Nat.add_assoc,
        Nat.add_sub_of_le i.isLt.le,pow_add,tors,one_mul]
    have cop : (j.val-l.val).Coprime q :=
      (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
        (Nat.sub_pos_of_lt lt) ((Nat.sub_le _ _).trans_lt j.isLt))).symm
    obtain ⟨m,_,hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hq.out.one_lt
    have md : (j.val-l.val)*m ≡ 1 [MOD q] :=
      hm.trans (Nat.mod_eq_of_lt hq.out.one_lt).symm
    have ann : (f x)^q = 1 := by rw [←map_pow,tors,map_one]
    apply independent f tors pos co cyc move ((q-i.val+k.val)*m)
    rw [pow_mul,←cut,←pow_mul,pow_eq_pow_of_modEq md ann,pow_one]
  rintro ⟨i,j⟩ ⟨k,l⟩ eq
  change x^i.val * (f x)^j.val = x^k.val * (f x)^l.val at eq
  rcases lt_trichotomy j.val l.val with lt | same | gt
  · exact (sep k l i j lt eq.symm).elim
  · obtain rfl := Fin.ext same
    have live : x ≠ 1 := by
      rintro rfl
      exact move (map_one f)
    have md := pow_eq_pow_iff_modEq.mp (mul_right_cancel eq)
    rw [orderOf_eq_prime tors live] at md
    have ik : i = k := Fin.ext (md.eq_of_lt_of_lt i.isLt k.isLt)
    rw [ik]
  · exact (sep i j k l gt eq).elim

#print axioms independent
#print axioms injective

end Proofs.Beal.VariableOrbitRoomMove
