module

public import Proofs.Beal.VariableOrbitRankIdeal
public import Proofs.Beal.VariableOrbitRankInvolutions
import Mathlib.Tactic

/-! # Elimination of the simultaneous unit kernel

A signed class represented by a unit is fixed by complex conjugation.
The two imposed signs force that same conjugation to invert the class.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankUnit
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
open VariableAwayFields (j xi_primitive)
open VariableOrbitRankInvolutions (τ θ_xi conjugation power_conjugation)
open VariableOrbitRankIdeal (Represents)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "θ" => j E h
local notation "J" => powerMap q (RingEquiv.toRingHom (j E h))
local notation "T" => powerMap q (RingEquiv.toRingHom (τ E h))

theorem trivial {c : PowerClasses q E} (neg : J c = c⁻¹) (pos : T c = c)
    (u : (𝓞 E)ˣ) (rep : c = powerClass q (asUnit E u)) : c = 1 := by
  let _ : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have real : powerMap q (conjugation E h).toRingHom c = c := by
    rw [VariableOrbitRayEvenUnit.relative θ neg u rep]
    exact relative_conjugate θ (xi_primitive E h) (θ_xi E h)
      (hp.out.odd_of_ne_two (ne_of_gt h.odd))
      ((Nat.coprime_primes hq.out hp.out).mpr h.ne) _
  rw [power_conjugation,pos,neg] at real
  have sqr := eq_inv_iff_mul_eq_one.mp real.symm
  exact (VariableOrbitAdmissible.halves c).symm.trans (by rw [sqr,one_pow])

theorem equal {a b : PowerClasses q E} {C D : ClassGroup (𝓞 E)}
    (ra : Represents a C) (rb : Represents b D)
    (na : J a = a⁻¹) (nb : J b = b⁻¹) (fa : T a = a) (fb : T b = b)
    (e : C = D) : a = b := by
  obtain ⟨u,rep⟩ := (ra.div rb).unit (div_eq_one.mpr e)
  apply div_eq_one.mp
  exact trivial E h (by rw [_root_.map_div,na,nb]; exact (_root_.map_div (invMonoidHom (α:=PowerClasses q E)) a b).symm)
    (by rw [_root_.map_div,fa,fb]) u rep

#print axioms trivial
#print axioms equal

end
end Proofs.Beal.VariableOrbitRankUnit
