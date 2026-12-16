module

public import Proofs.Beal.VariableOrbitResidueCount
public import Proofs.Beal.VariableOrbitSlopeCarry
public import Proofs.Beal.VariableOrbitUniversalScalar
import all Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Fermat digits and admissible lifts of arbitrary quadratic signs -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitResidueFermat
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitSlopeQuotient (π)
open VariableOrbitSlopeCarry (δ read)
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitResidueCount (Good)
variable {p q : ℕ} [hq : Fact q.Prime]
local notation "Q" => ZMod q
local notation "R" => ZMod (q^2)

/-- x is the prescribed negative residue of p. The second parameter
is p Q_q(p), rather than the Fermat quotient itself. -/
def lift (x d : Q) : R := ((-x).val:R)^q-(q:R)*d.val

theorem reduce (x d : Q) : π q (lift x d) = -x := by
  rw [lift,map_sub,map_mul,map_pow,map_natCast,ZMod.natCast_zmod_val,ZMod.pow_card,
    map_natCast,ZMod.natCast_self,zero_mul,sub_zero]

theorem digit (x d : Q) : δ q (lift x d) = d := by
  have eq : lift x d ^ q = ((-x).val:R)^q := by
    apply VariableSlope.pow_eq
    change π q _ = π q _
    rw [reduce,map_natCast,ZMod.natCast_zmod_val]
  have v : lift x d ^ q - lift x d = (q:R)*d.val := by rw [eq,lift];ring
  rw [read v,map_natCast,ZMod.natCast_zmod_val]

theorem unique (x : Q) : Function.Injective (lift x) := by
  intro d e h
  simpa only [digit] using congrArg (δ q) h

theorem unit {x : Q} (h : Good x) (d : Q) : IsUnit (lift x d) := by
  apply VariableSlope.unit
  change π q _ ≠ 0
  rw [reduce]
  exact neg_ne_zero.mpr h.1.1

def allowed (x : Q) : Finset Q :=
  (univ.erase 0).erase ((1+x)*(fermat 2 q:Q))

theorem mem (x d : Q) : d ∈ allowed x ↔ d≠(1+x)*(fermat 2 q:Q) ∧ d≠0 := by
  simp [allowed]

theorem count {x : Q} (h : Good x) :
    ((allowed x).image (lift x)).card = if (fermat 2 q:Q)=0 then q-1 else q-2 := by
  rw [card_image_of_injective _ (unique x),allowed]
  split
  next z =>
    rw [z,mul_zero,erase_eq_of_notMem (notMem_erase _ _),card_erase_of_mem (mem_univ _),
      card_univ,ZMod.card]
  next nz =>
    have n : 1+x≠0 := by rw [add_comm,Ne,add_eq_zero_iff_eq_neg];exact h.1.2.1
    rw [card_erase_of_mem (mem_erase.mpr ⟨mul_ne_zero n nz,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega

theorem available (large : 7≤q) {x : Q} (h : Good x) : (allowed x).Nonempty := by
  have c := count h
  have pos : 0<((allowed x).image (lift x)).card := by rw [c];split <;> omega
  exact image_nonempty.mp (card_pos.mp pos)

theorem lines {x d : Q} (h : Good x) (ok : d∈allowed x)
    (atp : (p:R)=lift x d) :
    (fermat p q:Q)≠0 ∧ ((p:Q)-1)*fermat 2 q+(p:Q)*fermat p q ≠ 0 := by
  have red : (p:Q)= -x := by rw [←map_natCast (π q),atp,reduce]
  have nonzero : (p:Q)≠0 := red ▸ neg_ne_zero.mpr h.1.1
  have cop : p.Coprime q :=
    Nat.Coprime.symm (hq.out.coprime_iff_not_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).not.mp nonzero))
  have pos : 0<p := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.cast_zero] at nonzero;contradiction)
  have e : (p:R)^q-p=(q:R)*(p*fermat p q) := by
    have eq : (p:R)^q=(p:R)^(q-1)*p := by
      rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le]
    rw [eq,VariableOrbitUniversalScalar.expansion cop pos];ring
  have a : d=(p:Q)*fermat p q := by
    have y := read e
    rw [map_mul,map_natCast,map_natCast,atp,digit] at y
    exact y
  obtain ⟨bad,nd⟩ := (mem x d).mp ok
  constructor
  · exact (mul_ne_zero_iff.mp (a ▸ nd : (p:Q)*fermat p q≠0)).2
  · rw [←a,red]
    intro z
    apply bad
    linear_combination z

#print axioms digit
#print axioms count
#print axioms available
#print axioms lines

end
end Proofs.Beal.VariableOrbitResidueFermat
