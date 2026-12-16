module

public import Proofs.Beal.VariableOrbitJacobiAxisDenominator
public import Proofs.Beal.VariableOrbitJacobiAxisRows
import Mathlib.Tactic

/-! # Exact axis and simultaneous trace criteria at all odd prime conductors through 47 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisClassify
open VariableOrbitJacobiAxisRows
open VariableOrbitJacobiAxisDenominator (primes certificate)
open VariableOrbitRayTraceProfile (Axis Infinity)
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p

theorem table (large : 2<p) (small : p≤47) :
    VariableOrbitJacobiAxisChecked.check p (if p=11 then [3] else []) := by
  rcases primes large small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row3
  · exact row5
  · exact row7
  · exact row11
  · exact row13
  · exact row17
  · exact row19
  · exact row23
  · exact row29
  · exact row31
  · exact row37
  · exact row41
  · exact row43
  · exact row47

theorem necessary (ne : p≠q) (ord : orderOf (q:P)=d) (ok : Axis p q d) :
    Odd d ∧ (p=11 → q≠3) ∧ (p=23 → q≠3) := by
  refine ⟨Nat.not_even_iff_odd.mp ?_,?_,?_⟩
  · intro ev
    exact VariableOrbitJacobiAxisTest.invisible ne ord
      (VariableOrbitJacobiAxisFold.even ev) ok
  · rintro rfl rfl
    rw [Nat.cast_ofNat,VariableOrbitRayOddExample.order_eleven] at ord
    rw [←ord] at ok
    exact at11 ok
  · rintro rfl rfl
    rw [Nat.cast_ofNat,VariableOrbitRayOddExample.order_twenty_three] at ord
    rw [←ord] at ok
    exact VariableOrbitJacobiAxisOrbit.at23 ok

theorem sufficient (large : 2<p) (small : p≤47) (ne : p≠q) (odd : Odd q)
    (ord : orderOf (q:P)=d) (hd : Odd d) (e : p=11 → q≠3) (f : p=23 → q≠3) :
    Axis p q d ∧ Infinity p q d := by
  obtain ⟨W,test⟩ := certificate large small ne odd ord hd f
  have good : q ∉ (if p=11 then [3] else []) := by
    split
    · simpa using e ‹p=11›
    · simp
  exact ⟨VariableOrbitJacobiAxisChecked.axis (table large small) large ne odd good ord hd test,
    VariableOrbitJacobiInfinity.conjugation large odd hd ord test⟩

theorem criterion (large : 2<p) (small : p≤47) (ne : p≠q) (odd : Odd q)
    (ord : orderOf (q:P)=d) :
    Axis p q d ↔ Odd d ∧ (p=11 → q≠3) ∧ (p=23 → q≠3) :=
  ⟨necessary ne ord,fun ⟨h,e,f⟩ => (sufficient large small ne odd ord h e f).1⟩

theorem joint (large : 2<p) (small : p≤47) (ne : p≠q) (odd : Odd q)
    (ord : orderOf (q:P)=d) :
    Axis p q d ∧ Infinity p q d ↔ Odd d ∧ (p=11 → q≠3) ∧ (p=23 → q≠3) :=
  ⟨fun h => necessary ne ord h.1,fun ⟨h,e,f⟩ => sufficient large small ne odd ord h e f⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem conductor_7 (ne : 7≠q) (odd : Odd q) (ord : orderOf (q:ZMod 7)=d) :
    Axis 7 q d ↔ Odd d := by
  simpa using criterion (by decide) (by decide) ne odd ord

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem conductor_11 (ne : 11≠q) (odd : Odd q) (ord : orderOf (q:ZMod 11)=d) :
    Axis 11 q d ↔ Odd d ∧ q≠3 := by
  simpa using criterion (by decide) (by decide) ne odd ord

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem conductor_13 (ne : 13≠q) (odd : Odd q) (ord : orderOf (q:ZMod 13)=d) :
    Axis 13 q d ↔ Odd d := by
  simpa using criterion (by decide) (by decide) ne odd ord

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem conductor_17 (ne : 17≠q) (odd : Odd q) (ord : orderOf (q:ZMod 17)=d) :
    Axis 17 q d ↔ Odd d := by
  simpa using criterion (by decide) (by decide) ne odd ord

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem conductor_23 (ne : 23≠q) (odd : Odd q) (ord : orderOf (q:ZMod 23)=d) :
    Axis 23 q d ↔ Odd d ∧ q≠3 := by
  simpa using criterion (by decide) (by decide) ne odd ord

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

theorem conductor_29 (ne : 29≠q) (odd : Odd q) (ord : orderOf (q:ZMod 29)=d) :
    Axis 29 q d ↔ Odd d := by
  simpa using criterion (by decide) (by decide) ne odd ord

#print axioms necessary
#print axioms sufficient
#print axioms criterion
#print axioms joint
#print axioms conductor_7
#print axioms conductor_11
#print axioms conductor_13
#print axioms conductor_17
#print axioms conductor_23
#print axioms conductor_29
end
end Proofs.Beal.VariableOrbitJacobiAxisClassify
