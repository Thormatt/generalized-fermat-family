module

public import Proofs.Beal.VariableOrbitJacobiIntegral
import Mathlib.Tactic

/-! # A single integer table for each odd prime conductor through 47 -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiUniform
open VariableOrbitJacobiIntegral (check weights verified)
open VariableOrbitJacobiLinear (Certificate all)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

variable {q : ℕ} [hq : Fact q.Prime]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def L3 (j : ℕ) : ℤ :=
  ([0,1,-1] : List ℤ).getD j 0

theorem check3 : all (check 3 L3 1) (3-1) := by decide +kernel

theorem conductor_3 (unit : ¬q∣1) :
    Certificate q (-1:(ZMod 3)ˣ) (weights q L3 1) :=
  verified check3 unit

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def L5 (j : ℕ) : ℤ :=
  ([0,3,1,-1,-3] : List ℤ).getD j 0

theorem check5 : all (check 5 L5 10) (5-1) := by decide +kernel

theorem conductor_5 (unit : ¬q∣10) :
    Certificate q (-1:(ZMod 5)ˣ) (weights q L5 10) :=
  verified check5 unit

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

def L7 (j : ℕ) : ℤ :=
  ([0,2,1,1,-1,-1,-2] : List ℤ).getD j 0

theorem check7 : all (check 7 L7 14) (7-1) := by decide +kernel

theorem conductor_7 (unit : ¬q∣14) :
    Certificate q (-1:(ZMod 7)ˣ) (weights q L7 14) :=
  verified check7 unit

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def L11 (j : ℕ) : ℤ :=
  ([0,1,1,1,0,1,-1,0,-1,-1,-1] : List ℤ).getD j 0

theorem check11 : all (check 11 L11 22) (11-1) := by decide +kernel

theorem conductor_11 (unit : ¬q∣22) :
    Certificate q (-1:(ZMod 11)ˣ) (weights q L11 22) :=
  verified check11 unit

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

def L13 (j : ℕ) : ℤ :=
  ([0,1,0,1,1,1,0,0,-1,-1,-1,0,-1] : List ℤ).getD j 0

theorem check13 : all (check 13 L13 26) (13-1) := by decide +kernel

theorem conductor_13 (unit : ¬q∣26) :
    Certificate q (-1:(ZMod 13)ˣ) (weights q L13 26) :=
  verified check13 unit

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def L17 (j : ℕ) : ℤ :=
  ([0,0,1,1,0,1,0,1,0,0,-1,0,-1,0,-1,-1,0] : List ℤ).getD j 0

theorem check17 : all (check 17 L17 34) (17-1) := by decide +kernel

theorem conductor_17 (unit : ¬q∣34) :
    Certificate q (-1:(ZMod 17)ˣ) (weights q L17 34) :=
  verified check17 unit

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

def L19 (j : ℕ) : ℤ :=
  ([0,0,0,1,1,1,0,1,0,0,0,0,-1,0,-1,-1,-1,0,0] : List ℤ).getD j 0

theorem check19 : all (check 19 L19 38) (19-1) := by decide +kernel

theorem conductor_19 (unit : ¬q∣38) :
    Certificate q (-1:(ZMod 19)ˣ) (weights q L19 38) :=
  verified check19 unit

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def L23 (j : ℕ) : ℤ :=
  ([0,1,1,1,1,2,1,2,1,1,-1,2,-2,1,-1,-1,-2,-1,-2,-1,-1,-1,-1] : List ℤ).getD j 0

theorem check23 : all (check 23 L23 138) (23-1) := by decide +kernel

theorem conductor_23 (unit : ¬q∣138) :
    Certificate q (-1:(ZMod 23)ˣ) (weights q L23 138) :=
  verified check23 unit

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def L29 (j : ℕ) : ℤ :=
  ([0,0,1,1,0,1,0,1,1,1,0,1,0,1,0,0,-1,0,-1,0,-1,-1,-1,0,-1,0,-1,-1,0] : List ℤ).getD j 0

theorem check29 : all (check 29 L29 116) (29-1) := by decide +kernel

theorem conductor_29 (unit : ¬q∣116) :
    Certificate q (-1:(ZMod 29)ˣ) (weights q L29 116) :=
  verified check29 unit

local instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def L31 (j : ℕ) : ℤ :=
  ([0,1,1,2,1,4,2,7,1,4,4,5,2,5,-2,-1,1,2,-5,-2,-5,-4,-4,-1,-7,-2,-4,-1,-2,-1,-1] : List ℤ).getD j 0

theorem check31 : all (check 31 L31 558) (31-1) := by decide +kernel

theorem conductor_31 (unit : ¬q∣558) :
    Certificate q (-1:(ZMod 31)ˣ) (weights q L31 558) :=
  verified check31 unit

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

def L37 (j : ℕ) : ℤ :=
  ([0,5,-1,2,15,9,7,17,-3,23,13,18,6,16,4,11,8,10,-12,12,-10,-8,-11,-4,-16,-6,-18,-13,-23,3,-17,-7,-9,-15,-2,1,-5] : List ℤ).getD j 0

theorem check37 : all (check 37 L37 2738) (37-1) := by decide +kernel

theorem conductor_37 (unit : ¬q∣2738) :
    Certificate q (-1:(ZMod 37)ˣ) (weights q L37 2738) :=
  verified check37 unit

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

def L41 (j : ℕ) : ℤ :=
  ([0,0,2,1,0,5,3,4,4,3,0,6,2,3,1,2,0,5,0,4,-1,1,-4,0,-5,0,-2,-1,-3,-2,-6,0,-3,-4,-4,-3,-5,0,-1,-2,0] : List ℤ).getD j 0

theorem check41 : all (check 41 L41 902) (41-1) := by decide +kernel

theorem conductor_41 (unit : ¬q∣902) :
    Certificate q (-1:(ZMod 41)ˣ) (weights q L41 902) :=
  verified check41 unit

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

def L43 (j : ℕ) : ℤ :=
  ([0,26,-15,43,33,34,32,58,54,63,94,110,14,88,-1,40,50,67,-12,73,-38,31,-31,38,-73,12,-67,-50,-40,1,-88,-14,-110,-94,-63,-54,-58,-32,-34,-33,-43,15,-26] : List ℤ).getD j 0

theorem check43 : all (check 43 L43 18146) (43-1) := by decide +kernel

theorem conductor_43 (unit : ¬q∣18146) :
    Certificate q (-1:(ZMod 43)ˣ) (weights q L43 18146) :=
  verified check43 unit

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

def L47 (j : ℕ) : ℤ :=
  ([0,1,91,116,-59,199,131,216,191,251,39,214,106,244,196,149,6,341,-94,234,74,36,14,84,-84,-14,-36,-74,-234,94,-341,-6,-149,-196,-244,-106,-214,-39,-251,-191,-216,-131,-199,59,-116,-91,-1] : List ℤ).getD j 0

theorem check47 : all (check 47 L47 65330) (47-1) := by decide +kernel

theorem conductor_47 (unit : ¬q∣65330) :
    Certificate q (-1:(ZMod 47)ˣ) (weights q L47 65330) :=
  verified check47 unit

theorem for23 (odd : Odd q) (different : q≠23) (extra : q≠3) :
    Certificate q (-1:(ZMod 23)ˣ) (weights q L23 138) := by
  apply conductor_23
  have two : q≠2 := by obtain ⟨k,e⟩ := odd;omega
  rw [show 138=2*3*23 from rfl,hq.out.dvd_mul,hq.out.dvd_mul,
    Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 23)]
  exact not_or.mpr ⟨not_or.mpr ⟨two,extra⟩,different⟩

#print axioms check3
#print axioms conductor_3
#print axioms check5
#print axioms conductor_5
#print axioms check7
#print axioms conductor_7
#print axioms check11
#print axioms conductor_11
#print axioms check13
#print axioms conductor_13
#print axioms check17
#print axioms conductor_17
#print axioms check19
#print axioms conductor_19
#print axioms check23
#print axioms conductor_23
#print axioms check29
#print axioms conductor_29
#print axioms check31
#print axioms conductor_31
#print axioms check37
#print axioms conductor_37
#print axioms check41
#print axioms conductor_41
#print axioms check43
#print axioms conductor_43
#print axioms check47
#print axioms conductor_47
#print axioms for23
end
end Proofs.Beal.VariableOrbitJacobiUniform
