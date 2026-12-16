module

public import Proofs.Beal.VariableOrbitJacobiAxisTest
public import Proofs.Beal.VariableOrbitRayOddExample
import Mathlib.Tactic

/-! # Vanishing of the signed orbit forces vanishing of the axis rows -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitJacobiAxisOrbit
open Finset
open VariableOrbitRayAxisLaurent (weight F)
open VariableOrbitRayAxisOrbit (vector)
open VariableOrbitRayAxisRows (row)
open VariableOrbitRayFourier (residue oddPart)
open VariableOrbitRayOrbitSum (orbit)
open VariableOrbitRayTraceProfile (Axis)
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

theorem negative (r : ℕ) (x : P) : weight r (-x)= -weight r x := by
  have flip (t : P) : F (-t)= -F t := by simp [F]
  rw [weight,weight,sum_comm]
  simp only [←sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←flip]
  congr 1
  abel

theorem twice (r d : ℕ) (v : P) :
    2 * (row p r d (q:P) v:Q) =
      ∑ i : P, oddPart q i * (vector r d (q:P) (v/i):Q) := by
  have neg (x : P) : vector r d (q:P) (-x)= -vector r d (q:P) x := by
    simp only [vector,neg_div,negative,sum_neg_distrib]
  simp only [oddPart,sub_mul,sum_sub_distrib]
  rw [← Equiv.sum_comp (Equiv.neg P)
    (fun i : P => residue q (-i) * (vector r d (q:P) (v/i):Q))]
  simp only [Equiv.neg_apply,neg_neg,div_neg,neg,Int.cast_neg,mul_neg,sum_neg_distrib,
    sub_neg_eq_add,row,Int.cast_sum,Int.cast_mul,Int.cast_natCast,residue,two_mul]

theorem identity (ne : p≠q) (r d : ℕ) (v : P) :
    2 * (row p r d (q:P) v:Q) = ∑ i : P, orbit q d i * (weight r (v/i):Q) := by
  rw [twice]
  simp only [vector,Int.cast_sum,mul_sum,orbit,sum_mul]
  rw [sum_comm,sum_comm (s:=univ)]
  refine sum_congr rfl fun h _ => ?_
  have n := pow_ne_zero h (VariableOrbitRayOddGeneral.away ne)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ ((q:P)^h) n)
    (fun i : P => oddPart q (i/(q:P)^h) * (weight r (v/i):Q))]
  simp only [Equiv.mulRight₀_apply,mul_div_cancel_right₀ _ n,div_div]

theorem obstruction {d : ℕ} (ne : p≠q) (odd : Odd q) (empty : ∀ i : P, orbit q d i=0) :
    ¬Axis p q d := by
  rintro ⟨v,h⟩
  apply h
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  apply mul_left_cancel₀ (VariableOrbitJacobiRowTest.two odd)
  simp only [identity ne,empty,zero_mul,sum_const_zero,mul_zero]

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem at23 : ¬Axis 23 3 11 :=
  obstruction (by decide) (by decide) VariableOrbitRayOddExample.twenty_three_rows

#print axioms identity
#print axioms obstruction
#print axioms at23
end
end Proofs.Beal.VariableOrbitJacobiAxisOrbit
