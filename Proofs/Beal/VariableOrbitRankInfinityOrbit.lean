module

public import Proofs.Beal.VariableOrbitRankInfinityTangent
import Mathlib.Tactic

/-! # The common cross ratio and the four ordered readings -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityOrbit
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ)
open VariableOrbitRankInfinityDistinct (J L C Labels)
open VariableOrbitRankInfinityFour (Point Four)
open VariableOrbitRankInfinityResidue (tangent)
open VariableOrbitRankCross (cross klein)
open VariableOrbitRankInfinityPoint (scale)
variable {K : Type*} [Field K] {p q g : ℕ} {w D S N : K}

def X (o : Bool) (t : Fin 4) (w : K) := ![w,J o w,w^4,L o w] t
def Y (o : Bool) (t : Fin 4) (w : K) := ![J o w,w,L o w,w^4] t
def Z (o : Bool) (t : Fin 4) (w : K) := ![w^4,L o w,w,J o w] t
def V (o : Bool) (t : Fin 4) (w : K) := ![L o w,w^4,J o w,w] t

variable (o : Bool) (t : Fin 4)
local notation "x" => X o t w
local notation "j" => Y o t w
local notation "k" => Z o t w
local notation "l" => V o t w

theorem ratio (w : K) :
    C o w=cross (δ (X o t w)) (δ (Y o t w)) (δ (Z o t w)) (δ (V o t w)) := by
  obtain ⟨a,b,c⟩ := klein (δ w) (δ (J o w)) (δ (w^4)) (δ (L o w))
  fin_cases t
  · rfl
  · exact a.symm
  · exact b.symm
  · exact c.symm

theorem labels (s : Labels p w (J o w) (w^4) (L o w)) : Labels p x j k l := by
  fin_cases t
  · exact s
  · exact ⟨s.jj,s.xx,s.ll,s.kk,s.ja.symm,s.jl.symm,s.jk.symm,s.la.symm,s.ka.symm,s.lk.symm⟩
  · exact ⟨s.kk,s.ll,s.xx,s.jj,s.lk,s.ka.symm,s.jk,s.la,s.jl.symm,s.ja⟩
  · exact ⟨s.ll,s.kk,s.jj,s.xx,s.lk.symm,s.jl,s.la.symm,s.jk.symm,s.ka,s.ja.symm⟩

theorem point (s : Four g q D S (C o w) w (J o w) (w^4) (L o w)) :
    Point g q D S (C o w) x j k l := by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩ := s
  fin_cases t
  · exact a
  · exact b
  · exact c
  · exact d

variable [Fact p.Prime]
open VariableOrbitRankKlein (orbit)
open VariableOrbitRayOrbitSum (phase)

def r (p : ℕ) (o : Bool) : ZMod p := if o then 12 else 3
def s (p : ℕ) (o : Bool) : ZMod p := if o then 3 else 12

theorem value (hw : IsPrimitiveRoot w p) (big : 32<p) :
    2*tangent D N (C o w) x j k =
      2*(N/D*(2*C o w-1)/scale (C o w))*
        orbit (VariableOrbitRankOrbit.tangent w) (1:ZMod p) (r p o) 4 (s p o) t := by
  obtain ⟨one,three,four,twelve⟩ := VariableOrbitRankInfinityTangent.directions big w
  have ej : phase w (r p o)=J o w := by cases o;exact three;exact twelve
  have el : phase w (s p o)=L o w := by cases o;exact twelve;exact three
  have v := VariableOrbitRankInfinityTangent.value (D:=D) (N:=N) (C:=C o w) hw
  have a := v 1 (r p o) 4
  have b := v (r p o) 1 (s p o)
  have c := v 4 (s p o) 1
  have d := v (s p o) 4 (r p o)
  simp only [one,ej,four,el] at a b c d
  rw [mul_assoc]
  fin_cases t
  · exact congrArg (2 * ·) a
  · exact congrArg (2 * ·) b
  · exact congrArg (2 * ·) c
  · exact congrArg (2 * ·) d

#print axioms ratio
#print axioms labels
#print axioms point
#print axioms value

end
end Proofs.Beal.VariableOrbitRankInfinityOrbit
