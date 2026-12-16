module

public import Proofs.Beal.VariableOrbitSumChain
import Mathlib.Tactic

/-! # One or two scalar constraints on a detected signed sum -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSumCoefficients
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {I : Type*} {q : ℕ} [Fact q.Prime]

def score (x : I → ZMod q) : List (I × ℤ) → ZMod q
  | [] => 0
  | (i,c)::u => x i*c + score x u

def det (x y : I → ZMod q) (i j : I) := x i*y j-x j*y i

def pair (x : I → ZMod q) (i j : I) : List (I × ℤ) :=
  [(j,(x i).val),(i,-((x j).val:ℤ))]

def triple (x y : I → ZMod q) (i j k : I) : List (I × ℤ) :=
  [(i,(det x y j k).val),(j,(det x y k i).val),(k,(det x y i j).val)]

def volume (x y z : I → ZMod q) (i j k : I) :=
  z i * det x y j k + z j * det x y k i + z k * det x y i j

theorem pair_score (x y : I → ZMod q) (i j : I) : score y (pair x i j)=det x y i j := by
  simp only [pair,score,Int.cast_natCast,Int.cast_neg,ZMod.natCast_zmod_val,det]
  ring

theorem triple_score (x y z : I → ZMod q) (i j k : I) :
    score z (triple x y i j k) = volume x y z i j k := by
  simp only [triple,score,Int.cast_natCast,ZMod.natCast_zmod_val,volume]
  ring

theorem one (x z : I → ZMod q) {i j : I} (nz : det x z i j ≠ 0) :
    score x (pair x i j)=0 ∧ score z (pair x i j)≠0 := by
  rw [pair_score,pair_score]
  exact ⟨by unfold det;ring,nz⟩

theorem two (x y z : I → ZMod q) {i j k : I} (nz : volume x y z i j k ≠ 0) :
    score x (triple x y i j k)=0 ∧ score y (triple x y i j k)=0 ∧
      score z (triple x y i j k)≠0 := by
  rw [triple_score,triple_score,triple_score]
  exact ⟨by unfold volume det;ring,by unfold volume det;ring,nz⟩

theorem linear (x y : I → ZMod q) (a b : ZMod q) (u : List (I × ℤ)) :
    score (fun i => a*x i+b*y i) u = a*score x u + b*score y u := by
  induction u with
  | nil => simp [score]
  | cons t u ih =>
    obtain ⟨i,c⟩ := t
    simp only [score,ih]
    ring

#print axioms one
#print axioms two
#print axioms linear

end
end Proofs.Beal.VariableOrbitSumCoefficients
