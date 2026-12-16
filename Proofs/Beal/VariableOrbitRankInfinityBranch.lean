module

public import Proofs.Beal.VariableOrbitRankInfinityWitt
public import Proofs.Beal.VariableOrbitWittInclude
public import Proofs.Beal.VariableOrbitRankPoint
import Mathlib.Tactic

/-! # A small Witt disk for every unit branch value -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityBranch
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableWitt VariableAmbient VariableSplitLocal
open VariableOrbitRankInfinityReduction (Red UnitsLift)
open VariableOrbitRankInfinityPoint (scale beta)
open VariableOrbitWittInclude (ext integer)
variable {q : ℕ} [hq : Fact q.Prime]
    {K M : Type*} [Field K] [Finite K] [CharP K q] [Field M] [Finite M] [CharP M q]
local notation "π" => ρ q K
local notation "ι" => incl q K
local notation "π'" => ρ q M
local notation "ι'" => incl q M
variable {F : T q K} {C : K} {b : W q K}
set_option maxHeartbeats 2400000

theorem residue (g : ℕ) (two : (2:K)≠0) (a : C≠0) (d : 1-C≠0) (t : 2*C-1≠0)
    (r : Red π ι F C) : Red π ι (beta g F) (beta g C) := by
  have u : UnitsLift π := VariableOrbitRankInfinityWitt.units
  exact ((VariableOrbitRankInfinityResidue.scale_red u r a d).pow (g+1)).div
    (Red.two.mul ((Red.two.mul r).sub Red.one)) u (mul_ne_zero two t)

theorem exists_digit (nb : π b≠0) :
    ∃ γ e : W q K, π γ≠0 ∧ b=γ^q*(1+q*e) := by
  obtain ⟨c,hc⟩ := (Finite.surjective_of_injective (frobenius K q).injective) (π b)
  change c^q=π b at hc
  obtain ⟨γ,hγ⟩ := onto q K c
  have nz : π γ≠0 := by
    rw [hγ]
    intro z
    rw [z,zero_pow hq.out.ne_zero] at hc
    exact nb hc.symm
  have hd : (q:W q K) ∣ b-γ^q := by
    apply (kernel q K _).mp
    rw [map_sub,map_pow,hγ,hc,sub_self]
  have hu : IsUnit γ := WittVector.isUnit_of_coeff_zero_ne_zero _ nz
  obtain ⟨t,ht⟩ := hd
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (hu.pow q)
  refine ⟨γ,t*z,nz,?_⟩
  linear_combination ht - q*t*hz

theorem disk (nb : π b≠0) : ∃ (x : W q K) (A : Disk q π x (b^2)), A.β=b := by
  obtain ⟨γ,e,nz,eh⟩ := exists_digit nb
  exact ⟨-γ^2,⟨onto q K,kernel q K,γ,b,e,nz,rfl,rfl,eh⟩,rfl⟩

variable (i : K →+* M) {x d : W q K} (A : Disk q (ρ q K) x d)
local notation "I" => WittVector.map i

def extend : Disk q π' (I x) (I d) where
  onto := onto q M
  kernel := kernel q M
  γ := I A.γ
  β := I A.β
  E := I A.E
  nonzero := (map_ne_zero i).mpr A.nonzero
  origin := (congrArg I A.origin).trans (by rw [map_neg,map_pow])
  square := (congrArg I A.square).trans (by rw [map_pow])
  digit := (congrArg I A.digit).trans
    (by rw [map_mul,map_pow,map_add,map_one,map_mul,map_natCast])

#print axioms residue
#print axioms exists_digit
#print axioms disk
#print axioms extend

end
end Proofs.Beal.VariableOrbitRankInfinityBranch
