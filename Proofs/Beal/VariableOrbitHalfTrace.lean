module

public import Proofs.Beal.VariableOrbitHalfAdmissible
public import Proofs.Beal.VariableOrbitSafeTrace
public import Proofs.Beal.VariableOrbitProgressionScore
import Mathlib.Tactic

/-! # A single nonsquare forces a nonzero trace on the half-order progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitHalfTrace
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitChainAdmissible (small M)
open VariableOrbitHalfAdmissible (P equation residues)
open VariableOrbitHalfCRT (Classes)
open VariableOrbitSafeTrace (moment)
variable {q b ℓ : ℕ} [hq : Fact q.Prime] [hl : Fact ℓ.Prime] {u : ZMod ℓ}

omit hq in
theorem propagate (lo : ℓ<q) (s : Classes q ℓ b u) (n : ℕ) :
    Classes q ℓ (P q b n) u := by
  have e := equation s.1 q n
  refine ⟨?_,?_,?_,?_⟩
  · have v := s.1
    rw [e, M,show 16*q^2*q.factorial*n=16*(q^2*q.factorial*n) by ring]
    omega
  · have d : q-1 ∣ M q := dvd_mul_of_dvd_right
      (Nat.dvd_factorial (by have := hl.out.two_le;omega) (Nat.sub_le _ _)) _
    rw [e,add_right_comm]
    exact dvd_add s.2.1 (dvd_mul_of_dvd_left d _)
  · rw [residues s.1 q n (small ℓ hl.out lo.le),s.2.2.1]
  intro i pr lt ne
  rw [residues s.1 q n (small i pr lt.le),s.2.2.2 i pr lt ne]

theorem trace (large : 7≤q) (lo : ℓ<q) (hi : q<2*ℓ)
    (ns : quadraticChar (ZMod ℓ) u= -1)
    {p : ℕ} [Fact p.Prime] (gt : q<p) (s : Classes q ℓ p u) : moment p q≠0 := by
  have v := s.1
  have mod : p%4=3 := by omega
  have odd : Odd (p/2) := ⟨p/4,by omega⟩
  apply (VariableOrbitSafeTrace.criterion (show p=2*(p/2)+1 by omega) odd gt).mp
  apply VariableOrbitProgressionScore.visible (by omega) mod odd hl.out.pos lo
  apply VariableOrbitPrimeSigns.extend hi
  · rw [VariableOrbitPrimeSigns.flip mod (by omega),legendreSym,Int.cast_neg,
      Int.cast_natCast,s.2.2.1,ns]
  intro i pr lt ne
  by_cases two : i=2
  · subst i
    exact VariableOrbitPrimeSigns.two v
  let _ : Fact i.Prime := ⟨pr⟩
  rw [VariableOrbitPrimeSigns.flip mod two,legendreSym,Int.cast_neg,Int.cast_natCast,
    s.2.2.2 i pr lt ne,map_one]

#print axioms propagate
#print axioms trace

end
end Proofs.Beal.VariableOrbitHalfTrace
