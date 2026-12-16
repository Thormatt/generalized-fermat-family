module

public import Proofs.Beal.VariableOrbitOddMomentSmooth
import Mathlib.Tactic

/-! # Smooth parameters and the terminal check at seven -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentParamSeven
open VariableOrbitOddMomentCarry (span row)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentFloor (first)
open VariableOrbitOddMomentPeriod (first_reduced cut_reduced reduced)
open VariableOrbitOddMomentSmooth (Data factor)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_data (lt : 7<p) (bd : p%7=1 ∨ p%7=7-1) :
    ∃ up add A H a, Data p 7 A H a up add := by
  have op := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  have cp : ¬3∣p := by
    intro h
    have t := hp.out.eq_one_or_self_of_dvd _ h
    omega
  obtain ⟨up,A,pa,base⟩ : ∃ (up : Bool) (A : ℕ), 0<A ∧
      (if up then p=7*A+1 else p+1=7*A) := by
    rcases bd with h|h
    · exact ⟨true,p/7,by omega,by simp; omega⟩
    · exact ⟨false,p/7+1,by omega,by simp; omega⟩
  obtain ⟨add,m⟩ : ∃ add : Bool, if add then p%(7-1)=1 else p%(7-1)=7-2 := by
    by_cases e : p%(7-1)=1
    · exact ⟨true,e⟩
    · exact ⟨false,show p%(7-1)=7-2 by omega⟩
  obtain ⟨H,a,hH,ha,split,dv,co,pr,ax⟩ :=
    factor (by omega : 1<p) (by decide : 7=5 ∨ 7=7) add m
  refine ⟨up,add,A,H,a,pa,hH,ha,base,split,dv,co,pr,ax,?_,?_⟩ <;>
    cases up <;> cases add <;> simp [span] at base m ⊢ <;> omega

theorem entry41 : ∀ l d : ZMod 7, l≠0 → l≠1 → l≠ -1 →
    first (row 41 l d) 40=0 → d=0 := by
  decide +kernel

theorem entry13 : ∀ l d : ZMod 7, l≠0 → l≠1 → l≠ -1 →
    first (row 13 l d) 12=0 → d=0 := by
  decide +kernel

theorem entry29 : ∀ l d : ZMod 7, l≠0 → l≠1 → l≠ -1 →
    first (row 29 l d) 28=0 → d=0 := by
  decide +kernel

theorem terminal (_lt : 7<p)
    (res : p%42=41 ∨ p%42=13 ∨ p%42=29)
    {l d : ZMod 7} (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (test : Test p (row (p%span 7) l d)) : d=0 := by
  have f := first_reduced (by rw [show span 7=42 from rfl]; omega : 0<p%span 7) nl ne test
  rw [show span 7=42 from rfl] at f
  rcases res with e|e|e
  · rw [e] at f
    exact entry41 l d nl ne nm f
  · rw [e] at f
    exact entry13 l d nl ne nm f
  · rw [e] at f
    exact entry29 l d nl ne nm f

#print axioms exists_data
#print axioms terminal

end
end Proofs.Beal.VariableOrbitOddMomentParamSeven
