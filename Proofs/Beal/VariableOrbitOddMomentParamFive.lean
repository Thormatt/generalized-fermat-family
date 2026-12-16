module

public import Proofs.Beal.VariableOrbitOddMomentSmooth
import Mathlib.Tactic

/-! # Smooth parameters and the terminal check at five -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentParamFive
open VariableOrbitOddMomentCarry (span row)
open VariableOrbitOddMomentPower (Test)
open VariableOrbitOddMomentFloor (first)
open VariableOrbitOddMomentPeriod (first_reduced cut_reduced reduced)
open VariableOrbitOddMomentSmooth (Data factor)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_data (lt : 5<p) (bd : p%5=1 ∨ p%5=5-1) :
    ∃ up add A H a, Data p 5 A H a up add := by
  have op := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega))
  obtain ⟨up,A,pa,base⟩ : ∃ (up : Bool) (A : ℕ), 0<A ∧
      (if up then p=5*A+1 else p+1=5*A) := by
    rcases bd with h|h
    · exact ⟨true,p/5,by omega,by simp; omega⟩
    · exact ⟨false,p/5+1,by omega,by simp; omega⟩
  obtain ⟨add,m⟩ : ∃ add : Bool, if add then p%(5-1)=1 else p%(5-1)=5-2 := by
    by_cases e : p%(5-1)=1
    · exact ⟨true,e⟩
    · exact ⟨false,show p%(5-1)=5-2 by omega⟩
  obtain ⟨H,a,hH,ha,split,dv,co,pr,ax⟩ :=
    factor (by omega : 1<p) (by decide : 5=5 ∨ 5=7) add m
  refine ⟨up,add,A,H,a,pa,hH,ha,base,split,dv,co,pr,ax,?_,?_⟩ <;>
    cases up <;> cases add <;> simp [span] at base m ⊢ <;> omega

theorem entry19 : ∀ l d : ZMod 5, l≠0 → l≠1 → l≠ -1 →
    first (row 19 l d) 18=0 → d=0 := by
  decide +kernel

theorem entry9 : ∀ l d : ZMod 5, l≠0 → l≠1 → l≠ -1 →
    first (row 9 l d) 8=0 → d=0 := by
  decide +kernel

theorem entry11 : ∀ l d : ZMod 5, l≠0 → l≠1 → l≠ -1 →
    first (row 11 l d) 10=0 →
    (reduced (row 11 l d) 11 2=0 ∨ reduced (row 11 l d) 31 2=0) → d=0 := by
  decide +kernel

theorem terminal (lt : 5<p)
    (res : p%20=19 ∨ p%20=9 ∨ p%20=11)
    {l d : ZMod 5} (nl : l≠0) (ne : l≠1) (nm : l≠ -1)
    (test : Test p (row (p%span 5) l d)) : d=0 := by
  have f := first_reduced (by rw [show span 5=20 from rfl]; omega : 0<p%span 5) nl ne test
  rw [show span 5=20 from rfl] at f
  rcases res with e|e|e
  · rw [e] at f
    exact entry19 l d nl ne nm f
  · rw [e] at f
    exact entry9 l d nl ne nm f
  · rw [e] at f
    apply entry11 l d nl ne nm f
    have cp : Nat.Coprime 2 p := (Nat.odd_iff.mpr
      (by have := Nat.odd_iff.mp (hp.out.odd_of_ne_two (by omega)); omega : p%2=1)).coprime_two_left
    have cut (b : ℕ) (hb : p%40=b) : reduced (row 11 l d) b 2=0 := by
      have h := cut_reduced lt (by decide) nl ne test (by decide : 0<2) cp
        (show p ≡ b [MOD 2*span 5] from by rw [←hb]; exact (Nat.mod_modEq p 40).symm)
      rw [show span 5=20 from rfl,e] at h
      exact h
    by_cases h : p%40=11
    · exact Or.inl (cut 11 h)
    · exact Or.inr (cut 31 (by omega))

#print axioms exists_data
#print axioms terminal

end
end Proofs.Beal.VariableOrbitOddMomentParamFive
