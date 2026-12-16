module

public import Proofs.Beal.VariableOrbitSlopeRanges
import Mathlib.Tactic

/-! # Long intervals between the three boundary residues

Write q=mp+s. The columns between 0, s and 2s mod p have constant
term counts. Two explicit choices in each ordering suffice.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSlopeLength
open VariableOrbitSlopeRanges
set_option maxHeartbeats 1300000

def Enough (p m s : ℕ) : Prop :=
  if 2*s<p then 4*m+3≤s ∨ 2*s+4*m+1≤p
  else 4*m+5+p≤2*s ∨ s+4*m+3≤p

instance (p m s : ℕ) : Decidable (Enough p m s) := by unfold Enough;infer_instance

variable {p q m s : ℕ}

theorem uniform (size : 12*m+9 ≤ p) : Enough p m s := by
  unfold Enough
  split <;> omega

theorem windows (eq : p*m+s=q) (hi : s<p) (mp : 0<m) (enough : Enough p m s) :
    ∃ a d c, Window p q a d c := by
  have one : p*(m+1)=p*m+p := by ring
  have tw : p*(2*m)=2*(p*m) := by ring
  have plus : p*(2*m+1)=2*(p*m)+p := by ring
  have both : p*(2*m+2)=2*(p*m)+2*p := by ring
  unfold Enough at enough
  split at enough
  · rcases enough with x|x
    · exact ⟨1,2*m+1,m+1,by constructor <;> omega⟩
    exact ⟨2*s+1,2*m,m,by constructor <;> omega⟩
  rcases enough with x|x
  · exact ⟨1,2*m+2,m+1,by constructor <;> omega⟩
  exact ⟨s+1,2*m+1,m,by constructor <;> omega⟩

theorem exists_window (pos : 0<p) (le : p≤q) (ok : Enough p (q/p) (q%p)) :
    ∃ a d c, Window p q a d c :=
  windows (Nat.div_add_mod q p) (Nat.mod_lt _ pos) (Nat.div_pos le pos) ok

#print axioms uniform
#print axioms windows
#print axioms exists_window

end Proofs.Beal.VariableOrbitSlopeLength
