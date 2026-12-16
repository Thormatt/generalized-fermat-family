module

public import Proofs.Beal.VariableOrbitOddMomentColumn
public import Proofs.Beal.VariableOrbitOddMomentZero
import Mathlib.Tactic

/-! # Use a periodic offset for every column including the endpoint -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentBand
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid
open VariableOrbitOddMomentCycle (Balanced)
open VariableOrbitOddMomentColumn (column)
open VariableOrbitOddMomentZero (change_x offset_zero endpoint)
variable {p q H a A m b : ℕ} (P : ℕ → ZMod q)
local notation "L" => (q*(q-1))

theorem band (pos : 1<q) (hp : 0<p) (bal : Balanced P) (hH : 0<H) (hm : 0<m)
    (cop : Nat.Coprime (m*H) p) (hb : b<m*H) (s e : Bool)
    (eq : p+(if s then 0 else 1)=q*A+(if s then 1 else 0))
    (eq' : p+(if e then 0 else 1)=H*a+(if e then 1 else 0))
    (zero : P 0=0) (endpt : e=false → P (L-1)=0 ∧ P ((p-1)%L)=P (p%L)) :
    ∑ t ∈ range A, P (p*(m*H*t+b)/(m*H*A)%L) =
      term q P s A (q*b/(m*H)) (offset q e a m (b/H) b) := by
  rw [column P pos bal (Nat.mul_pos hm hH) hb s eq]
  cases e
  · change p+1=H*a at eq'
    by_cases z : b=0
    · subst b
      simp only [mul_zero,Nat.zero_div,offset_zero pos hm]
      exact (endpoint P pos bal s eq zero (endpt rfl).1 (endpt rfl).2).symm
    rw [VariableOrbitOddMomentOffsets.down hH hm hp eq' cop (Nat.pos_of_ne_zero z) hb]
    apply change_x P pos s
    exact (Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)).symm
  change p=H*a+1 at eq'
  rw [VariableOrbitOddMomentOffsets.up hH eq']

#print axioms band

end
end Proofs.Beal.VariableOrbitOddMomentBand
