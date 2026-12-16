module

public import Proofs.Beal.VariableOrbitOddMomentBand
public import Proofs.Beal.VariableOrbitOddMomentRange
import Mathlib.Tactic

/-! # A tower cut with no upper bound on either factor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentTower
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset VariableOrbitOddMomentGrid VariableOrbitOddMomentCycle
open VariableOrbitOddMomentFloor (pre cuts)
open VariableOrbitOddMomentVariable (rectangle from_zero)
open VariableOrbitOddMomentRange (tower_sum)
variable {p q H a A m : ℕ} {up add : Bool} [Fact q.Prime]
local notation "L" => (q*(q-1))

theorem identity (pos : 1<q) (hp : 0<p) (hH : 0<H) (hm : 0<m)
    (cop : Nat.Coprime (m*H) p) (eq : p+(if up then 0 else 1)=q*A+(if up then 1 else 0))
    (eq' : p+(if add then 0 else 1)=H*a+(if add then 1 else 0))
    (f : ℕ → ZMod q) (period : ∀ n, pre f n = pre f (n%L))
    (bal : Balanced (pre f))
    (endpt : add=false → pre f (L-1)=0 ∧ pre f ((p-1)%L)=pre f (p%L)) :
    cuts f p (m*H*A) = tower q (pre f) up add A H a m := by
  rw [from_zero,rectangle,sum_comm,tower_sum (by omega : 0<q)]
  apply sum_congr rfl
  intro b hb
  refine Eq.trans ?_ (VariableOrbitOddMomentBand.band (pre f) pos hp bal hH hm cop
    (mem_range.mp hb) up add eq eq' (by simp [pre]) endpt)
  exact sum_congr rfl fun _ _ => period _

#print axioms identity

end
end Proofs.Beal.VariableOrbitOddMomentTower
