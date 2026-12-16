module

public import Proofs.Beal.VariableOrbitReverseOrbit
public import Proofs.Beal.VariableOrbitReverseEndpoints
import Mathlib.Tactic

/-! # An odd primitive-root numerator gives both endpoints in a full real progression -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitReverseAxis
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitJacobiAxisNumerator (numerator)
open VariableOrbitReverseRange (limit)
open VariableOrbitJacobiInfinite (Pass)
variable {p q k : ℕ} [Fact p.Prime]
local notation "P" => ZMod p

def Active (a : P) : Prop :=
  IsUnit a ∧ Odd (orderOf a) ∧ 2*orderOf a=p-1 ∧ Odd (numerator (orderOf a) a 1)

def height (a : P) : ℕ := (numerator (orderOf a) a 1).natAbs

theorem axis [Fact q.Prime] {a : P} (active : Active a) (cls : (q:P)=a)
    (lt : p<q) (gt : height a < q) :
    VariableOrbitJacobiAxisFold.score q (orderOf (q:P)) (1:P) ≠ 0 := by
  have o := active.2.2.2
  have nz : numerator (orderOf a) a 1 ≠ 0 := by rw [Int.odd_iff] at o;omega
  rw [Ne,VariableOrbitJacobiAxisFixed.detects lt.ne rfl,cls,Int.natCast_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr nz) gt

theorem endpoints [Fact q.Prime] {a : P} (large : 2<p) (pos : 1≤k)
    (high : limit p k<q) (active : Active a) (cls : (q:P)=a) (gt : height a < q) :
    Pass p q := by
  have lt := (VariableOrbitReverseBase.fixed large pos high).1
  exact VariableOrbitReverseEndpoints.endpoints large pos high (by rw [cls];exact active.2.1)
    ⟨1,axis active cls lt gt⟩

#print axioms axis
#print axioms endpoints

end
end Proofs.Beal.VariableOrbitReverseAxis
