module

public import Proofs.Beal.VariableOrbitTwinMoment
public import Proofs.Beal.VariableOrbitRoomWeighted
public import Proofs.Beal.VariableOrbitRoomDifference
import Mathlib.Tactic

/-! # Recover the weighted Jacobi digit from a periodic list of moments -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinScore
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomRoot (index)
open VariableOrbitRoomFourier (moment)
open VariableOrbitRoomWeighted (total)
open VariableOrbitRoomDifference (score)
open VariableOrbitTwinMoment (accumulate integral)
variable {p q ℓ n : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact ℓ.Prime]
    (t : Table (p*q) q ℓ) {u : ZMod q} (h : u^p=1)
    (w m : ℕ → ℕ) (wt : ∀ i : ZMod (p*q), t.weight i=w i.val)
    (mt : ∀ j : ℕ, j<p → (m j:ZMod q)=moment t.coeff ℓ n (u^j))

def eval (p q k n a : ℕ) (w m : ℕ → ℕ) :=
  accumulate (fun i => w i * ((k*i%q)^(n+1) * m ((a*(k*i))%p))) (p*q) % q

include h wt mt

theorem formula (a : ℕ) :
    (eval p q (index p q) n a w m:ZMod q) = total t n (u^a) := by
  rw [eval,total]
  apply integral
  intro i
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,wt,
    VariableOrbitCyclicProduct.reduce_cast (ZMod.natCast_self q),
    mt _ (Nat.mod_lt _ (NeZero.pos p)),←pow_eq_pow_mod _ h,←pow_mul]

theorem difference :
    score t n u =
      (eval p q (index p q) n 1 w m:ZMod q) - (eval p q (index p q) n (p-1) w m:ZMod q) := by
  rw [score,formula t h w m wt mt,formula t h w m wt mt,pow_one]

#print axioms formula
#print axioms difference

end
end Proofs.Beal.VariableOrbitTwinScore
