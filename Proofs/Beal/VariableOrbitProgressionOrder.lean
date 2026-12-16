module

public import Proofs.Beal.VariableOrbitPrimeSigns
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-! # Odd order of a right exponent at reciprocal conductor primes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem odd (hq2 : 2<q) (lt : q<p) (mod : p%4=3) (red : (p:ZMod q)= -1) :
    Odd (orderOf (q:ZMod p)) := by
  have nz : (q:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.out.pos lt
  have sym := VariableOrbitPrimeSigns.flip (l:=q) mod hq2.ne'
  have e : legendreSym p q=1 := by
    rw [sym,legendreSym,Int.cast_neg,Int.cast_natCast,red,neg_neg,map_one]
  have sq := (legendreSym.eq_one_iff' p nz).mp e
  have dv := orderOf_dvd_of_pow_eq_one ((ZMod.euler_criterion p nz).mp sq)
  have half : Odd (p/2) := ⟨p/4,by omega⟩
  exact half.of_dvd_nat dv

#print axioms odd

end
end Proofs.Beal.VariableOrbitProgressionOrder
