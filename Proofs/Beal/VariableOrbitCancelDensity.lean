module

public import Proofs.Beal.VariableOrbitCancelHigh
public import Proofs.Beal.VariableOrbitCancelUniform
import Mathlib.Tactic

/-! # Visibility for almost all prime pairs in any two fixed reduced progressions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCancelDensity
noncomputable section

open Filter Finset
open scoped Classical Topology
open VariableOrbitPlaneBox (primes space)
open VariableOrbitNearRoot (u large scale)
set_option maxHeartbeats 1500000

theorem bound {M N s r : ℕ} [NeZero M] [NeZero N]
    (left : s.Coprime M) (right : r.Coprime N) :
    Tendsto (fun X => (#{x ∈ space M N s r X | ¬ Pass x.1 x.2}:ℝ) /
      (space M N s r X).card) atTop (𝓝 0) := by
  let K : ℕ := 32
  have kp : 0<K := by decide
  have lim : Tendsto (fun X => 3/(u K X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (large K kp))
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ lim
  filter_upwards [scale K kp,(large K kp).eventually (eventually_ge_atTop 2),
    (large K kp).eventually (VariableOrbitNearDivisors.power (2*K)),
    VariableOrbitPlaneBox.all K kp left,VariableOrbitPlaneBox.all K kp right,
    eventually_gt_atTop 0] with X sc big few lc rc xp
  have h := VariableOrbitCancelHigh.rate (X:=X) (v:=u K X)
    (primes M s X) (primes N r X)
    (fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩)
    (fun _ _ gt hi => VariableOrbitCancelUniform.bound gt hi (by omega) _)
    big sc.1 (fun d hd => few d (by have := sc.2; omega))
    (fun _ m => let a := VariableOrbitPlaneBox.mem.mp m; ⟨a.1,a.2.1⟩) lc rc
  have lp : 0 < (primes M s X).card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at lc
    omega
  have rp : 0 < (primes N r X).card := Nat.pos_of_ne_zero fun e => by
    rw [e,mul_zero] at rc
    omega
  have total : 0 < (space M N s r X).card := by rw [space,card_product];positivity
  apply (div_le_div_iff₀ (by exact_mod_cast total) (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast h

#print axioms bound

end
end Proofs.Beal.VariableOrbitCancelDensity
