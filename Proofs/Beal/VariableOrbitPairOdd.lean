module

public import Proofs.Beal.VariableOrbitPairApprox
public import Proofs.Beal.VariableOrbitPairSlices
public import Proofs.Beal.VariableOrbitPairSparse
import Mathlib.Tactic

/-! # The exact odd-order fraction with a prescribed valuation of p minus one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitPairOdd
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Filter Finset
open scoped Classical Topology
open VariableOrbitNearRoot (u large lower scale)
open VariableOrbitPairResidue (spread)
open VariableOrbitPlaneBox (space primes)
open VariableOrbitBridgeVariance (V)
open VariableOrbitPairUnique (products squares)
variable {X v K M N s r : ℕ} {P Q : Finset ℕ}
set_option maxHeartbeats 2200000
open VariableOrbitPairExceptional (Regular)
open VariableOrbitMassPairs (Good)
variable [NeZero M] [NeZero N]
open VariableOrbitPairRatio (share)
open VariableOrbitPairUniform (Sample)
open VariableOrbitPairSparse (OddOrder)
variable {a p d : ℕ}

theorem extract (pos : 0<a) (cls : p ≡ 1+2^a [MOD 2^(a+1)]) :
    ∃ d : ℕ, 0<d ∧ Odd d ∧ p-1 = 2^a*d := by
  have big : 1<2^a := one_lt_pow₀ (by decide) pos.ne'
  have e : p%(2^(a+1)) = 1+2^a :=
    Eq.trans cls (Nat.mod_eq_of_lt (by rw [pow_succ];omega))
  have sum := Nat.mod_add_div p (2^(a+1))
  rw [e,pow_succ] at sum
  refine ⟨2*(p/(2^a*2))+1,by omega,⟨_,rfl⟩,?_⟩
  rw [mul_add,←mul_assoc]
  omega

theorem one [hp : Fact p.Prime] (pr : ∀ q ∈ Q, q.Prime) (big : 2≤v)
    (size : v^32≤X) (many : X≤v*Q.card) (sel : Sample X v Q p)
    (pos : 0<a) (cls : p ≡ 1+2^a [MOD 2^(a+1)]) :
    |(#{q ∈ Q | OddOrder p q}:ℝ) - (1/(2:ℝ)^a)*Q.card| ≤ 2*Q.card/(v:ℝ)^4 := by
  obtain ⟨d,dp,od,eq⟩ := extract pos cls
  have b := VariableOrbitPairApprox.odd Q pr big size many sel.1 dp
    (by rw [eq];exact dvd_mul_left _ _) od ⟨a,eq⟩
  have ratio : (d:ℝ) * ((Q.card:ℝ) / ((p-1:ℕ):ℝ)) = (1/(2:ℝ)^a)*Q.card := by
    rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  have same : {q ∈ Q | OddOrder p q} = {q ∈ Q | Odd (orderOf ((q:ℕ):ZMod p))} := by
    ext q
    exact mem_filter.trans ((and_congr_right fun _ =>
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨hp,h⟩⟩).trans mem_filter.symm)
  rwa [same,←ratio]

theorem bound (left : s.Coprime M) (right : r.Coprime N) (pos : 0<a)
    (dv : 2^(a+1) ∣ M) (cls : s ≡ 1+2^a [MOD 2^(a+1)]) :
    Tendsto (share M N s r OddOrder) atTop (𝓝 (1/(2:ℝ)^a)) := by
  have lim : Tendsto (fun X => 3/(u 32 X:ℝ)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (large 32 (by decide))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [VariableOrbitPairUniform.classes 32 (by decide) left right] with X h
  obtain ⟨big,low,lp,lq,few⟩ := h
  rw [Real.norm_eq_abs]
  refine VariableOrbitPairSlices.bound OddOrder _ (by positivity)
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    (by omega) low lp lq few ?_
  intro p hp sel
  obtain ⟨pr,_,c⟩ := VariableOrbitPlaneBox.mem.mp hp
  let _ : Fact p.Prime := ⟨pr⟩
  exact one (fun q hq => (VariableOrbitPlaneBox.mem.mp hq).1) (by omega) low lq sel pos
    ((Nat.ModEq.of_dvd dv c).trans cls)

#print axioms extract
#print axioms bound

end
end Proofs.Beal.VariableOrbitPairOdd
