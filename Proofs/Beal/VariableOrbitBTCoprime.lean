module

public import Proofs.Beal.VariableOrbitBTShared
public import Proofs.Beal.VariableOrbitPairJoint
import Mathlib.Tactic

/-! # From exact order to exact order with the coprimality constraint -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBTCoprime
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8500

open Finset

open scoped Classical
open VariableOrbitBTPhi (cost)
open VariableOrbitPairJoint (Distributed)

def Good (p q : ℕ) : Prop :=
  ∃ _ : Fact p.Prime, Odd (orderOf (q:ZMod p)) ∧
    2*orderOf (q:ZMod p) = p-1 ∧ Nat.gcd (p-1) (q-1) = 2

variable {Q : Finset ℕ} {p d q v : ℕ}

theorem good (pp : p.Prime) (shape : p-1=2*d) (od : Odd d)
    (odd : Odd q) (order : orderOf (q:ZMod p) = d)
    (cop : d.Coprime (q-1)) : Good p q := by
  have dv : 2 ∣ q-1 := by
    obtain ⟨k,eq⟩ := odd
    exact ⟨k,by omega⟩
  refine ⟨⟨pp⟩,order.symm ▸ od,by rw [order,shape],?_⟩
  rw [shape,mul_comm 2 d]
  exact Nat.gcd_mul_of_coprime_of_dvd cop dv

theorem lower (pp : p.Prime) (odd : ∀ q ∈ Q, Odd q)
    (shape : p-1=2*d) (od : Odd d) (dist : Distributed v Q p) :
    (1-cost d)*(Q.card:ℝ)/2 - 2*Q.card/(v:ℝ)^3 ≤
      (#{q ∈ Q | Good p q}:ℝ) + #{q ∈ Q | ¬d.Coprime (q-1)} := by
  have pos : 0<d := by have := pp.one_lt; omega
  have sub : {q ∈ Q | orderOf ((q:ℕ):ZMod p) = d} ⊆
      {q ∈ Q | Good p q} ∪ {q ∈ Q | ¬d.Coprime (q-1)} := by
    intro q hq
    obtain ⟨mem,ex⟩ := mem_filter.mp hq
    by_cases co : d.Coprime (q-1)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,good pp shape od (odd q mem) ex co⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,co⟩)
  obtain ⟨_,all⟩ := dist
  have est := (abs_le.mp (all d (by rw [shape]; exact dvd_mul_left ..))).1
  have cmp : (1-cost d)*(Q.card:ℝ)/2 ≤
      (d.totient:ℝ) * (Q.card/((p-1:ℕ):ℝ)) := by
    rw [shape,Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ ((d.totient:ℝ)/d)*Q.card/2 := by
        gcongr
        exact VariableOrbitBTPhi.bound pos
      _ = _ := by field_simp
  have size := (card_le_card sub).trans (card_union_le _ _)
  have real : (#{q ∈ Q | orderOf ((q:ℕ):ZMod p) = d}:ℝ) ≤
      (#{q ∈ Q | Good p q}:ℝ) + #{q ∈ Q | ¬d.Coprime (q-1)} := by exact_mod_cast size
  linarith

#print axioms good
#print axioms lower

end
end Proofs.Beal.VariableOrbitBTCoprime
