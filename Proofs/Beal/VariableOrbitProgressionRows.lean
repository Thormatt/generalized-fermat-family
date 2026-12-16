module

public import Proofs.Beal.VariableOrbitProgressionCut
public import Proofs.Beal.VariableOrbitProgressionSum
public import Proofs.Beal.VariableOrbitProgressionConvolution
import Mathlib.Tactic

/-! # Closed mixed rows for all even interior weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProgressionRows
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Finset
open VariableOrbitCompositeProjection (pair crt row)
open VariableOrbitCompositeMixed (lower mem)
variable {p q t : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ

open VariableOrbitProgressionConvolution (B coeff_pack)
open VariableOrbitProgressionSum (opposite constant)
open VariableOrbitCompositeNatural (power)

theorem formula (h : p≠q) (cls : (p:Q)= -1) (odd : Odd q)
    (lo : 1<t) (hi : t<q-1) (ev : Even t) (i : U) :
    (row h t i:Q) = (B p q t).coeff i := by
  have pos : 0 < q-1-t := by omega
  have lt : q-1-t < q-1 := by omega
  have even : Even (q-1-t) := by
    obtain ⟨k,hk⟩ := odd
    obtain ⟨u,hu⟩ := ev
    exact ⟨k-u,by omega⟩
  let a := (i:P).val%q
  have size : a<q := Nat.mod_lt _ hq.out.pos
  have single (b : V) : (((((b⁻¹:V):Q)^t).val):Q)=(b:Q)^(q-1-t) := by
    rw [power hi.le,ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val]
  simp only [row,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,single,
    VariableOrbitProgressionCut.split h cls,sum_sub_distrib,sum_add_distrib]
  rw [VariableOrbitProgressionSum.one size,opposite size even,constant _ pos lt,
    sub_zero,←two_mul,B,coeff_pack]

#print axioms formula

end
end Proofs.Beal.VariableOrbitProgressionRows
