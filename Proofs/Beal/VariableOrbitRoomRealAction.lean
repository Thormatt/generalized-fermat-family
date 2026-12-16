module

public import Proofs.Beal.VariableOrbitRoomRealDefect
import all Proofs.Beal.VariableOrbitRoomRealLine
import Mathlib.Tactic

/-! # A nontrivial translation on the surviving real modes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRealAction
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitProgressionConvolution (R)
open VariableOrbitBernoulliFinite (row)
open VariableOrbitUniversalAlgebra (P)
open VariableOrbitRankArithmetic (Preliminary)
open VariableOrbitRoomRealDefect (score Space vec mk)
set_option synthInstance.maxHeartbeats 200000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "F" => ZMod q
local notation "U" => (ZMod p)ˣ

/-- Multiplication on the principal ideal. Its period can be tested at its generator. -/
theorem motion {S : Type} [CommRing S] [Algebra F S] {d : ℕ} {u v : S}
    (per : u^d * v = v) (move : u*v ≠ v) :
    ∃ f : Module.End F (LinearMap.range (LinearMap.mul F S v)), f^d = 1 ∧ f ≠ 1 := by
  let I := LinearMap.range (LinearMap.mul F S v)
  have stable (x : S) (hx : x ∈ I) : (LinearMap.mul F S u) x ∈ I := by
    obtain ⟨y,rfl⟩ := hx
    exact ⟨u*y,mul_left_comm v u y⟩
  let f : Module.End F I := (LinearMap.mul F S u).restrict stable
  have iterate (x : I) (n : ℕ) : ((f^n) x).val = u^n * x.val := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ']
      change u * ((f^n) x).val = u * u^n * x.val
      rw [ih,mul_assoc]
  refine ⟨f,?_,?_⟩
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ((f^d) x).val = x.val
    rw [iterate]
    obtain ⟨y,hy⟩ := x.property
    change v*y = x.val at hy
    rw [← hy,← mul_assoc,per]
  · intro eq
    let x : I := ⟨v,1,mul_one v⟩
    exact move (congrArg (fun g : Module.End F I => (g x).val) eq)

theorem translate (cop : (p:F) ≠ 1) (bad : ¬row p q (q-1) ∣ P p q) :
    ∃ u : U, mk p q (MonoidAlgebra.single u 1) * vec p q ≠ vec p q := by
  by_contra! act
  have t := VariableOrbitRoomRealLine.total cop
  rw [Finset.sum_mul] at t
  have eq := congrArg (mk p q) t
  simp only [map_sum,map_mul,map_zero] at eq
  change ∑ u : U, mk p q (MonoidAlgebra.single u 1) * vec p q = 0 at eq
  rw [Finset.sum_congr rfl (fun i _ => act i),Finset.sum_const,Finset.card_univ,
    ZMod.card_units] at eq
  have vanish : ((p:F)-1) • vec p q = 0 := by
    rw [← Nat.cast_one (R:=F),← Nat.cast_sub hp.out.one_le,Nat.cast_smul_eq_nsmul]
    exact eq
  have nz := (VariableOrbitRoomRealDefect.vec_zero p q).not.mpr bad
  exact (smul_ne_zero (sub_ne_zero.mpr cop) nz) vanish

theorem action (a : Preliminary p q) (bad : ¬row p q (q-1) ∣ P p q) :
    ∃ f : Module.End F (VariableOrbitRoomRealDefect.image p q),
      f ^ orderOf (q:ZMod p) = 1 ∧ f ≠ 1 := by
  obtain ⟨u,move⟩ := translate a.cop bad
  have per := congrArg (mk p q) (VariableOrbitRoomRealLine.period (q:=q) a.size u)
  rw [map_mul,map_pow] at per
  exact motion (S:=Space p q) (q:=q) (u:=mk p q (MonoidAlgebra.single u 1))
    (v:=vec p q) per move

#print axioms motion
#print axioms translate
#print axioms action

end
end Proofs.Beal.VariableOrbitRoomRealAction
