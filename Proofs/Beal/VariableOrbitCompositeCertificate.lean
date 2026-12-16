module

public import Proofs.Beal.VariableOrbitCompositeWeights
import Mathlib.Tactic

/-! # A projected mixed Jacobi certificate and its effect on class-valued functions -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeCertificate
open Finset
open VariableOrbitCompositeMixed (lower)
open VariableOrbitCompositeProjection (pair row project)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6800

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (h : p≠q)
local notation "P" => ZMod p
local notation "Q" => ZMod q
local notation "U" => (ZMod p)ˣ
local notation "V" => (ZMod q)ˣ
local notation "W" => (ZMod (p*q))ˣ

def Certificate (t : ℕ) (L : ℕ → ℕ) : Prop :=
  ∀ j : U, ((∑ i : U, row h t i * L ((j*i:U):P).val) + (if j= -1 then 1 else 0))
    ≡ (if j=1 then 1 else 0) [MOD q]

theorem one : pair h (1,1)=1 := map_one (pair h)

/-- A single eigenvalue at a tame generator suffices. The character
and the class itself may have different orders. -/
theorem vanish {G : Type*} [CommGroup G] {a t : ℕ} {L : ℕ → ℕ} {g : V} (odd : Odd q)
    (hg : IsPrimitiveRoot (g:Q) (q-1)) (ha : (a:Q)=(g:Q)^t)
    (test : Certificate h t L) (f : W → G)
    (kill : ∀ j : W, f j^q=1)
    (sign : f (pair h (-1,1))=(f 1)⁻¹)
    (eig : ∀ j : W, f (j*pair h (1,g))=f j^a)
    (mixed : ∀ b : U, ∏ i ∈ lower (pair h (1,-1)), f (pair h (b,1)*i⁻¹)=1) : f 1=1 := by
  have neg : f (pair h (-1,1))=(f (pair h (1,1)))⁻¹ := by rw [one,sign]
  have eq := VariableOrbitCompositeWeights.trivial (fun j : U => f (pair h (j,1)))
    (row h t) (fun b : U => L (b:P).val) (-1) odd (fun j => kill _)
    neg (project h f hg ha (fun _ => kill _) eig mixed) test
  rw [one] at eq
  exact eq

#print axioms one
#print axioms vanish
end
end Proofs.Beal.VariableOrbitCompositeCertificate
