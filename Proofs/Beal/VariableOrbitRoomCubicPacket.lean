module

public import Proofs.Beal.VariableOrbitRoomCubicCross
public import Proofs.Beal.VariableOrbitRankInfinityFour
import Mathlib.Tactic

/-! # Four oriented points on one curve with a common reference -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicPacket
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableOrbitRoomCubicOrient (X J K L C)
open VariableOrbitRankProduct (Z)
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
open VariableOrbitRoomCubicCross (common)
open VariableOrbitRoomCubicDistinct (labels)

variable {B : Type*} [Field B]

def abscissa (v : B) (u : Fin 4 → B) (e : Fin 4) := scale (C v) * u e

def ord (g : ℕ) (a b : ℤ) (v : B) (r : Fin 8) (e : Fin 4) : B :=
  ordinate g (C v)
    (Z ((a:B)-b) ((a:B)+b) (X r e v) (J r e v))
    (Z ((a:B)-b) ((a:B)+b) (X r e v) (L r e v))

structure Packet (g q : ℕ) (a b : ℤ) (v : B) (r : Fin 8) (u : Fin 4 → B) : Prop where
  live : ∀ e, Z ((a:B)-b) ((a:B)+b) (X r e v) (L r e v) ≠ 0
  nz : ∀ e, u e ≠ 0
  power : ∀ e, (u e)^q =
    Z ((a:B)-b) ((a:B)+b) (X r e v) (J r e v) *
    Z ((a:B)-b) ((a:B)+b) (X r e v) (K r e v) /
    (Z ((a:B)-b) ((a:B)+b) (X r e v) (L r e v))^2
  curve : ∀ e, (abscissa v u e)^q = (ord g a b v r e)^2 - (beta g (C v))^2
  reference : (scale (C v))^q = (ref g (C v))^2 - (beta g (C v))^2

variable {p q g : ℕ} [Fact p.Prime] {v : B}

theorem good (hv : IsPrimitiveRoot v p) (big : 32<p) :
    C v ≠ 0 ∧ 1-C v ≠ 0 := by
  have a := labels hv big 0 0
  exact VariableOrbitRankInfinityFour.good (common hv big 0 0).symm
    a.ja a.ka a.la a.jk a.jl a.lk

theorem packet [NumberField B] [IsCyclotomicExtension {p} ℚ B] {a b : ℤ}
    (hv : IsPrimitiveRoot v p) (input : Data p q a b v) (hg : 2*g+1=q) (big : 32<p)
    (ns : 2*C v-1≠0) (r : Fin 8) : ∃ u, Packet g q a b v r u := by
  have both := good hv big
  have hr := VariableOrbitRankInfinityPoint.reference hg two_ne_zero both.1 both.2 ns
  have points (e : Fin 4) :
      VariableOrbitRankInfinityFour.Point g q ((a:B)-b) ((a:B)+b) (C v)
        (X r e v) (J r e v) (K r e v) (L r e v) := by
    have c := labels hv big r e
    exact VariableOrbitRankInfinityFour.one hv input hg (by omega) (common hv big r e).symm
      ns c.xx c.jj c.kk c.ll c.ja c.ka c.la c.jk c.jl c.lk
  choose u nz power curve using fun e => (points e).2.2.2
  exact ⟨u,fun e => (points e).2.2.1,nz,power,fun e => (curve e).symm,hr.2.symm⟩

#print axioms good
#print axioms packet

end
end Proofs.Beal.VariableOrbitRoomCubicPacket
