module

public import Proofs.Beal.VariableOrbitArtinReflect
public import Proofs.Beal.VariableOrbitProjectZero
import Mathlib.Tactic

/-! # Reflect a locally trivial real class with trivial tame action -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftReflect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient
open VariableWitt VariableCusp VariableClassAction
open VariableExclusion (powerClass)
open VariableAwayFields (xi xi_primitive)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitProjectZero (Virtual)
open scoped IsMulCommutative
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
local notation "sm" => small E h hw
local notation "Cl" => ClassGroup (𝓞 E)
local notation "G" => Multiplicative (ZMod q)
set_option maxHeartbeats 4700000
set_option maxRecDepth 9000

theorem character (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (recip : VariableOrbitRayReciprocity.Principal) (detect : VariableOrbitArtinDetect.Detect)
    {c : PowerClasses q E} (live : c≠1) (virt : Virtual q c)
    (locs : ∀ d, powerMap q (sm d) c=1) :
    ∃ χ : Cl →* G, (∃ C, χ C≠1) ∧
      ∀ (σ : E ≃+* E) (n : ℕ), σ (xi E h)=(xi E h)^n →
        powerMap q σ.toRingHom c=c → ∀ C, χ (action E σ C)=(χ C)^n := by
  obtain ⟨x,rfl,dv⟩ := virt
  obtain ⟨L,fl,nl,al,fd,ab,split,τ,deg,nt,unram⟩ :=
    VariableOrbitArtinLine.extension E h hw ord live locs dv
  let _ := IsCyclotomicExtension.Rat.isTotallyComplex E
    (h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos))
  obtain ⟨χ,⟨C,ne⟩,ev⟩ := VariableOrbitArtinClass.character recip detect unram nt
  have card : Nat.card G=q := by
    rw [Nat.card_congr (Multiplicative.toAdd : G ≃ ZMod q),Nat.card_eq_fintype_card,ZMod.card]
  let e : Gal(L/E) ≃* G := mulEquivOfPrimeCardEq
    ((IsGalois.card_aut_eq_finrank E L).trans deg) card
  refine ⟨e.toMonoidHom.comp χ,⟨C,fun hh => ne (e.injective (hh.trans (map_one e).symm))⟩,?_⟩
  intro σ n moved fix D
  obtain ⟨ρ,compat,cross⟩ := VariableOrbitRayOneCross.cross L (xi_primitive E h) live σ
    moved (r:=1) (by rw [pow_one];exact fix)
  have shift (t : Gal(L/E)) (z : L) : ρ (t z)=(t^n) (ρ z) := by
    simpa only [pow_one] using cross t z
  have act := VariableOrbitArtinAction.equivariant σ ρ compat χ unram ev (powMonoidHom n) shift D
  change e (χ (action E σ D))=(e (χ D))^n
  rw [act,←map_pow];rfl

#print axioms character

end
end Proofs.Beal.VariableOrbitShiftReflect
