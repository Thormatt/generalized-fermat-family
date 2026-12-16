module

public import Proofs.Beal.VariableOrbitRoomSpace
import Mathlib.Tactic

/-! # The signed tame-fixed projection of a virtual element -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomProject
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8500

open scoped IsMulCommutative
open NumberField VariableCover VariableLocalization
open VariableExclusion (powerClass)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitRankInvolutions (τ conjugation)
open VariableOrbitRoomImages (space)

section Closure
variable {E : Type*} [Field E] [NumberField E] {q : ℕ} {a b : PowerClasses q E}

theorem virtual_mul (ha : Virtual q a) (hb : Virtual q b) : Virtual q (a*b) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  refine ⟨u*v,map_mul _ _ _,fun P => ?_⟩
  rw [Units.val_mul,map_mul,WithZero.log_mul
    ((P.valuation E).ne_zero_iff.mpr u.ne_zero) ((P.valuation E).ne_zero_iff.mpr v.ne_zero)]
  exact dvd_add (hu P) (hv P)

theorem virtual_div (ha : Virtual q a) (hb : Virtual q b) : Virtual q (a/b) := by
  obtain ⟨u,rfl,hu⟩ := ha
  obtain ⟨v,rfl,hv⟩ := hb
  refine ⟨u/v,map_div (powerClass q) u v,fun P => ?_⟩
  rw [Units.val_div_eq_div_val,map_div₀,WithZero.log_div
    ((P.valuation E).ne_zero_iff.mpr u.ne_zero) ((P.valuation E).ne_zero_iff.mpr v.ne_zero)]
  exact dvd_sub (hu P) (hv P)
end Closure

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q) (u : Eˣ)
local notation "θ" => VariableAwayFields.j E h

def top : Eˣ := u * Units.map (τ E h).toMonoidHom u
def bottom : Eˣ := Units.map (θ).toMonoidHom (top E h u)
def project : Eˣ := top E h u / bottom E h u

theorem top_val : (top E h u:E) = (u:E) * τ E h (u:E) := rfl

theorem bottom_val : (bottom E h u:E) = θ (u:E) * θ (τ E h (u:E)) := by
  change θ (top E h u:E) = _
  rw [top_val,map_mul]

theorem bottom_conj : (bottom E h u:E) = θ (u:E) * conjugation E h (u:E) := by
  rw [bottom_val,← VariableOrbitRankInvolutions.rev]
  rfl

theorem project_val : (project E h u:E) = (top E h u:E) / (bottom E h u:E) :=
  Units.val_div_eq_div_val _ _

theorem mem (virt : Virtual q (powerClass q u)) : powerClass q (project E h u) ∈ space E h := by
  let J := powerMap q (θ).toRingHom
  let T := powerMap q (τ E h).toRingHom
  let c : PowerClasses q E := powerClass q u
  let a : PowerClasses q E := c * T c
  have eq : powerClass q (project E h u) = a / J a := by
    rw [project,map_div]
    have t : powerClass q (top E h u) = a := map_mul _ _ _
    rw [← t]
    rfl
  have av : Virtual q a := virtual_mul virt (VariableOrbitRoomSpace.virtual (τ E h) virt)
  obtain ⟨jj,tt,comm⟩ := VariableOrbitRankInvolutions.field E h
  have t : τ E h (top E h u : E) = (top E h u : E) := by
    rw [top_val,map_mul,tt (u:E),mul_comm]
  have b : (bottom E h u:E) = θ (top E h u:E) := rfl
  rw [VariableOrbitRoomImages.mem]
  refine ⟨eq.symm ▸ virtual_div av (VariableOrbitRoomSpace.virtual θ av),?_,?_⟩
  · rw [←map_inv]
    apply congrArg (powerClass q)
    apply Units.ext
    change θ (project E h u:E) = _
    rw [Units.val_inv_eq_inv_val,project_val,b,map_div₀,jj _,inv_div]
  · apply congrArg (powerClass q)
    apply Units.ext
    change τ E h (project E h u:E) = _
    rw [project_val,b,map_div₀,←comm _,t]

#print axioms top_val
#print axioms bottom_val
#print axioms bottom_conj
#print axioms project_val
#print axioms mem

end
end Proofs.Beal.VariableOrbitRoomProject
