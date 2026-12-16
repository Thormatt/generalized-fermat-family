module

public import Proofs.Beal.VariableOrbitRayTraceBranch
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-! # Transport of local triviality across residue fields and primitive choices -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomChange
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableOrbitRayOrbitSum (phase primitive)
open VariableOrbitRayTraceBranch (small compatible)
open VariableOrbitWittInclude (ext)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
    {K L : Type} [Field K] [Finite K] [CharP K q] [Field L] [Finite L] [CharP L q]
    {w : K} {z : L} (hw : IsPrimitiveRoot w p) (hz : IsPrimitiveRoot z p)
local notation "U" => (ZMod p)ˣ

private theorem same_root {x y : L} (hx : IsPrimitiveRoot x p) (hy : IsPrimitiveRoot y p)
    (eq : x = y) : VariableAwayAssembly.f E h hx = VariableAwayAssembly.f E h hy := by
  subst y
  rfl

theorem match_label (i : K →+* L) (d : U) :
    ∃ e : U, small E h hz d = (ext q i).comp (small E h hw e) := by
  obtain ⟨a,ha,co,eq⟩ := (hw.map_of_injective i.injective).isPrimitiveRoot_iff.mp
    (primitive hz d.ne_zero)
  let e : U := ZMod.unitOfCoprime a co
  have val : i (phase w (e:ZMod p)) = phase z (d:ZMod p) := by
    change i (w ^ (a:ZMod p).val) = _
    rwa [map_pow,ZMod.val_natCast,Nat.mod_eq_of_lt ha]
  refine ⟨e,?_⟩
  have push : VariableAwayAssembly.f E h ((primitive hw e.ne_zero).map_of_injective i.injective) =
      (ext q i).comp (small E h hw e) := RingHom.ext fun x => compatible E h (primitive hw e.ne_zero) i x
  exact (same_root E h (primitive hz d.ne_zero)
    ((primitive hw e.ne_zero).map_of_injective i.injective) val.symm).trans push

private theorem composed {A B C : Type} [Field A] [Field B] [Field C]
    (q : ℕ) (u : B →+* C) (v : A →+* B) :
    powerMap q (u.comp v) = (powerMap q u).comp (powerMap q v) := by
  ext
  rfl

theorem along (i : K →+* L) {c : PowerClasses q E}
    (zero : ∀ d : U, powerMap q (small E h hw d) c = 1) :
    ∀ d : U, powerMap q (small E h hz d) c = 1 := by
  intro d
  obtain ⟨e,eq⟩ := match_label E h hw hz i d
  rw [eq,composed,MonoidHom.comp_apply,zero,map_one]

variable [Algebra (ZMod q) K] [Algebra (ZMod q) L]

theorem transport (same : Module.finrank (ZMod q) K = Module.finrank (ZMod q) L)
    {c : PowerClasses q E} (zero : ∀ d : U, powerMap q (small E h hw d) c = 1) :
    ∀ d : U, powerMap q (small E h hz d) c = 1 := by
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (dvd_of_eq same)
  exact along E h hw hz i.toRingHom zero

#print axioms match_label
#print axioms along
#print axioms transport

end
end Proofs.Beal.VariableOrbitRoomChange
