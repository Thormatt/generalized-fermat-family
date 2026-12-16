module

public import Proofs.Beal.VariableOrbitSweepCyclic
import Mathlib.Tactic

/-! # Packed arithmetic for every mixed Jacobi certificate

The conclusion of verify is the definition of VariableOrbitCompositeKill.Table.
Writing out that definition keeps the arithmetic independent of the class
group application. One list entry is supplied for each weight t=2,4,…,q−3.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSweepMixed
open VariableOrbitCompositeCertificate (Certificate)
open VariableOrbitSweepRows (correct entry)
noncomputable section
set_option maxHeartbeats 1250000

variable {p q g : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "U" => (ZMod p)ˣ

theorem generator (ok : period p g) : ∃ u : U, (u:P)=g ∧ IsPrimitiveRoot u (p-1) := by
  simp only [period,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at ok
  have nz : (g:P) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (fun d => ok.1.1 (Nat.mod_eq_zero_of_dvd d))
  let u := Units.mk0 (g:P) nz
  refine ⟨u,rfl,IsPrimitiveRoot.iff_orderOf.mpr ?_⟩
  rw [←orderOf_units (y:=u)]
  change orderOf (g:P) = p-1
  have e (t : ℕ) : (g:P)^t=1 ↔ g^t%p=1 := by
    rw [←(ZMod.val_injective p).eq_iff,←Nat.cast_pow,ZMod.val_natCast,ZMod.val_one]
  apply (orderOf_eq_iff (Nat.sub_pos_of_lt hp.out.one_lt)).mpr
  refine ⟨(e _).mpr ok.1.2,?_⟩
  intro t lt pos eq
  have a := VariableOrbitJacobiCheck.one (n:=p-2) ok.2 pos (by omega)
  exact (bne_iff_ne.mp a) ((e t).mp eq)

theorem verify (ne : p≠q) (po : Odd p) (odd : Odd q) (g : ℕ) (ws : List ℕ)
    (ok : check p q g ws) :
    ∀ t, 1<t → t<q-1 → Even t → ∃ L, Certificate ne t L := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨u,ug,prim⟩ := generator ok.1.1
  let _ : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt hp.out.one_lt).ne'⟩
  rintro t lo hi ⟨i,ti⟩
  have ie : t=2*i := by omega
  have length := ok.1.2
  obtain ⟨w,hw⟩ := select ok.2 (by omega : 1 ≤ i) (by omega)
  have ev : Even (q-1-2*i) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k-i,by omega⟩
  exact VariableOrbitSweepCyclic.certificate rfl prim ne po
    (correct ne u ug (by omega) (by omega) ev (by omega : q-1-2*i=q-1-t))
    (fun _ => (Nat.mod_lt _ hq.out.pos).le) hw

#print axioms generator
#print axioms verify

end
end Proofs.Beal.VariableOrbitSweepMixed
